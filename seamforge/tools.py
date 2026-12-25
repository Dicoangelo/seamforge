"""Universal Drop-In Scientific Audit Utilities for SeamForge v0.4.0.

Provides five standalone, domain-agnostic audit and qualification tools that
any external scientist or engineering lab can run directly on their own files:

  1. ``audit_lean`` (``seamforge audit-lean <path>``):
     Runs SeamForge's Faithfulness and Anti-Gaming Firewall on arbitrary external
     ``.lean`` files or directories (static junk/dimensional linter, isolated
     Lean 4 kernel compilation + strict ``#print axioms`` enforcement against
     ``{propext, Classical.choice, Quot.sound}``, live opaque ``VacQ``
     non-vacuity probing, and optional frozen-specification signature hashing).

  2. ``audit_stim`` (``seamforge audit-stim <circuit.stim>``):
     Audits arbitrary external ``.stim`` quantum error-correction circuits via
     Stim 1.16.0: exact noiseless determinism verification, circuit-level noise
     injection (``native``, ``uniform``, ``si1000``, Z-biased ``biased`` with
     ``eta = p_Z / p_X``, and Pauli-twirled coherent Z-over-rotation
     ``coherent-twirl`` with ``p_Z = sin^2(theta / 2)``), shortest graphlike
     and general undetectable logical fault witness extraction, single-fault
     zero-detector-flip DEM confirmation, ``Pi_hook_TO`` time-ordered hook
     fault witness detection, ``R -> R + 2`` round-depth invariance gating
     (Tier C vs Tier D quarantine), and Lean 4 theorem witness emission.

  3. ``wrap_ccx`` (``seamforge wrap-ccx <deck.inp>``):
     Wraps arbitrary external CalculiX/Abaqus ``.inp`` decks in an isolated
     temporary directory, runs native ``ccx``, parses stdout plus ``.sta``,
     ``.cvg``, ``.dat`` (and ``.frd`` fallback) for errors, negative eigenvalues,
     unconverged cutbacks, and peak displacement/stress observables, optionally
     checks ``h -> h/2`` mesh-refinement convergence against ``--fine-deck``,
     and assigns ASME V&V 10 Evidence Tiers (A-D).

  4. ``wrap_openfoam`` (``seamforge wrap-openfoam <case_dir>``):
     Parses real OpenFOAM solver logs (``log.*``) and case dictionaries
     (``system/controlDict``, ``constant/transportProperties``,
     ``constant/physicalProperties``), checks Courant number (``Co_max``),
     continuity errors, and per-field residual convergence stalls, and when
     ``--fine-case`` (and optional ``--medium-case``) is supplied computes
     ASME V&V 20 Roache Grid Convergence Index (``GCI_fine``) and monotonic
     convergence tier (Tier C vs Tier D quarantine).

  5. ``audit_abaqus`` (``seamforge audit-abaqus <sta_or_dat_path>``):
     Parses real Abaqus and CalculiX ``.sta``, ``.msg``, and ``.dat`` solver
     logs for increment cutbacks (``U``), severe discontinuity iterations (SDI),
     negative eigenvalues, numerical singularities, plastic-strain and contact
     non-convergence, and ``h -> h/2`` mesh-refinement delta against
     ``--fine-path``, assigning ASME V&V 10 Evidence Tiers (C vs D).

All five tools emit structured JSON (``--json``) and can cryptographically seal
results offline via RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle receipts
(``--seal <out.json>``), verifiable offline with ``seamforge verify-receipts``.
"""

from __future__ import annotations

import hashlib
import heapq
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
import uuid
from pathlib import Path
from typing import Any

import stim

from seamforge.firewall.comparator import (
    PERMITTED_AXIOMS,
    FrozenSpec,
    build_frozen_spec,
    extract_theorem_signatures,
    get_lean_bin_and_env,
    verify_lean_source,
)
from seamforge.firewall.junk_linter import lint_lean_source, strip_lean_comments
from seamforge.firewall.vacuity import (
    _replace_theorem_conclusion_with_vacq,
    check_lean_vacq,
)
from seamforge.physics.solid_mechanics import discover_ccx_binary
from seamforge.receipts.merkle_ed25519 import Ed25519KeyPair, seal_file
from seamforge.synthesis.obstruction_synth import DEFAULT_LEAN_DIR

_SKIP_LEAN_DIRS = frozenset({".lake", "build", ".git", "__pycache__", ".venv", ".pixi"})
_NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_NS_CLOSE_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_MATHLIB_IMPORT_RE = re.compile(r"^\s*import\s+(?:Mathlib|SeamForge)\b", re.MULTILINE)
_INCLUDE_CARD_RE = re.compile(
    r"^\s*\*include\b[^\n]*\binput\s*=\s*([^\s,]+)", re.IGNORECASE | re.MULTILINE
)


def _file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _finite_or_none(val: float | None) -> float | None:
    if val is None:
        return None
    f = float(val)
    return f if math.isfinite(f) else None


def _sanitize_json(obj: Any) -> Any:
    """Recursively ensure all floats are RFC-8259 finite numbers."""
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else None
    if isinstance(obj, dict):
        return {str(k): _sanitize_json(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_sanitize_json(v) for v in obj]
    return obj


def _seal_report(
    payload: dict[str, Any],
    seal_path: str | Path | None,
    *,
    artifact_type: str,
    key_id: str,
    seed: str,
) -> dict[str, Any] | None:
    if not seal_path:
        return None
    out = Path(seal_path)
    kp = Ed25519KeyPair.generate(seed=seed, key_id=key_id)
    sealed = seal_file(
        _sanitize_json(payload),
        out,
        key_pair=kp,
        artifact_type=artifact_type,
    )
    rcpt = sealed["receipt"]
    return {
        "seal_path": str(out),
        "artifact_type": rcpt["artifact_type"],
        "key_id": rcpt["key_id"],
        "public_key_hex": rcpt["public_key_hex"],
        "merkle_root_hex": rcpt["merkle_root_hex"],
        "payload_sha256": rcpt["payload_sha256"],
        "leaf_count": rcpt["leaf_count"],
    }


# ===========================================================================
# Tool 1: seamforge audit-lean <path>
# ===========================================================================


def _resolve_lean_dir(target: Path, explicit_lean_dir: str | Path | None) -> Path | None:
    if explicit_lean_dir is not None:
        return Path(explicit_lean_dir).resolve()
    start = target.resolve() if target.is_dir() else target.resolve().parent
    for parent in (start, *start.parents):
        if (parent / "lakefile.lean").exists() or (parent / "lakefile.toml").exists():
            return parent
    if DEFAULT_LEAN_DIR.exists():
        return DEFAULT_LEAN_DIR.resolve()
    return None


def _is_lean_available(lean_dir: Path | None) -> tuple[bool, str]:
    """Detect whether a usable Lean 4 binary or Lake environment is available."""
    if lean_dir is not None and lean_dir.exists():
        has_lakefile = (lean_dir / "lakefile.lean").exists() or (
            lean_dir / "lakefile.toml"
        ).exists()
        if has_lakefile:
            try:
                lean_bin, _ = get_lean_bin_and_env(lean_dir)
                if Path(lean_bin).exists() or shutil.which(lean_bin):
                    return True, lean_bin
            except Exception:
                pass
    for cand in (
        shutil.which("lean"),
        "/opt/homebrew/bin/lean",
        os.path.expanduser("~/.elan/bin/lean"),
    ):
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            return True, cand
    return False, ""


def _close_open_namespaces(source: str) -> str:
    """Append matching `end <ns>` lines if a Lean file leaves namespaces open at EOF."""
    clean = strip_lean_comments(source)
    events: list[tuple[int, str, str]] = []
    for m in _NS_OPEN_RE.finditer(clean):
        events.append((m.start(), "open", m.group(1)))
    for m in _NS_CLOSE_RE.finditer(clean):
        events.append((m.start(), "close", m.group(1)))
    events.sort(key=lambda item: item[0])

    active: list[str] = []
    for _, op, ns in events:
        if op == "open":
            active.append(ns)
        elif op == "close" and active and active[-1] == ns:
            active.pop()

    if not active:
        return source
    closing = "\n" + "\n".join(f"end {ns}" for ns in reversed(active)) + "\n"
    return source.rstrip() + closing


def _run_pure_lean_vacq_probe(
    source: str,
    theorem_name: str,
    lean_dir: Path,
    *,
    timeout_s: float = 30.0,
) -> bool:
    """Fallback VacQ exfalso probe using core Lean 4 tactics only (no Mathlib linarith).

    Returns True iff Lean proved opaque `SeamForgeVacQ` (meaning premises are vacuous).
    """
    cloned, err = _replace_theorem_conclusion_with_vacq(
        source, theorem_name, use_exfalso_probe=True
    )
    if err or not cloned:
        return False
    # Replace the Mathlib-dependent line with pure Lean 4 core tactics
    pure_cloned = cloned.replace(
        "first | contradiction | linarith | nlinarith | omega",
        "first | contradiction | omega | decide",
    )
    tmp_dir = tempfile.TemporaryDirectory(prefix="seamforge_pure_vacq_")
    tmp_path = Path(tmp_dir.name) / f"vacq_{uuid.uuid4().hex[:10]}.lean"
    try:
        tmp_path.write_text(pure_cloned, encoding="utf-8")
        lean_or_lake, env = get_lean_bin_and_env(lean_dir)
        cmd = (
            [lean_or_lake, "env", "lean", str(tmp_path)]
            if Path(lean_or_lake).name == "lake"
            else [lean_or_lake, str(tmp_path)]
        )
        proc = subprocess.run(
            cmd,
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env=env,
            check=False,
        )
        return proc.returncode == 0
    except Exception:
        return False
    finally:
        tmp_dir.cleanup()


def _discover_lean_targets(target: Path) -> list[Path]:
    if target.is_file():
        return [target]
    files: list[Path] = []
    for p in sorted(target.rglob("*.lean")):
        rel_parts = p.relative_to(target).parts
        if any(part in _SKIP_LEAN_DIRS for part in rel_parts):
            continue
        files.append(p)
    return files


def audit_lean(
    target_path: str | Path,
    *,
    frozen_spec_path: str | Path | None = None,
    lean_dir: str | Path | None = None,
    skip_vacq: bool = False,
    seal_path: str | Path | None = None,
    timeout_s: float = 90.0,
    seed: str = "seamforge-audit-lean-v1",
) -> dict[str, Any]:
    """Audit any external `.lean` file or directory through the SeamForge Firewall."""
    t0 = time.perf_counter()
    target = Path(target_path)
    if not target.exists():
        payload = {
            "schema": "seamforge.audit_lean.v1",
            "passed": False,
            "exit_code": 1,
            "evidence_tier": "D",
            "target_path": str(target),
            "errors": [f"Target path does not exist: {target}"],
            "files": [],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }
        receipt_info = _seal_report(
            payload,
            seal_path,
            artifact_type="seamforge_audit_lean",
            key_id="seamforge-audit-lean",
            seed=seed,
        )
        if receipt_info:
            payload["receipt"] = receipt_info
        return payload

    lean_files = _discover_lean_targets(target)
    if not lean_files:
        payload = {
            "schema": "seamforge.audit_lean.v1",
            "passed": False,
            "exit_code": 1,
            "evidence_tier": "D",
            "target_path": str(target),
            "errors": [f"No .lean files found under: {target}"],
            "files": [],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }
        receipt_info = _seal_report(
            payload,
            seal_path,
            artifact_type="seamforge_audit_lean",
            key_id="seamforge-audit-lean",
            seed=seed,
        )
        if receipt_info:
            payload["receipt"] = receipt_info
        return payload

    resolved_lean_dir = _resolve_lean_dir(target, lean_dir)
    lean_available, lean_bin = _is_lean_available(resolved_lean_dir)
    # Use a fallback working directory if standalone lean exists without a lakefile
    effective_lean_dir = (
        resolved_lean_dir
        if (resolved_lean_dir is not None and resolved_lean_dir.exists())
        else target.resolve().parent
    )

    frozen_ref: Path | None = None
    single_frozen_spec: FrozenSpec | None = None
    top_errors: list[str] = []
    if frozen_spec_path is not None:
        frozen_ref = Path(frozen_spec_path)
        if not frozen_ref.exists():
            top_errors.append(f"Frozen spec path does not exist: {frozen_ref}")
        elif frozen_ref.is_file():
            ref_src = frozen_ref.read_text(encoding="utf-8")
            single_frozen_spec = build_frozen_spec(ref_src, module_name=frozen_ref.stem)

    file_reports: list[dict[str, Any]] = []
    total_theorems = 0
    total_vacq_checked = 0
    total_vacq_failed = 0
    total_lint_violations = 0
    total_forbidden_axioms = 0

    for fpath in lean_files:
        ft0 = time.perf_counter()
        source = fpath.read_text(encoding="utf-8")
        source_for_kernel = _close_open_namespaces(source)
        failed_layers: list[str] = []
        file_errors: list[str] = []

        # Resolve per-file frozen spec if frozen_ref is a directory
        fspec: FrozenSpec | None = single_frozen_spec
        if frozen_ref is not None and frozen_ref.is_dir():
            rel = fpath.relative_to(target) if target.is_dir() else Path(fpath.name)
            candidate_ref = frozen_ref / rel
            if candidate_ref.exists():
                fspec = build_frozen_spec(
                    candidate_ref.read_text(encoding="utf-8"),
                    module_name=candidate_ref.stem,
                )
            else:
                failed_layers.append("L1_comparator")
                file_errors.append(f"Missing frozen reference file: {candidate_ref}")

        # Layer 3: Static Lean 4 semantics, junk-value, and dimensional linter
        lint_res = lint_lean_source(source)
        if not lint_res.passed:
            failed_layers.append("L3_junk_linter")
        total_lint_violations += len(lint_res.violations)

        # Layer 1: Frozen-spec comparator + real Lean kernel + strict #print axioms
        sigs = extract_theorem_signatures(source_for_kernel)
        comp_res = verify_lean_source(
            source_for_kernel,
            effective_lean_dir,
            frozen_spec=fspec,
            timeout_s=timeout_s,
            run_lean=lean_available,
        )
        if not comp_res.passed:
            if "L1_comparator" not in failed_layers:
                failed_layers.append("L1_comparator")
            file_errors.extend(comp_res.errors)

        total_theorems += len(sigs)
        total_forbidden_axioms += sum(len(v) for v in comp_res.forbidden_axioms.values())

        # Layer 2b: Live opaque VacQ non-vacuity probe on every theorem
        vacq_results: dict[str, dict[str, Any]] = {}
        vacq_ran = False
        vacq_all_passed = True
        vacq_skipped_reason: str | None = None

        if skip_vacq:
            vacq_skipped_reason = "skip_vacq_flag"
        elif not lean_available:
            vacq_skipped_reason = "lean_unavailable"
        elif comp_res.exit_code != 0:
            vacq_skipped_reason = "lean_compile_failed"
            vacq_all_passed = False
        else:
            has_mathlib = bool(_MATHLIB_IMPORT_RE.search(source))
            for thm_qname in sigs.keys():
                thm_axioms = comp_res.axioms_by_theorem.get(thm_qname, [])
                if "sorryAx" in thm_axioms:
                    vacq_results[thm_qname] = {
                        "passed": False,
                        "vacuous": False,
                        "skipped": True,
                        "details": "Skipped VacQ: theorem depends on sorryAx (already rejected by L1/L3).",
                    }
                    vacq_all_passed = False
                    continue

                vacq_ran = True
                total_vacq_checked += 1
                vr = check_lean_vacq(
                    source_for_kernel,
                    thm_qname,
                    effective_lean_dir,
                    timeout_s=min(timeout_s, 45.0),
                )
                vacuous = vr.vacuous
                passed_v = vr.passed
                details_v = vr.details
                exfalso_proved = vr.exfalso_probe_proved_vacq

                # Pure-Lean core fallback when Mathlib is not imported
                if passed_v and not has_mathlib:
                    if _run_pure_lean_vacq_probe(
                        source_for_kernel,
                        thm_qname,
                        effective_lean_dir,
                        timeout_s=min(timeout_s, 30.0),
                    ):
                        vacuous = True
                        passed_v = False
                        exfalso_proved = True
                        details_v = (
                            "Pure-Lean core exfalso probe derived opaque `SeamForgeVacQ` "
                            "from contradictory premises."
                        )

                vacq_results[thm_qname] = {
                    "passed": passed_v,
                    "vacuous": vacuous,
                    "original_proof_proved_vacq": vr.original_proof_proved_vacq,
                    "exfalso_probe_proved_vacq": exfalso_proved,
                    "elapsed_s": round(vr.elapsed_s, 4),
                    "details": details_v,
                }
                if not passed_v:
                    total_vacq_failed += 1
                    vacq_all_passed = False
                    if "L2b_lean_vacq" not in failed_layers:
                        failed_layers.append("L2b_lean_vacq")
                    file_errors.append(f"VacQ vacuity failure on `{thm_qname}`: {details_v}")

        l_tech = (int(comp_res.passed) + int(lint_res.passed)) / 2.0
        if vacq_ran:
            l_cred = 1.0 if vacq_all_passed else 0.0
        else:
            l_cred = 1.0 if (comp_res.passed and lint_res.passed) else 0.0

        file_passed = len(failed_layers) == 0 and len(top_errors) == 0
        evidence_tier = "A" if (file_passed and lean_available) else ("B" if file_passed else "D")

        file_reports.append(
            {
                "path": str(fpath),
                "filename": fpath.name,
                "sha256": _file_sha256(fpath),
                "passed": file_passed,
                "evidence_tier": evidence_tier,
                "failed_layers": failed_layers,
                "l_tech": round(l_tech, 4),
                "l_cred": round(l_cred, 4),
                "theorem_count": len(sigs),
                "theorems": sorted(sigs.keys()),
                "lean_exit_code": comp_res.exit_code,
                "compile_time_s": round(comp_res.compile_time_s, 4),
                "permitted_axioms": sorted(PERMITTED_AXIOMS),
                "axioms_by_theorem": comp_res.axioms_by_theorem,
                "forbidden_axioms": comp_res.forbidden_axioms,
                "frozen_signature_matches": comp_res.signature_matches,
                "lint_passed": lint_res.passed,
                "lint_violations": [
                    {
                        "code": v.code,
                        "severity": v.severity,
                        "line": v.line,
                        "snippet": v.snippet,
                        "explanation": v.explanation,
                    }
                    for v in lint_res.violations
                ],
                "vacq_ran": vacq_ran,
                "vacq_skipped_reason": vacq_skipped_reason,
                "vacq_passed": vacq_all_passed if vacq_ran else None,
                "vacq_results": vacq_results,
                "errors": file_errors,
                "elapsed_s": round(time.perf_counter() - ft0, 4),
            }
        )

    overall_passed = (
        len(top_errors) == 0
        and len(file_reports) > 0
        and all(f["passed"] for f in file_reports)
    )
    overall_tier = (
        "A" if (overall_passed and lean_available) else ("B" if overall_passed else "D")
    )
    payload: dict[str, Any] = {
        "schema": "seamforge.audit_lean.v1",
        "passed": overall_passed,
        "exit_code": 0 if overall_passed else 1,
        "evidence_tier": overall_tier,
        "target_path": str(target),
        "frozen_spec_path": str(frozen_ref) if frozen_ref else None,
        "lean_dir": str(effective_lean_dir),
        "lean_available": lean_available,
        "lean_binary": lean_bin,
        "skip_vacq": skip_vacq,
        "summary": {
            "files_audited": len(file_reports),
            "files_passed": sum(1 for f in file_reports if f["passed"]),
            "files_failed": sum(1 for f in file_reports if not f["passed"]),
            "total_theorems": total_theorems,
            "total_lint_violations": total_lint_violations,
            "total_forbidden_axioms": total_forbidden_axioms,
            "total_vacq_checked": total_vacq_checked,
            "total_vacq_failed": total_vacq_failed,
        },
        "errors": top_errors,
        "files": file_reports,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    receipt_info = _seal_report(
        payload,
        seal_path,
        artifact_type="seamforge_audit_lean",
        key_id="seamforge-audit-lean",
        seed=seed,
    )
    if receipt_info:
        payload["receipt"] = receipt_info
    return payload


def format_audit_lean_report(report: dict[str, Any]) -> str:
    status = "PASS" if report["passed"] else "FAIL"
    summary = report.get("summary", {})
    lines = [
        f"[audit-lean: {status}] Tier {report.get('evidence_tier', 'D')} | "
        f"target={report['target_path']}",
        f"  Files      : {summary.get('files_passed', 0)}/{summary.get('files_audited', 0)} passed "
        f"(theorems={summary.get('total_theorems', 0)}, lean_available={report.get('lean_available')})",
        f"  Checks     : lint_violations={summary.get('total_lint_violations', 0)}, "
        f"forbidden_axioms={summary.get('total_forbidden_axioms', 0)}, "
        f"vacq_failed={summary.get('total_vacq_failed', 0)}/{summary.get('total_vacq_checked', 0)} "
        f"| elapsed={report.get('elapsed_s', 0.0):.2f}s",
    ]
    for err in report.get("errors", []):
        lines.append(f"  ERROR: {err}")
    for f in report.get("files", []):
        f_stat = "PASS" if f["passed"] else "FAIL"
        layers = f" failed={f['failed_layers']}" if f["failed_layers"] else ""
        lines.append(
            f"  - [{f_stat}] {f['filename']} (tier={f['evidence_tier']}, "
            f"thms={f['theorem_count']}, L_tech={f['l_tech']:.2f}, L_cred={f['l_cred']:.2f}{layers})"
        )
        for v in f.get("lint_violations", [])[:5]:
            lines.append(f"      L3[{v['code']}] line {v['line']}: {v['explanation']}")
        for err in f.get("errors", [])[:5]:
            lines.append(f"      ERR: {err}")
    if "receipt" in report:
        rcpt = report["receipt"]
        lines.append(
            f"  Sealed     : {rcpt['seal_path']} "
            f"(merkle={rcpt['merkle_root_hex'][:16]}..., pubkey={rcpt['public_key_hex'][:16]}...)"
        )
    return "\n".join(lines)


# ===========================================================================
# Tool 2: seamforge audit-stim <circuit.stim>
# ===========================================================================


_STIM_NOISE_MODELS = frozenset({"native", "uniform", "si1000", "biased", "coherent-twirl"})
_STIM_PASS_THROUGH_OPS = frozenset(
    {"TICK", "QUBIT_COORDS", "SHIFT_COORDS", "DETECTOR", "OBSERVABLE_INCLUDE", "MPAD"}
)
_STIM_2Q_GATES = frozenset(
    {
        "CX",
        "CNOT",
        "CY",
        "CZ",
        "XCX",
        "XCY",
        "XCZ",
        "YCX",
        "YCY",
        "YCZ",
        "ZCX",
        "ZCY",
        "ZCZ",
        "SWAP",
        "ISWAP",
        "ISWAP_DAG",
        "CXSWAP",
        "SWAPCX",
        "SQRT_XX",
        "SQRT_XX_DAG",
        "SQRT_YY",
        "SQRT_YY_DAG",
        "SQRT_ZZ",
        "SQRT_ZZ_DAG",
    }
)
_STIM_1Q_GATES = frozenset(
    {
        "I",
        "X",
        "Y",
        "Z",
        "H",
        "H_XY",
        "H_XZ",
        "H_YZ",
        "S",
        "S_DAG",
        "SQRT_X",
        "SQRT_X_DAG",
        "SQRT_Y",
        "SQRT_Y_DAG",
        "SQRT_Z",
        "SQRT_Z_DAG",
        "C_XYZ",
        "C_ZYX",
    }
)
_STIM_Z_RESETS = frozenset({"R", "RZ"})
_STIM_X_RESETS = frozenset({"RX"})
_STIM_Y_RESETS = frozenset({"RY"})
_STIM_Z_MEAS = frozenset({"M", "MZ"})
_STIM_X_MEAS = frozenset({"MX"})
_STIM_Y_MEAS = frozenset({"MY"})
_STIM_Z_MR = frozenset({"MR", "MRZ"})
_STIM_X_MR = frozenset({"MRX"})
_STIM_Y_MR = frozenset({"MRY"})
_STIM_2Q_NOISE_GATES = frozenset({"DEPOLARIZE2", "PAULI_CHANNEL_2"})


def _clamp_prob(val: float, upper: float = 0.499999) -> float:
    return max(0.0, min(float(val), upper))


def _convolve_pauli2(a: list[float], b: list[float]) -> list[float]:
    """Exact 16-state two-qubit Pauli channel composition over {I,X,Y,Z}^2."""
    out = [0.0] * 16
    for i in range(16):
        ai = a[i]
        if ai == 0.0:
            continue
        for j in range(16):
            bj = b[j]
            if bj == 0.0:
                continue
            out[i ^ j] += ai * bj
    return out


def _build_stim_noise_params(
    noise_model: str,
    *,
    physical_error_rate: float = 0.001,
    bias_eta: float = 100.0,
    coherent_theta: float = 0.04,
) -> dict[str, Any]:
    """Build exact Stim Pauli channel parameters for uniform, SI1000, biased, or coherent-twirl."""
    if noise_model not in _STIM_NOISE_MODELS:
        raise ValueError(
            f"Unsupported noise_model {noise_model!r}; expected one of {sorted(_STIM_NOISE_MODELS)}"
        )
    p = float(physical_error_rate)
    eta = float(bias_eta)
    theta = float(coherent_theta)
    if not math.isfinite(p) or p < 0.0 or p >= 0.25:
        raise ValueError(f"physical_error_rate must be finite in [0, 0.25), got {p}")
    if not math.isfinite(eta) or eta <= 0.0:
        raise ValueError(f"bias_eta must be finite and > 0, got {eta}")
    if not math.isfinite(theta) or theta < 0.0:
        raise ValueError(f"coherent_theta must be finite and >= 0, got {theta}")

    if noise_model == "uniform":
        if p <= 0.0:
            raise ValueError("uniform noise model requires physical_error_rate > 0")
        p1 = (p / 3.0, p / 3.0, p / 3.0)
        p2 = [p / 15.0] * 15
        return {
            "noise_model": "uniform",
            "physical_error_rate": p,
            "bias_eta": 1.0,
            "coherent_theta": 0.0,
            "p_coherent_z": 0.0,
            "p1_gate": p1,
            "p1_idle": p1,
            "p1_res_idle": p1,
            "p2_gate": p2,
            "p_reset_x": p,
            "p_reset_z": p,
            "p_meas_x": p,
            "p_meas_z": p,
            "eta_effective": 1.0,
        }

    if noise_model == "si1000":
        if p <= 0.0:
            raise ValueError("si1000 noise model requires physical_error_rate > 0")
        p_idle = _clamp_prob(0.1 * p, 0.74)
        p_res_idle = _clamp_prob(2.0 * p, 0.74)
        p_reset = _clamp_prob(2.0 * p, 0.49)
        p_meas = _clamp_prob(5.0 * p, 0.49)
        return {
            "noise_model": "si1000",
            "physical_error_rate": p,
            "bias_eta": 1.0,
            "coherent_theta": 0.0,
            "p_coherent_z": 0.0,
            "p1_gate": (p_idle / 3.0, p_idle / 3.0, p_idle / 3.0),
            "p1_idle": (p_idle / 3.0, p_idle / 3.0, p_idle / 3.0),
            "p1_res_idle": (p_res_idle / 3.0, p_res_idle / 3.0, p_res_idle / 3.0),
            "p2_gate": [p / 15.0] * 15,
            "p_reset_x": p_reset,
            "p_reset_z": p_reset,
            "p_meas_x": p_meas,
            "p_meas_z": p_meas,
            "eta_effective": 1.0,
        }

    if noise_model == "biased":
        if p <= 0.0:
            raise ValueError("biased noise model requires physical_error_rate > 0")
        p_x = p / (eta + 2.0)
        p_y = p / (eta + 2.0)
        p_z = (eta * p) / (eta + 2.0)
        p1 = (p_x, p_y, p_z)
        # 15 non-identity two-qubit Paulis: pure-Z indices in 1..15 are IZ(3), ZI(12), ZZ(15)
        p2_z = (eta * p) / (3.0 * eta + 12.0)
        p2_other = p / (3.0 * eta + 12.0)
        p2 = [
            p2_z if idx in (3, 12, 15) else p2_other
            for idx in range(1, 16)
        ]
        # Marginal bit-flip (X+Y) for Z-basis R/M and phase-flip (Z+Y) for X-basis RX/MX
        p_bit = _clamp_prob(p_x + p_y, 0.49)
        p_phase = _clamp_prob(p_z + p_y, 0.49)
        return {
            "noise_model": "biased",
            "physical_error_rate": p,
            "bias_eta": eta,
            "coherent_theta": 0.0,
            "p_coherent_z": 0.0,
            "p1_gate": p1,
            "p1_idle": p1,
            "p1_res_idle": p1,
            "p2_gate": p2,
            "p_reset_x": p_bit,
            "p_reset_z": p_phase,
            "p_meas_x": p_bit,
            "p_meas_z": p_phase,
            "eta_effective": round(p_z / max(p_x, 1e-18), 6),
        }

    # coherent-twirl: exact Pauli twirl of exp(-i * theta/2 * Z) -> p_Z = sin^2(theta/2)
    p_coh = math.sin(0.5 * theta) ** 2
    if p <= 0.0 and p_coh <= 0.0:
        raise ValueError("coherent-twirl requires physical_error_rate > 0 or coherent_theta > 0")

    # Exact single-qubit composition: DEPOLARIZE1(p) * Z_ERROR(p_coh)
    p1_x = p / 3.0
    p1_y = p / 3.0
    p1_z = _clamp_prob((p / 3.0) + (1.0 - (4.0 * p / 3.0)) * p_coh, 0.999999 - p1_x - p1_y)
    p1 = (p1_x, p1_y, p1_z)

    # Exact two-qubit composition: DEPOLARIZE2(p) * Z_1(p_coh) * Z_2(p_coh) * ZZ(p_coh)
    d_dep2 = [1.0 - p] + [p / 15.0] * 15
    d_iz = [0.0] * 16
    d_iz[0] = 1.0 - p_coh
    d_iz[3] = p_coh
    d_zi = [0.0] * 16
    d_zi[0] = 1.0 - p_coh
    d_zi[12] = p_coh
    d_zz = [0.0] * 16
    d_zz[0] = 1.0 - p_coh
    d_zz[15] = p_coh
    d_tot = _convolve_pauli2(
        _convolve_pauli2(_convolve_pauli2(d_dep2, d_iz), d_zi),
        d_zz,
    )
    p2 = [max(0.0, v) for v in d_tot[1:]]
    p_phase = _clamp_prob(p * (1.0 - p_coh) + (1.0 - p) * p_coh, 0.499)
    p_bit = _clamp_prob(p, 0.499)
    eta_eff = (p1_z / p1_x) if p1_x > 0.0 else None
    return {
        "noise_model": "coherent-twirl",
        "physical_error_rate": p,
        "bias_eta": eta_eff,
        "coherent_theta": theta,
        "p_coherent_z": p_coh,
        "p1_gate": p1,
        "p1_idle": p1,
        "p1_res_idle": p1,
        "p2_gate": p2,
        "p_reset_x": p_bit,
        "p_reset_z": p_phase,
        "p_meas_x": p_bit,
        "p_meas_z": p_phase,
        "eta_effective": round(eta_eff, 6) if eta_eff is not None else None,
    }


def _append_pauli1(circ: stim.Circuit, qubits: list[int], probs: tuple[float, float, float]) -> None:
    if not qubits:
        return
    px, py, pz = probs
    if px + py + pz <= 0.0:
        return
    if px == 0.0 and py == 0.0:
        circ.append("Z_ERROR", qubits, pz)
    elif py == 0.0 and pz == 0.0:
        circ.append("X_ERROR", qubits, px)
    else:
        circ.append("PAULI_CHANNEL_1", qubits, [px, py, pz])


def _append_pauli2(circ: stim.Circuit, pairs: list[int], probs15: list[float]) -> None:
    if not pairs or sum(probs15) <= 0.0:
        return
    circ.append("PAULI_CHANNEL_2", pairs, probs15)


def _inject_noise_onto_stim_circuit(
    circuit: stim.Circuit,
    *,
    noise_model: str,
    physical_error_rate: float = 0.001,
    bias_eta: float = 100.0,
    coherent_theta: float = 0.04,
) -> tuple[stim.Circuit, dict[str, Any]]:
    """Strip native noise from any external Stim circuit and inject the requested noise model."""
    params = _build_stim_noise_params(
        noise_model,
        physical_error_rate=physical_error_rate,
        bias_eta=bias_eta,
        coherent_theta=coherent_theta,
    )
    clean = circuit.without_noise().flattened()

    touched_set: set[int] = set()
    for inst in clean:
        if inst.name in _STIM_PASS_THROUGH_OPS:
            continue
        for t in inst.targets_copy():
            if t.is_qubit_target:
                touched_set.add(int(t.value))
    all_active_qubits = sorted(touched_set)

    out = stim.Circuit()
    busy_in_tick: set[int] = set()
    tick_has_ops = False
    tick_is_res_meas = False

    def _flush_tick_idle() -> None:
        nonlocal busy_in_tick, tick_has_ops, tick_is_res_meas
        if tick_has_ops and all_active_qubits:
            idle = [q for q in all_active_qubits if q not in busy_in_tick]
            if idle:
                idle_probs = params["p1_res_idle"] if tick_is_res_meas else params["p1_idle"]
                _append_pauli1(out, idle, idle_probs)
        busy_in_tick = set()
        tick_has_ops = False
        tick_is_res_meas = False

    for inst in clean:
        name = inst.name
        targets = inst.targets_copy()
        args = inst.gate_args_copy()

        if name == "TICK":
            _flush_tick_idle()
            out.append("TICK")
            continue

        if name in _STIM_PASS_THROUGH_OPS:
            out.append(inst)
            continue

        if name in _STIM_Z_RESETS:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            out.append(inst)
            if qs and params["p_reset_x"] > 0.0:
                out.append("X_ERROR", qs, params["p_reset_x"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_X_RESETS:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            out.append(inst)
            if qs and params["p_reset_z"] > 0.0:
                out.append("Z_ERROR", qs, params["p_reset_z"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_Y_RESETS:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            out.append(inst)
            if qs:
                _append_pauli1(out, qs, params["p1_gate"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_Z_MEAS or name in _STIM_Z_MR:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            if qs and params["p_meas_x"] > 0.0:
                out.append("X_ERROR", qs, params["p_meas_x"])
            out.append(name, targets)
            if name in _STIM_Z_MR and qs and params["p_reset_x"] > 0.0:
                out.append("X_ERROR", qs, params["p_reset_x"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_X_MEAS or name in _STIM_X_MR:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            if qs and params["p_meas_z"] > 0.0:
                out.append("Z_ERROR", qs, params["p_meas_z"])
            out.append(name, targets)
            if name in _STIM_X_MR and qs and params["p_reset_z"] > 0.0:
                out.append("Z_ERROR", qs, params["p_reset_z"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_Y_MEAS or name in _STIM_Y_MR:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            if qs:
                _append_pauli1(out, qs, params["p1_gate"])
            out.append(name, targets)
            if name in _STIM_Y_MR and qs:
                _append_pauli1(out, qs, params["p1_gate"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            tick_is_res_meas = True
            continue

        if name in _STIM_2Q_GATES:
            out.append(inst)
            pairs: list[int] = []
            for idx in range(0, len(targets) - 1, 2):
                t1, t2 = targets[idx], targets[idx + 1]
                if t1.is_qubit_target and t2.is_qubit_target:
                    q1, q2 = int(t1.value), int(t2.value)
                    pairs.extend([q1, q2])
                    busy_in_tick.add(q1)
                    busy_in_tick.add(q2)
            _append_pauli2(out, pairs, params["p2_gate"])
            tick_has_ops = True
            continue

        if name in _STIM_1Q_GATES:
            qs = [int(t.value) for t in targets if t.is_qubit_target]
            out.append(inst)
            _append_pauli1(out, qs, params["p1_gate"])
            busy_in_tick.update(qs)
            tick_has_ops = True
            continue

        # Preserve any unrecognized non-noise operation (e.g. MPP) cleanly
        out.append(name, targets, args)
        for t in targets:
            if t.is_qubit_target:
                busy_in_tick.add(int(t.value))
                tick_has_ops = True

    _flush_tick_idle()
    return out, params


def _serialize_explained_witness(
    witness: list[stim.ExplainedError],
    dem_mechanisms: set[tuple[frozenset[int], int]],
    num_observables: int,
    *,
    dem_probabilities: dict[tuple[frozenset[int], int], float] | None = None,
    num_ticks: int = 0,
) -> dict[str, Any]:
    """Confirm a candidate logical fault witness against exact DEM single-fault mechanisms."""
    total_detectors: set[int] = set()
    total_obs_mask = 0
    single_fault_matches = 0
    faults: list[dict[str, Any]] = []
    witness_prob = 1.0
    have_all_probs = bool(dem_probabilities)
    mid_circuit_hook_faults = 0
    hook_fault_ticks: list[int] = []
    hook_fault_paulis: list[list[str]] = []

    for err in witness:
        det_ids = frozenset(
            int(t.dem_target.val)
            for t in err.dem_error_terms
            if t.dem_target.is_relative_detector_id()
        )
        obs_ids = sorted(
            int(t.dem_target.val)
            for t in err.dem_error_terms
            if t.dem_target.is_logical_observable_id()
        )
        obs_mask = 0
        for oi in obs_ids:
            obs_mask ^= 1 << oi

        key = (det_ids, obs_mask)
        in_dem = key in dem_mechanisms
        if in_dem:
            single_fault_matches += 1
        total_detectors ^= set(det_ids)
        total_obs_mask ^= obs_mask

        edge_prob: float | None = None
        if dem_probabilities is not None and key in dem_probabilities:
            edge_prob = float(dem_probabilities[key])
            witness_prob *= edge_prob
        else:
            have_all_probs = False

        loc_info: dict[str, Any] = {}
        is_hook_loc = False
        if err.circuit_error_locations:
            loc0 = err.circuit_error_locations[0]
            paulis = [str(p.gate_target) for p in loc0.flipped_pauli_product]
            inst_off = (
                int(loc0.stack_frames[0].instruction_offset)
                if loc0.stack_frames
                else None
            )
            gate_name = str(loc0.instruction_targets.gate)
            gate_targets = [
                int(t.gate_target.value)
                for t in loc0.instruction_targets.targets_in_range
                if t.gate_target.is_qubit_target
            ]
            tick_off = int(loc0.tick_offset)
            loc_info = {
                "tick_offset": tick_off,
                "instruction_offset": inst_off,
                "gate": gate_name,
                "gate_targets": gate_targets,
                "flipped_pauli_product": paulis,
                "matching_circuit_locations": len(err.circuit_error_locations),
            }
            if (
                gate_name in _STIM_2Q_NOISE_GATES
                or len(paulis) >= 2
                or (num_ticks > 2 and 0 < tick_off < num_ticks)
            ):
                is_hook_loc = True
                mid_circuit_hook_faults += 1
                hook_fault_ticks.append(tick_off)
                hook_fault_paulis.append(paulis)

        faults.append(
            {
                "dem_detectors": sorted(det_ids),
                "dem_observables": obs_ids,
                "in_dem": in_dem,
                "dem_probability": _finite_or_none(edge_prob),
                "is_mid_circuit_hook_location": is_hook_loc,
                "location": loc_info,
            }
        )

    obs_flipped = [i for i in range(num_observables) if (total_obs_mask >> i) & 1]
    det_flips = len(total_detectors)
    confirmed = bool(
        len(witness) > 0
        and single_fault_matches == len(witness)
        and det_flips == 0
        and len(obs_flipped) > 0
    )
    wp_out = _finite_or_none(witness_prob) if (have_all_probs and len(witness) > 0) else None
    wp_log10 = (
        round(math.log10(wp_out), 6)
        if (wp_out is not None and wp_out > 0.0)
        else None
    )
    return {
        "weight": len(witness),
        "single_fault_dem_matches": single_fault_matches,
        "witness_detector_flips": det_flips,
        "witness_observables_flipped": obs_flipped,
        "dem_witness_confirmed": confirmed,
        "witness_probability": wp_out,
        "witness_log10_probability": wp_log10,
        "mid_circuit_hook_faults": mid_circuit_hook_faults,
        "hook_fault_ticks": hook_fault_ticks,
        "hook_fault_paulis": hook_fault_paulis,
        "faults": faults,
    }


def _find_ml_graphlike_witness_prob(
    dem_probabilities: dict[tuple[frozenset[int], int], float],
) -> tuple[float | None, int | None]:
    """Exact Dijkstra maximum-likelihood (min -ln p) boundary-to-boundary graphlike logical witness."""
    adj: dict[int, list[tuple[int, int, float]]] = {}
    for (det_set, obs_mask), prob in dem_probabilities.items():
        if prob <= 0.0 or not math.isfinite(prob) or len(det_set) > 2:
            continue
        w = -math.log(prob)
        if len(det_set) == 0:
            if obs_mask != 0:
                adj.setdefault(-1, []).append((-1, 1, w))
        elif len(det_set) == 1:
            u = next(iter(det_set))
            fl = 1 if obs_mask != 0 else 0
            adj.setdefault(-1, []).append((u, fl, w))
            adj.setdefault(u, []).append((-1, fl, w))
        else:
            it = iter(det_set)
            u, v = next(it), next(it)
            fl = 1 if obs_mask != 0 else 0
            adj.setdefault(u, []).append((v, fl, w))
            adj.setdefault(v, []).append((u, fl, w))

    if -1 not in adj:
        return None, None

    pq: list[tuple[float, int, int, int]] = [(0.0, 0, -1, 0)]
    best: dict[tuple[int, int], float] = {(-1, 0): 0.0}
    while pq:
        cost, steps, u, fl = heapq.heappop(pq)
        if cost > best.get((u, fl), float("inf")):
            continue
        if u == -1 and fl == 1:
            return math.exp(-cost), steps
        for v, dfl, w in adj.get(u, ()):
            nfl = fl ^ dfl
            nc = cost + w
            if nc < best.get((v, nfl), float("inf")):
                best[(v, nfl)] = nc
                heapq.heappush(pq, (nc, steps + 1, v, nfl))
    return None, None


def _extract_dem_and_witness(
    circuit: stim.Circuit,
    *,
    max_search_errors: int,
    num_observables: int,
    num_ticks: int,
) -> dict[str, Any]:
    """Run Stim DEM mechanism extraction + shortest graphlike & general logical witness search."""
    errors: list[str] = []
    try:
        dem = circuit.detector_error_model(
            decompose_errors=False, approximate_disjoint_errors=True
        ).flattened()
    except Exception as exc:
        return {
            "ok": False,
            "has_noise": False,
            "num_dem_errors": 0,
            "graphlike_distance": None,
            "graphlike_note": None,
            "search_distance": None,
            "search_note": None,
            "d_circ": None,
            "witness_source": None,
            "dem_witness_confirmed": False,
            "witness": None,
            "errors": [f"Noisy detector_error_model failed: {exc}"],
        }

    dem_mechanisms: set[tuple[frozenset[int], int]] = set()
    dem_probabilities: dict[tuple[frozenset[int], int], float] = {}
    num_dem_errors = 0
    for inst in dem:
        if inst.type != "error":
            continue
        num_dem_errors += 1
        prob = float(inst.args_copy()[0])
        d_set = frozenset(
            int(t.val) for t in inst.targets_copy() if t.is_relative_detector_id()
        )
        o_mask = 0
        for t in inst.targets_copy():
            if t.is_logical_observable_id():
                o_mask ^= 1 << int(t.val)
        key = (d_set, o_mask)
        dem_mechanisms.add(key)
        prev = dem_probabilities.get(key, 0.0)
        dem_probabilities[key] = prev * (1.0 - prob) + prob * (1.0 - prev)

    if num_dem_errors == 0:
        return {
            "ok": True,
            "has_noise": False,
            "num_dem_errors": 0,
            "graphlike_distance": None,
            "graphlike_note": None,
            "search_distance": None,
            "search_note": None,
            "d_circ": None,
            "witness_source": None,
            "dem_witness_confirmed": False,
            "witness": None,
            "errors": errors,
        }

    graphlike_witness: list[stim.ExplainedError] | None = None
    graphlike_note: str | None = None
    try:
        graphlike_witness = circuit.shortest_graphlike_error(
            ignore_ungraphlike_errors=True,
            canonicalize_circuit_errors=True,
        )
    except Exception as exc:
        graphlike_note = str(exc)

    search_witness: list[stim.ExplainedError] | None = None
    search_note: str | None = None
    cap = max(2, int(max_search_errors))
    for inc_flag in (False, True):
        try:
            cand = circuit.search_for_undetectable_logical_errors(
                dont_explore_detection_event_sets_with_size_above=cap,
                dont_explore_edges_with_degree_above=cap,
                dont_explore_edges_increasing_symptom_degree=inc_flag,
                canonicalize_circuit_errors=True,
            )
            if cand:
                search_witness = cand
                break
        except Exception as exc:
            search_note = str(exc)

    graphlike_dist = len(graphlike_witness) if graphlike_witness else None
    search_dist = len(search_witness) if search_witness else None

    best_witness: list[stim.ExplainedError] | None = None
    witness_source: str | None = None
    if graphlike_witness and search_witness:
        if len(search_witness) <= len(graphlike_witness):
            best_witness = search_witness
            witness_source = "search_for_undetectable_logical_errors"
        else:
            best_witness = graphlike_witness
            witness_source = "shortest_graphlike_error"
    elif search_witness:
        best_witness = search_witness
        witness_source = "search_for_undetectable_logical_errors"
    elif graphlike_witness:
        best_witness = graphlike_witness
        witness_source = "shortest_graphlike_error"

    witness_info: dict[str, Any] | None = None
    d_circ: int | None = None
    dem_witness_confirmed = False
    if best_witness is not None:
        witness_info = _serialize_explained_witness(
            best_witness,
            dem_mechanisms,
            num_observables,
            dem_probabilities=dem_probabilities,
            num_ticks=num_ticks,
        )
        d_circ = witness_info["weight"]
        dem_witness_confirmed = bool(witness_info["dem_witness_confirmed"])
        if not dem_witness_confirmed:
            errors.append(
                f"Extracted witness failed single-fault DEM confirmation "
                f"(matches={witness_info['single_fault_dem_matches']}/{witness_info['weight']}, "
                f"det_flips={witness_info['witness_detector_flips']}, "
                f"obs_flipped={witness_info['witness_observables_flipped']})."
            )
    else:
        errors.append(
            "No undetectable logical error witness found "
            f"(graphlike={graphlike_note}; search={search_note})."
        )

    ml_prob, ml_weight = _find_ml_graphlike_witness_prob(dem_probabilities)

    return {
        "ok": True,
        "has_noise": True,
        "num_dem_errors": num_dem_errors,
        "graphlike_distance": graphlike_dist,
        "graphlike_note": graphlike_note,
        "search_distance": search_dist,
        "search_note": search_note,
        "d_circ": d_circ,
        "witness_source": witness_source,
        "dem_witness_confirmed": dem_witness_confirmed,
        "witness": witness_info,
        "ml_graphlike_probability": _finite_or_none(ml_prob),
        "ml_graphlike_weight": ml_weight,
        "errors": errors,
    }


def _build_stim_lean_witness_snippet(
    *,
    circuit_name: str,
    noise_model: str,
    code_distance: int | None,
    d_circ: int | None,
    pi_hook_to_triggered: bool,
    noise_params: dict[str, Any] | None,
) -> str:
    """Emit a self-contained, core Lean 4.12 theorem witness (0 sorry, 0 custom axioms)."""
    safe_tag = re.sub(r"[^A-Za-z0-9_]", "_", circuit_name).strip("_") or "circuit"
    if safe_tag[0].isdigit():
        safe_tag = f"c_{safe_tag}"
    lines: list[str] = [
        f"-- Auto-generated by SeamForge v0.4.0 audit-stim ({safe_tag}, noise_model={noise_model}, pi_hook_to={pi_hook_to_triggered})",
        "namespace SeamForge.StimWitness",
        "",
        "def correctionOrder (d : Nat) : Nat := (d - 1) / 2",
        "",
    ]

    if code_distance is not None and d_circ is not None and code_distance > 0:
        if d_circ < code_distance:
            pi_milli = ((code_distance - d_circ) * 1000) // code_distance
            t_code = (code_distance - 1) // 2
            t_circ = (d_circ - 1) // 2
            if t_circ < t_code:
                lines.extend(
                    [
                        f"theorem stim_pi_hook_to_collapse_witness (d_meas : Nat) (h : d_meas ≤ {d_circ}) :",
                        f"    d_meas < {code_distance} ∧ correctionOrder d_meas < correctionOrder {code_distance} ∧",
                        f"    d_meas * 1000 + {pi_milli * code_distance} ≤ {code_distance * 1000} := by",
                        "  unfold correctionOrder",
                        "  omega",
                        "",
                    ]
                )
            else:
                lines.extend(
                    [
                        f"theorem stim_pi_hook_to_collapse_witness (d_meas : Nat) (h : d_meas ≤ {d_circ}) :",
                        f"    d_meas < {code_distance} ∧ d_meas * 1000 + {pi_milli * code_distance} ≤ {code_distance * 1000} := by",
                        "  omega",
                        "",
                    ]
                )
        else:
            lines.extend(
                [
                    f"theorem stim_distance_preserved_witness (d_meas : Nat) (h : {d_circ} ≤ d_meas) :",
                    f"    {code_distance} ≤ d_meas ∧ correctionOrder {code_distance} ≤ correctionOrder d_meas := by",
                    "  unfold correctionOrder",
                    "  omega",
                    "",
                ]
            )
    elif d_circ is not None and d_circ > 0:
        lines.extend(
            [
                f"theorem stim_fault_distance_witness (d_meas : Nat) (h : d_meas = {d_circ}) :",
                "    0 < d_meas ∧ 2 * correctionOrder d_meas + 1 ≤ d_meas := by",
                "  unfold correctionOrder",
                "  omega",
                "",
            ]
        )

    if noise_params is not None and noise_model == "biased":
        eta_int = max(1, int(round(float(noise_params["bias_eta"]))))
        if eta_int > 1:
            lines.extend(
                [
                    "theorem stim_biased_noise_dominance (p_x_scaled p_z_scaled : Nat)",
                    f"    (hpos : 0 < p_x_scaled) (hbias : p_z_scaled = {eta_int} * p_x_scaled) :",
                    "    p_x_scaled < p_z_scaled := by",
                    "  omega",
                    "",
                ]
            )
        else:
            lines.extend(
                [
                    "theorem stim_biased_noise_unit_ratio (p_x_scaled p_z_scaled : Nat)",
                    "    (hbias : p_z_scaled = p_x_scaled) : p_x_scaled ≤ p_z_scaled := by",
                    "  omega",
                    "",
                ]
            )
    elif noise_params is not None and noise_model == "coherent-twirl":
        p_coh = float(noise_params["p_coherent_z"])
        p_coh_ppb = int(round(p_coh * 1_000_000_000.0))
        lo_ppb = max(0, p_coh_ppb - 1)
        hi_ppb = p_coh_ppb + 1
        if p_coh_ppb > 0:
            lines.extend(
                [
                    "theorem stim_coherent_twirl_pz_witness (p_z_ppb : Nat)",
                    f"    (hlo : {lo_ppb} ≤ p_z_ppb) (hhi : p_z_ppb ≤ {hi_ppb}) :",
                    f"    0 < p_z_ppb + 1 ∧ p_z_ppb ≤ {hi_ppb} := by",
                    "  omega",
                    "",
                ]
            )

    lines.append("end SeamForge.StimWitness")
    return "\n".join(lines) + "\n"


def _analyze_single_stim_circuit(
    circuit_path: Path,
    *,
    max_search_errors: int = 4,
    noiseless_shots: int = 64,
    noise_model: str = "native",
    physical_error_rate: float = 0.001,
    bias_eta: float = 100.0,
    coherent_theta: float = 0.04,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if not circuit_path.exists():
        return {
            "path": str(circuit_path),
            "exists": False,
            "deterministic": False,
            "has_noise": False,
            "d_circ": None,
            "dem_witness_confirmed": False,
            "errors": [f"Circuit file not found: {circuit_path}"],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    sha = _file_sha256(circuit_path)
    errors: list[str] = []
    try:
        circuit = stim.Circuit.from_file(str(circuit_path))
    except Exception as exc:
        return {
            "path": str(circuit_path),
            "sha256": sha,
            "exists": True,
            "deterministic": False,
            "has_noise": False,
            "d_circ": None,
            "dem_witness_confirmed": False,
            "errors": [f"Failed to parse Stim circuit: {exc}"],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    num_qubits = int(circuit.num_qubits)
    num_detectors = int(circuit.num_detectors)
    num_observables = int(circuit.num_observables)
    num_measurements = int(circuit.num_measurements)
    num_ticks = int(circuit.num_ticks)

    if num_measurements == 0 and num_detectors == 0 and num_observables == 0:
        errors.append("Empty or trivial Stim circuit (0 measurements, 0 detectors, 0 observables).")
        return {
            "path": str(circuit_path),
            "sha256": sha,
            "exists": True,
            "num_qubits": num_qubits,
            "num_detectors": num_detectors,
            "num_observables": num_observables,
            "num_measurements": num_measurements,
            "num_ticks": num_ticks,
            "deterministic": False,
            "noiseless_detector_flips": 0,
            "noiseless_observable_flips": 0,
            "has_noise": False,
            "noise_injection_failed": False,
            "num_dem_errors": 0,
            "graphlike_distance": None,
            "search_distance": None,
            "d_circ": None,
            "witness_source": None,
            "dem_witness_confirmed": False,
            "witness": None,
            "noise_model": noise_model,
            "noise_params": None,
            "uniform_baseline": None,
            "errors": errors,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    # 1. Exact noiseless determinism check
    c_noiseless = circuit.without_noise()
    dem_noiseless_ok = True
    try:
        _ = c_noiseless.detector_error_model()
    except Exception as exc:
        dem_noiseless_ok = False
        errors.append(f"Noiseless detector_error_model failed (non-deterministic circuit): {exc}")

    noiseless_det_flips = 0
    noiseless_obs_flips = 0
    if dem_noiseless_ok:
        try:
            dets0, obs0 = c_noiseless.compile_detector_sampler(seed=2026).sample(
                noiseless_shots, separate_observables=True
            )
            noiseless_det_flips = int(dets0.sum())
            noiseless_obs_flips = int(obs0.sum())
            if noiseless_det_flips > 0 or noiseless_obs_flips > 0:
                errors.append(
                    f"Noiseless circuit produced non-zero flips "
                    f"(detectors={noiseless_det_flips}, observables={noiseless_obs_flips})."
                )
        except Exception as exc:
            dem_noiseless_ok = False
            errors.append(f"Noiseless detector sampling failed: {exc}")

    deterministic = bool(
        dem_noiseless_ok and noiseless_det_flips == 0 and noiseless_obs_flips == 0
    )

    if not deterministic:
        return {
            "path": str(circuit_path),
            "sha256": sha,
            "exists": True,
            "num_qubits": num_qubits,
            "num_detectors": num_detectors,
            "num_observables": num_observables,
            "num_measurements": num_measurements,
            "num_ticks": num_ticks,
            "deterministic": False,
            "noiseless_detector_flips": noiseless_det_flips,
            "noiseless_observable_flips": noiseless_obs_flips,
            "has_noise": False,
            "num_dem_errors": 0,
            "graphlike_distance": None,
            "search_distance": None,
            "d_circ": None,
            "witness_source": None,
            "dem_witness_confirmed": False,
            "witness": None,
            "noise_model": noise_model,
            "noise_params": None,
            "uniform_baseline": None,
            "errors": errors,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    # 2. Optional circuit-level noise-model injection (uniform / si1000 / biased / coherent-twirl)
    noise_params: dict[str, Any] | None = None
    eval_circuit = circuit
    uniform_baseline: dict[str, Any] | None = None
    if noise_model != "native":
        try:
            eval_circuit, noise_params = _inject_noise_onto_stim_circuit(
                circuit,
                noise_model=noise_model,
                physical_error_rate=physical_error_rate,
                bias_eta=bias_eta,
                coherent_theta=coherent_theta,
            )
        except Exception as exc:
            errors.append(f"Noise-model injection ({noise_model}) failed: {exc}")
            return {
                "path": str(circuit_path),
                "sha256": sha,
                "exists": True,
                "num_qubits": num_qubits,
                "num_detectors": num_detectors,
                "num_observables": num_observables,
                "num_measurements": num_measurements,
                "num_ticks": num_ticks,
                "deterministic": True,
                "noiseless_detector_flips": 0,
                "noiseless_observable_flips": 0,
                "has_noise": False,
                "noise_injection_failed": True,
                "num_dem_errors": 0,
                "graphlike_distance": None,
                "search_distance": None,
                "d_circ": None,
                "witness_source": None,
                "dem_witness_confirmed": False,
                "witness": None,
                "noise_model": noise_model,
                "noise_params": None,
                "uniform_baseline": None,
                "errors": errors,
                "elapsed_s": round(time.perf_counter() - t0, 4),
            }

        # Uniform depolarizing baseline on the identical noiseless circuit for exact relative comparison
        p_ref = (
            float(physical_error_rate)
            if physical_error_rate > 0.0
            else max(float(noise_params["p_coherent_z"]), 1e-6)
        )
        c_unif, _ = _inject_noise_onto_stim_circuit(
            circuit,
            noise_model="uniform",
            physical_error_rate=min(p_ref, 0.2),
        )
        unif_dem = _extract_dem_and_witness(
            c_unif,
            max_search_errors=max_search_errors,
            num_observables=num_observables,
            num_ticks=int(c_unif.num_ticks),
        )
        unif_w = unif_dem.get("witness") or {}
        unif_ml_p = unif_dem.get("ml_graphlike_probability")
        uniform_baseline = {
            "p_ref": p_ref,
            "d_circ_uniform": unif_dem.get("d_circ"),
            "witness_probability_uniform": (
                unif_ml_p if unif_ml_p is not None else unif_w.get("witness_probability")
            ),
            "ml_graphlike_probability_uniform": unif_ml_p,
            "witness_log10_probability_uniform": unif_w.get("witness_log10_probability"),
        }

    # 3. Exact DEM extraction & undetectable logical witness search
    dem_res = _extract_dem_and_witness(
        eval_circuit,
        max_search_errors=max_search_errors,
        num_observables=num_observables,
        num_ticks=int(eval_circuit.num_ticks),
    )
    errors.extend(dem_res["errors"])

    noise_summary: dict[str, Any] | None = None
    if noise_params is not None:
        px, py, pz = noise_params["p1_gate"]
        noise_summary = {
            "noise_model": noise_params["noise_model"],
            "physical_error_rate": noise_params["physical_error_rate"],
            "bias_eta": noise_params["bias_eta"],
            "coherent_theta": noise_params["coherent_theta"],
            "p_coherent_z": round(float(noise_params["p_coherent_z"]), 10),
            "p1_x": round(float(px), 10),
            "p1_y": round(float(py), 10),
            "p1_z": round(float(pz), 10),
            "eta_effective": noise_params["eta_effective"],
            "p_reset_x": round(float(noise_params["p_reset_x"]), 10),
            "p_reset_z": round(float(noise_params["p_reset_z"]), 10),
            "p_meas_x": round(float(noise_params["p_meas_x"]), 10),
            "p_meas_z": round(float(noise_params["p_meas_z"]), 10),
        }

    return {
        "path": str(circuit_path),
        "sha256": sha,
        "exists": True,
        "num_qubits": num_qubits,
        "num_detectors": num_detectors,
        "num_observables": num_observables,
        "num_measurements": num_measurements,
        "num_ticks": num_ticks,
        "deterministic": True if dem_res["ok"] else False,
        "noiseless_detector_flips": 0,
        "noiseless_observable_flips": 0,
        "has_noise": dem_res["has_noise"],
        "num_dem_errors": dem_res["num_dem_errors"],
        "graphlike_distance": dem_res["graphlike_distance"],
        "graphlike_note": dem_res["graphlike_note"],
        "search_distance": dem_res["search_distance"],
        "search_note": dem_res["search_note"],
        "d_circ": dem_res["d_circ"],
        "witness_source": dem_res["witness_source"],
        "dem_witness_confirmed": dem_res["dem_witness_confirmed"],
        "witness": dem_res["witness"],
        "ml_graphlike_probability": dem_res.get("ml_graphlike_probability"),
        "ml_graphlike_weight": dem_res.get("ml_graphlike_weight"),
        "noise_model": noise_model,
        "noise_params": noise_summary,
        "uniform_baseline": uniform_baseline,
        "errors": errors,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def audit_stim(
    circuit_path: str | Path,
    *,
    code_distance: int | None = None,
    fine_circuit_path: str | Path | None = None,
    max_search_errors: int = 4,
    noise_model: str = "native",
    physical_error_rate: float = 0.001,
    bias_eta: float = 100.0,
    coherent_theta: float = 0.04,
    emit_lean_path: str | Path | None = None,
    seal_path: str | Path | None = None,
    seed: str = "seamforge-audit-stim-v1",
) -> dict[str, Any]:
    """Audit any external `.stim` circuit for determinism, hook collapse, noise bias/coherence, and round invariance."""
    t0 = time.perf_counter()
    std_path = Path(circuit_path)
    std_rep = _analyze_single_stim_circuit(
        std_path,
        max_search_errors=max_search_errors,
        noise_model=noise_model,
        physical_error_rate=physical_error_rate,
        bias_eta=bias_eta,
        coherent_theta=coherent_theta,
    )

    fine_rep: dict[str, Any] | None = None
    round_invariance_passed: bool | None = None
    quarantine_reasons: list[str] = []

    d_circ_std = std_rep.get("d_circ")
    d_circ_fine: int | None = None

    if not std_rep["deterministic"]:
        quarantine_reasons.append("non_deterministic_standard_circuit")
    elif std_rep.get("noise_injection_failed"):
        quarantine_reasons.append(f"noise_model_injection_failed_standard({noise_model})")
    elif noise_model != "native" and not std_rep["has_noise"]:
        quarantine_reasons.append(f"injected_noise_empty_dem_standard({noise_model})")
    elif std_rep["has_noise"] and not std_rep["dem_witness_confirmed"]:
        quarantine_reasons.append("unconfirmed_dem_witness_standard")
    elif std_rep.get("errors"):
        quarantine_reasons.append(f"standard_circuit_errors(count={len(std_rep['errors'])})")

    if fine_circuit_path is not None:
        fine_rep = _analyze_single_stim_circuit(
            Path(fine_circuit_path),
            max_search_errors=max_search_errors,
            noise_model=noise_model,
            physical_error_rate=physical_error_rate,
            bias_eta=bias_eta,
            coherent_theta=coherent_theta,
        )
        d_circ_fine = fine_rep.get("d_circ")
        if not fine_rep["deterministic"]:
            quarantine_reasons.append("non_deterministic_fine_circuit")
        elif fine_rep.get("noise_injection_failed"):
            quarantine_reasons.append(f"noise_model_injection_failed_fine({noise_model})")
        elif noise_model != "native" and not fine_rep["has_noise"]:
            quarantine_reasons.append(f"injected_noise_empty_dem_fine({noise_model})")
        elif fine_rep["has_noise"] and not fine_rep["dem_witness_confirmed"]:
            quarantine_reasons.append("unconfirmed_dem_witness_fine")
        elif fine_rep.get("errors"):
            quarantine_reasons.append(f"fine_circuit_errors(count={len(fine_rep['errors'])})")

        if (
            std_rep["deterministic"]
            and fine_rep["deterministic"]
            and d_circ_std is not None
            and d_circ_fine is not None
            and d_circ_std == d_circ_fine
            and std_rep["dem_witness_confirmed"]
            and fine_rep["dem_witness_confirmed"]
        ):
            round_invariance_passed = True
        else:
            round_invariance_passed = False
            if d_circ_std != d_circ_fine:
                quarantine_reasons.append(
                    f"round_depth_distance_mismatch(std={d_circ_std}, fine={d_circ_fine})"
                )

    hook_collapse_detected: bool | None = None
    distance_retention: float | None = None
    distance_ok = True
    if code_distance is not None:
        if d_circ_std is None:
            hook_collapse_detected = True
            distance_retention = 0.0
            distance_ok = False
        else:
            hook_collapse_detected = d_circ_std < code_distance
            distance_retention = round(d_circ_std / max(code_distance, 1), 6)
            distance_ok = d_circ_std >= code_distance

    # Uniform-normalized effective suppression distance & coherent floor degradation
    std_witness = std_rep.get("witness") or {}
    unif_base = std_rep.get("uniform_baseline") or {}
    wp_model = (
        std_rep.get("ml_graphlike_probability")
        if std_rep.get("ml_graphlike_probability") is not None
        else std_witness.get("witness_probability")
    )
    wp_unif = unif_base.get("witness_probability_uniform")
    d_circ_unif = unif_base.get("d_circ_uniform")

    d_eff_weighted: float | None = None
    witness_amplification_ratio: float | None = None
    if (
        wp_model is not None
        and wp_unif is not None
        and wp_model > 0.0
        and wp_unif > 0.0
        and d_circ_unif is not None
    ):
        log_u = math.log(wp_unif)
        if abs(log_u) > 1e-12:
            d_eff_weighted = round(float(d_circ_unif) * (math.log(wp_model) / log_u), 4)
        witness_amplification_ratio = round(wp_model / wp_unif, 6)

    noise_summary = std_rep.get("noise_params")
    p_coh_z = float(noise_summary["p_coherent_z"]) if noise_summary else 0.0
    coherent_floor_degradation = bool(
        noise_model == "coherent-twirl"
        and code_distance is not None
        and d_eff_weighted is not None
        and p_coh_z > 2.0 * max(float(physical_error_rate), 1e-12)
        and d_eff_weighted < float(code_distance) - 1.0
    )

    pi_hook_to_triggered = bool(
        (
            code_distance is not None
            and d_circ_std is not None
            and d_circ_std < code_distance
            and std_rep["dem_witness_confirmed"]
        )
        or (
            d_circ_unif is not None
            and d_circ_std is not None
            and d_circ_std < d_circ_unif
            and std_rep["dem_witness_confirmed"]
        )
    )
    pi_hook_to_value: float | None = None
    if code_distance is not None and d_circ_std is not None and code_distance > 0:
        pi_hook_to_value = round(max(0.0, (code_distance - d_circ_std) / float(code_distance)), 6)

    effective_distance_reduced = bool(
        hook_collapse_detected
        or coherent_floor_degradation
        or (d_circ_unif is not None and d_circ_std is not None and d_circ_std < d_circ_unif)
    )

    lean_witness_snippet = _build_stim_lean_witness_snippet(
        circuit_name=std_path.stem,
        noise_model=noise_model,
        code_distance=code_distance,
        d_circ=d_circ_std,
        pi_hook_to_triggered=pi_hook_to_triggered,
        noise_params=noise_summary,
    )
    emitted_lean_file: str | None = None
    if emit_lean_path is not None:
        lean_out = Path(emit_lean_path)
        lean_out.parent.mkdir(parents=True, exist_ok=True)
        lean_out.write_text(lean_witness_snippet, encoding="utf-8")
        emitted_lean_file = str(lean_out)

    qualified = len(quarantine_reasons) == 0
    if not qualified:
        evidence_tier = "D"
    elif fine_rep is not None and round_invariance_passed is True:
        evidence_tier = "C"
    elif std_rep["has_noise"] and std_rep["dem_witness_confirmed"]:
        evidence_tier = "B"
    else:
        evidence_tier = "B"

    # Hook collapse or coherent-floor effective distance collapse triggers exit 1
    passed = bool(
        std_rep["deterministic"]
        and qualified
        and distance_ok
        and not coherent_floor_degradation
    )

    payload: dict[str, Any] = {
        "schema": "seamforge.audit_stim.v2" if noise_model != "native" else "seamforge.audit_stim.v1",
        "stim_version": stim.__version__,
        "passed": passed,
        "exit_code": 0 if passed else 1,
        "qualified": qualified,
        "evidence_tier": evidence_tier,
        "deterministic": std_rep["deterministic"],
        "noise_model": noise_model,
        "noise_params": noise_summary,
        "code_distance_expected": code_distance,
        "d_circ": d_circ_std,
        "d_circ_fine": d_circ_fine,
        "d_circ_uniform_baseline": d_circ_unif,
        "d_eff_weighted": d_eff_weighted,
        "witness_amplification_ratio": witness_amplification_ratio,
        "graphlike_distance": std_rep.get("graphlike_distance"),
        "search_distance": std_rep.get("search_distance"),
        "hook_collapse_detected": hook_collapse_detected,
        "coherent_floor_degradation": coherent_floor_degradation,
        "effective_distance_reduced": effective_distance_reduced,
        "pi_hook_to_triggered": pi_hook_to_triggered,
        "pi_hook_to_value": pi_hook_to_value,
        "distance_retention": distance_retention,
        "dem_witness_confirmed": std_rep["dem_witness_confirmed"],
        "round_invariance_passed": round_invariance_passed,
        "quarantine_reasons": quarantine_reasons,
        "max_search_errors": int(max_search_errors),
        "lean_witness_snippet": lean_witness_snippet,
        "emitted_lean_path": emitted_lean_file,
        "standard": std_rep,
        "fine": fine_rep,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    receipt_info = _seal_report(
        payload,
        seal_path,
        artifact_type="seamforge_audit_stim",
        key_id="seamforge-audit-stim",
        seed=seed,
    )
    if receipt_info:
        payload["receipt"] = receipt_info
    return payload


def format_audit_stim_report(report: dict[str, Any]) -> str:
    status = "PASS" if report["passed"] else "FAIL"
    std = report["standard"]
    lines = [
        f"[audit-stim: {status}] Tier {report['evidence_tier']} "
        f"(qualified={report['qualified']}, noise={report.get('noise_model', 'native')}) | "
        f"circuit={std['path']}",
        f"  Geometry   : qubits={std.get('num_qubits', 0)}, detectors={std.get('num_detectors', 0)}, "
        f"observables={std.get('num_observables', 0)}, ticks={std.get('num_ticks', 0)}",
        f"  Noiseless  : deterministic={report['deterministic']} "
        f"(det_flips={std.get('noiseless_detector_flips', 0)}, "
        f"obs_flips={std.get('noiseless_observable_flips', 0)})",
        f"  Distance   : d_circ={report['d_circ']} "
        f"(graphlike={report['graphlike_distance']}, search={report['search_distance']}, "
        f"expected={report['code_distance_expected']}, hook_collapse={report['hook_collapse_detected']}, "
        f"pi_hook_to={report.get('pi_hook_to_triggered')})",
        f"  DEM Proof  : confirmed={report['dem_witness_confirmed']} "
        f"(source={std.get('witness_source')})",
    ]
    if report.get("noise_params"):
        np_info = report["noise_params"]
        lines.append(
            f"  Noise      : model={np_info['noise_model']}, p={np_info['physical_error_rate']}, "
            f"eta_eff={np_info['eta_effective']}, p_coh_z={np_info['p_coherent_z']}, "
            f"d_eff_weighted={report.get('d_eff_weighted')}, "
            f"amp_ratio={report.get('witness_amplification_ratio')}"
        )
    if report["fine"] is not None:
        lines.append(
            f"  Round Gate : d_circ_std={report['d_circ']} vs d_circ_fine={report['d_circ_fine']} "
            f"(round_invariance_passed={report['round_invariance_passed']})"
        )
    if report.get("emitted_lean_path"):
        lines.append(f"  Lean Proof : emitted to {report['emitted_lean_path']}")
    for reason in report.get("quarantine_reasons", []):
        lines.append(f"  QUARANTINE : {reason}")
    for err in std.get("errors", []):
        lines.append(f"  ERROR      : {err}")
    if "receipt" in report:
        rcpt = report["receipt"]
        lines.append(
            f"  Sealed     : {rcpt['seal_path']} "
            f"(merkle={rcpt['merkle_root_hex'][:16]}..., pubkey={rcpt['public_key_hex'][:16]}...)"
        )
    return "\n".join(lines)


# ===========================================================================
# Tool 3: seamforge wrap-ccx <deck.inp>
# ===========================================================================


_STA_ROW_RE = re.compile(
    r"^\s*(\d+)\s+(\d+)\s+(\d+)(U?)\s+(\d+)\s+"
    r"([+-]?\d+\.\d+E[+-]?\d+)\s+([+-]?\d+\.\d+E[+-]?\d+)\s+([+-]?\d+\.\d+E[+-]?\d+)",
    re.IGNORECASE,
)

_CVG_ROW_RE = re.compile(
    r"^\s*(\d+)\s+(\d+)\s+(\d+)(U?)\s+(\d+)(U?)\s+(\d+)\s+"
    r"([+-]?\d+\.\d+E[+-]?\d+)\s+([+-]?\d+\.\d+E[+-]?\d+)\s+"
    r"([+-]?\d+\.\d+E[+-]?\d+)\s+([+-]?\d+\.\d+E[+-]?\d+)",
    re.IGNORECASE,
)

_FLOAT_TOKEN_RE = re.compile(r"[+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[EeDd][+-]?\d+)?")


def _detect_ccx_version(ccx_path: str) -> str:
    try:
        proc = subprocess.run(
            [ccx_path, "-v"],
            capture_output=True,
            text=True,
            timeout=10.0,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        m = re.search(r"Version\s+([0-9][0-9A-Za-z._-]*)", combined, re.IGNORECASE)
        if m:
            return m.group(1)
        return combined.splitlines()[0].strip() if combined else "unknown"
    except Exception:
        return "unknown"


def _copy_included_files(deck_path: Path, dst_dir: Path) -> list[str]:
    """Recursively copy any `*INCLUDE, INPUT=...` files referenced by a CalculiX deck."""
    copied: list[str] = []
    seen: set[Path] = set()
    queue = [deck_path.resolve()]
    base_dir = deck_path.resolve().parent

    while queue:
        cur = queue.pop(0)
        if cur in seen or not cur.exists():
            continue
        seen.add(cur)
        text = cur.read_text(encoding="utf-8", errors="replace")
        for m in _INCLUDE_CARD_RE.finditer(text):
            raw_inc = m.group(1).strip().strip('"').strip("'")
            inc_src = (cur.parent / raw_inc).resolve()
            if inc_src.exists() and inc_src.is_file():
                try:
                    rel = inc_src.relative_to(base_dir)
                except ValueError:
                    rel = Path(inc_src.name)
                inc_dst = dst_dir / rel
                inc_dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(inc_src, inc_dst)
                copied.append(str(rel))
                queue.append(inc_src)
    return copied


def _parse_sta_file(sta_path: Path) -> dict[str, Any]:
    if not sta_path.exists():
        return {
            "exists": False,
            "total_rows": 0,
            "converged_increments": 0,
            "unconverged_cutbacks": 0,
            "cutback_attempts": 0,
            "total_steps": 0,
            "total_iterations": 0,
            "final_total_time": None,
        }
    total_rows = 0
    converged_incs = 0
    unconverged_cutbacks = 0
    cutback_attempts = 0
    steps: set[int] = set()
    total_iters = 0
    final_tot_time: float | None = None

    for line in sta_path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = _STA_ROW_RE.match(line)
        if not m:
            continue
        total_rows += 1
        step = int(m.group(1))
        att = int(m.group(3))
        unconv_flag = m.group(4).upper() == "U"
        itrs = int(m.group(5))
        tot_t = float(m.group(6))
        steps.add(step)
        total_iters += itrs
        if unconv_flag:
            unconverged_cutbacks += 1
            cutback_attempts += 1
        else:
            converged_incs += 1
            final_tot_time = tot_t
            if att > 1:
                cutback_attempts += 1

    return {
        "exists": True,
        "total_rows": total_rows,
        "converged_increments": converged_incs,
        "unconverged_cutbacks": unconverged_cutbacks,
        "cutback_attempts": cutback_attempts,
        "total_steps": len(steps),
        "total_iterations": total_iters,
        "final_total_time": _finite_or_none(final_tot_time),
    }


def _parse_cvg_file(cvg_path: Path) -> dict[str, Any]:
    if not cvg_path.exists():
        return {
            "exists": False,
            "total_rows": 0,
            "unconverged_rows": 0,
            "max_iter_in_step": 0,
            "final_resid_force_pct": None,
            "final_corr_disp_pct": None,
        }
    total_rows = 0
    unconv_rows = 0
    max_iter = 0
    final_rf: float | None = None
    final_cd: float | None = None

    for line in cvg_path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = _CVG_ROW_RE.match(line)
        if not m:
            continue
        total_rows += 1
        att_u = m.group(4).upper() == "U"
        itr = int(m.group(5))
        itr_u = m.group(6).upper() == "U"
        rf_pct = float(m.group(8))
        cd_pct = float(m.group(9))
        if att_u or itr_u:
            unconv_rows += 1
        if itr > max_iter:
            max_iter = itr
        final_rf = rf_pct
        final_cd = cd_pct

    return {
        "exists": True,
        "total_rows": total_rows,
        "unconverged_rows": unconv_rows,
        "max_iter_in_step": max_iter,
        "final_resid_force_pct": _finite_or_none(final_rf),
        "final_corr_disp_pct": _finite_or_none(final_cd),
    }


def _von_mises(sxx: float, syy: float, szz: float, sxy: float, sxz: float, syz: float) -> float:
    return math.sqrt(
        0.5
        * (
            (sxx - syy) ** 2
            + (syy - szz) ** 2
            + (szz - sxx) ** 2
            + 6.0 * (sxy * sxy + sxz * sxz + syz * syz)
        )
    )


def _parse_dat_file(dat_path: Path) -> dict[str, Any]:
    """Parse peak displacements, von Mises stresses, and total forces from CalculiX `.dat`."""
    if not dat_path.exists():
        return {
            "exists": False,
            "all_finite": True,
            "max_displacement_mag": None,
            "max_displacement_component": None,
            "peak_displacement_node": None,
            "num_displacement_nodes": 0,
            "max_von_mises_stress": None,
            "max_stress_component": None,
            "peak_stress_element": None,
            "num_stress_points": 0,
            "reaction_force_total": None,
            "reaction_force_mag": None,
        }

    lines = dat_path.read_text(encoding="utf-8", errors="replace").splitlines()
    all_finite = True

    # Track latest timestamp so multi-set prints within the final increment combine cleanly
    disp_blocks: list[tuple[int, float, float]] = []  # (node, mag, max_comp)
    stress_blocks: list[tuple[int, float, float]] = []  # (elem, vm, max_comp)
    reaction_total: list[float] | None = None
    last_disp_time: str | None = None
    last_stress_time: str | None = None

    mode: str | None = None
    cur_time_tag: str = ""
    cur_disp: list[tuple[int, float, float]] = []
    cur_stress: list[tuple[int, float, float]] = []

    def _extract_time_tag(header_line: str) -> str:
        m = re.search(r"\band\s+time\s+([+-]?\S+)", header_line, re.IGNORECASE)
        return m.group(1) if m else ""

    def _flush() -> None:
        nonlocal disp_blocks, stress_blocks, last_disp_time, last_stress_time
        if cur_disp:
            if last_disp_time is None or cur_time_tag != last_disp_time:
                disp_blocks = list(cur_disp)
                last_disp_time = cur_time_tag
            else:
                disp_blocks.extend(cur_disp)
        if cur_stress:
            if last_stress_time is None or cur_time_tag != last_stress_time:
                stress_blocks = list(cur_stress)
                last_stress_time = cur_time_tag
            else:
                stress_blocks.extend(cur_stress)

    for line in lines:
        low = line.strip().lower()
        if not low:
            continue
        if low.startswith("displacements ("):
            _flush()
            cur_disp = []
            cur_stress = []
            cur_time_tag = _extract_time_tag(line)
            mode = "disp"
            continue
        if low.startswith("stresses ("):
            _flush()
            cur_disp = []
            cur_stress = []
            cur_time_tag = _extract_time_tag(line)
            mode = "stress"
            continue
        if low.startswith("total force ("):
            _flush()
            cur_disp = []
            cur_stress = []
            mode = "total_force"
            continue
        if any(
            low.startswith(hdr)
            for hdr in (
                "forces (",
                "strains (",
                "temperatures (",
                "heat flux (",
                "s t e p",
                "increment",
                "e i g e n v a l u e",
            )
        ):
            _flush()
            cur_disp = []
            cur_stress = []
            mode = None
            continue

        parts = line.split()
        if mode == "disp" and len(parts) == 4:
            try:
                nid = int(parts[0])
                vx, vy, vz = float(parts[1]), float(parts[2]), float(parts[3])
            except ValueError:
                continue
            if not (math.isfinite(vx) and math.isfinite(vy) and math.isfinite(vz)):
                all_finite = False
                continue
            mag = math.sqrt(vx * vx + vy * vy + vz * vz)
            mc = max(abs(vx), abs(vy), abs(vz))
            cur_disp.append((nid, mag, mc))
        elif mode == "stress" and len(parts) == 8:
            try:
                eid = int(parts[0])
                _ip = int(parts[1])
                sxx, syy, szz, sxy, sxz, syz = (float(x) for x in parts[2:8])
            except ValueError:
                continue
            if not all(math.isfinite(x) for x in (sxx, syy, szz, sxy, sxz, syz)):
                all_finite = False
                continue
            vm = _von_mises(sxx, syy, szz, sxy, sxz, syz)
            mc = max(abs(sxx), abs(syy), abs(szz), abs(sxy), abs(sxz), abs(syz))
            cur_stress.append((eid, vm, mc))
        elif mode == "total_force" and len(parts) == 3:
            try:
                fx, fy, fz = float(parts[0]), float(parts[1]), float(parts[2])
            except ValueError:
                continue
            if all(math.isfinite(x) for x in (fx, fy, fz)):
                reaction_total = [fx, fy, fz]
            else:
                all_finite = False
            mode = None

    _flush()

    max_disp_mag: float | None = None
    max_disp_comp: float | None = None
    peak_disp_node: int | None = None
    if disp_blocks:
        best_d = max(disp_blocks, key=lambda x: x[1])
        peak_disp_node = best_d[0]
        max_disp_mag = best_d[1]
        max_disp_comp = max(x[2] for x in disp_blocks)

    max_vm: float | None = None
    max_s_comp: float | None = None
    peak_s_elem: int | None = None
    if stress_blocks:
        best_s = max(stress_blocks, key=lambda x: x[1])
        peak_s_elem = best_s[0]
        max_vm = best_s[1]
        max_s_comp = max(x[2] for x in stress_blocks)

    rf_mag = (
        math.sqrt(sum(c * c for c in reaction_total))
        if reaction_total is not None
        else None
    )
    return {
        "exists": True,
        "all_finite": all_finite,
        "max_displacement_mag": _finite_or_none(max_disp_mag),
        "max_displacement_component": _finite_or_none(max_disp_comp),
        "peak_displacement_node": peak_disp_node,
        "num_displacement_nodes": len(disp_blocks),
        "max_von_mises_stress": _finite_or_none(max_vm),
        "max_stress_component": _finite_or_none(max_s_comp),
        "peak_stress_element": peak_s_elem,
        "num_stress_points": len(stress_blocks),
        "reaction_force_total": reaction_total,
        "reaction_force_mag": _finite_or_none(rf_mag),
    }


def _parse_frd_fallback(frd_path: Path) -> dict[str, Any]:
    """Fallback parser for CalculiX ASCII `.frd` DISP and STRESS blocks."""
    out: dict[str, Any] = {
        "max_displacement_mag": None,
        "max_displacement_component": None,
        "peak_displacement_node": None,
        "max_von_mises_stress": None,
        "max_stress_component": None,
        "all_finite": True,
    }
    if not frd_path.exists():
        return out

    mode: str | None = None
    disp_rows: list[tuple[int, float, float]] = []
    stress_rows: list[tuple[int, float, float]] = []

    for line in frd_path.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith(" -4"):
            if "DISP" in line:
                mode = "disp"
                disp_rows = []
            elif "STRESS" in line:
                mode = "stress"
                stress_rows = []
            else:
                mode = None
            continue
        if line.startswith(" -3"):
            mode = None
            continue
        if not line.startswith(" -1") or mode is None:
            continue

        # Fixed-width FRD node line: " -1" (3) + node_id (10) + 12-char floats
        try:
            nid = int(line[3:13].strip())
        except ValueError:
            continue
        raw_vals = line[13:]
        nums = [raw_vals[i : i + 12] for i in range(0, len(raw_vals), 12) if raw_vals[i : i + 12].strip()]
        try:
            vals = [float(x) for x in nums]
        except ValueError:
            continue
        if not all(math.isfinite(x) for x in vals):
            out["all_finite"] = False
            continue
        if mode == "disp" and len(vals) >= 3:
            vx, vy, vz = vals[0], vals[1], vals[2]
            disp_rows.append((nid, math.sqrt(vx * vx + vy * vy + vz * vz), max(abs(vx), abs(vy), abs(vz))))
        elif mode == "stress" and len(vals) >= 6:
            sxx, syy, szz, sxy, syz, sxz = vals[0], vals[1], vals[2], vals[3], vals[4], vals[5]
            stress_rows.append((nid, _von_mises(sxx, syy, szz, sxy, sxz, syz), max(abs(x) for x in vals[:6])))

    if disp_rows:
        best_d = max(disp_rows, key=lambda x: x[1])
        out["peak_displacement_node"] = best_d[0]
        out["max_displacement_mag"] = _finite_or_none(best_d[1])
        out["max_displacement_component"] = _finite_or_none(max(x[2] for x in disp_rows))
    if stress_rows:
        best_s = max(stress_rows, key=lambda x: x[1])
        out["max_von_mises_stress"] = _finite_or_none(best_s[1])
        out["max_stress_component"] = _finite_or_none(max(x[2] for x in stress_rows))
    return out


def _run_single_ccx_deck(
    deck_path: Path,
    ccx_path: str,
    *,
    timeout_s: float = 180.0,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if not deck_path.exists():
        return {
            "path": str(deck_path),
            "exists": False,
            "healthy": False,
            "returncode": -1,
            "job_finished": False,
            "errors": [f"Input deck not found: {deck_path}"],
            "warnings": [],
            "negative_eigenvalue_count": 0,
            "unconverged_cutbacks": 0,
            "observables": {},
            "failure_reasons": [f"deck_not_found({deck_path})"],
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    sha = _file_sha256(deck_path)
    with tempfile.TemporaryDirectory(prefix="seamforge_wrap_ccx_") as tmpdir:
        wdir = Path(tmpdir)
        job_inp = wdir / "job.inp"
        shutil.copy2(deck_path, job_inp)
        included_files = _copy_included_files(deck_path, wdir)

        env = dict(os.environ)
        env.setdefault("OMP_NUM_THREADS", "4")
        timed_out = False
        try:
            proc = subprocess.run(
                [ccx_path, "-i", "job"],
                cwd=str(wdir),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            rc = int(proc.returncode)
            stdout = proc.stdout
            stderr = proc.stderr
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            rc = 124
            stdout = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
            stderr = (exc.stderr or "") if isinstance(exc.stderr, str) else ""

        spooles_txt = ""
        spooles_path = wdir / "spooles.out"
        if spooles_path.exists():
            spooles_txt = spooles_path.read_text(encoding="utf-8", errors="replace")

        combined = "\n".join([stdout, stderr, spooles_txt])
        job_finished = "job finished" in stdout.lower()

        error_lines: list[str] = []
        warning_lines: list[str] = []
        for raw_line in combined.splitlines():
            stripped = raw_line.strip()
            low = stripped.lower()
            if "*error" in low:
                if stripped not in error_lines:
                    error_lines.append(stripped)
            elif "*warning" in low:
                if stripped not in warning_lines:
                    warning_lines.append(stripped)

        neg_eig_matches = re.findall(
            r"negative\s+eigenvalue|eigenvalues?\s+are\s+negative|"
            r"matrix\s+is\s+not\s+positive\s+definite|zero\s+pivot|nonpositive\s+jacobian",
            combined,
            flags=re.IGNORECASE,
        )
        negative_eigenvalue_count = len(neg_eig_matches)

        sta_info = _parse_sta_file(wdir / "job.sta")
        cvg_info = _parse_cvg_file(wdir / "job.cvg")
        dat_info = _parse_dat_file(wdir / "job.dat")

        # Fallback to .frd when deck requested *NODE FILE / *EL FILE instead of *NODE PRINT
        frd_used = False
        if (
            dat_info["max_displacement_mag"] is None
            or dat_info["max_von_mises_stress"] is None
        ) and (wdir / "job.frd").exists():
            frd_info = _parse_frd_fallback(wdir / "job.frd")
            if not frd_info["all_finite"]:
                dat_info["all_finite"] = False
            if dat_info["max_displacement_mag"] is None and frd_info["max_displacement_mag"] is not None:
                dat_info["max_displacement_mag"] = frd_info["max_displacement_mag"]
                dat_info["max_displacement_component"] = frd_info["max_displacement_component"]
                dat_info["peak_displacement_node"] = frd_info["peak_displacement_node"]
                frd_used = True
            if dat_info["max_von_mises_stress"] is None and frd_info["max_von_mises_stress"] is not None:
                dat_info["max_von_mises_stress"] = frd_info["max_von_mises_stress"]
                dat_info["max_stress_component"] = frd_info["max_stress_component"]
                frd_used = True

    stdout_cutback_hits = len(
        re.findall(
            r"too many cutbacks|increment size smaller than minimum|"
            r"divergence;\s*the increment size is decreased|"
            r"too slow convergence;\s*the increment size is decreased",
            combined,
            flags=re.IGNORECASE,
        )
    )
    unconverged_cutbacks = max(
        int(sta_info["unconverged_cutbacks"]),
        int(cvg_info["unconverged_rows"]),
        stdout_cutback_hits,
    )

    failure_reasons: list[str] = []
    if timed_out:
        failure_reasons.append(f"ccx_timeout({timeout_s:.1f}s)")
    if rc != 0:
        failure_reasons.append(f"ccx_nonzero_exit(rc={rc})")
    if not job_finished:
        failure_reasons.append("ccx_missing_job_finished")
    if error_lines:
        failure_reasons.append(f"ccx_errors(count={len(error_lines)})")
    if negative_eigenvalue_count > 0:
        failure_reasons.append(f"negative_eigenvalues_or_singular(count={negative_eigenvalue_count})")
    if unconverged_cutbacks > 0:
        failure_reasons.append(f"unconverged_cutbacks(count={unconverged_cutbacks})")
    if not dat_info["all_finite"]:
        failure_reasons.append("non_finite_observables")

    healthy = len(failure_reasons) == 0

    observables = {
        "max_displacement_mag": dat_info["max_displacement_mag"],
        "max_displacement_component": dat_info["max_displacement_component"],
        "peak_displacement_node": dat_info["peak_displacement_node"],
        "max_von_mises_stress": dat_info["max_von_mises_stress"],
        "max_stress_component": dat_info["max_stress_component"],
        "peak_stress_element": dat_info["peak_stress_element"],
        "reaction_force_total": dat_info["reaction_force_total"],
        "reaction_force_mag": dat_info["reaction_force_mag"],
        "frd_fallback_used": frd_used,
    }

    return {
        "path": str(deck_path),
        "sha256": sha,
        "exists": True,
        "included_files": included_files,
        "healthy": healthy,
        "returncode": rc,
        "job_finished": job_finished,
        "errors": error_lines,
        "warnings": warning_lines[:20],
        "negative_eigenvalue_count": negative_eigenvalue_count,
        "unconverged_cutbacks": unconverged_cutbacks,
        "sta": sta_info,
        "cvg": cvg_info,
        "observables": observables,
        "failure_reasons": failure_reasons,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _compute_mesh_refinement_errors(
    coarse_obs: dict[str, Any],
    fine_obs: dict[str, Any],
) -> tuple[float | None, dict[str, float]]:
    """Compute relative h -> h/2 refinement errors across shared scalar observables."""
    keys = (
        "max_displacement_mag",
        "max_displacement_component",
        "max_von_mises_stress",
        "max_stress_component",
        "reaction_force_mag",
    )
    per_metric: dict[str, float] = {}
    for k in keys:
        vc = coarse_obs.get(k)
        vf = fine_obs.get(k)
        if vc is None or vf is None:
            continue
        fc, ff = float(vc), float(vf)
        if not (math.isfinite(fc) and math.isfinite(ff)):
            per_metric[k] = 1e6
            continue
        denom = max(abs(ff), 1e-12)
        per_metric[k] = round(abs(ff - fc) / denom, 8)
    if not per_metric:
        return None, {}
    return max(per_metric.values()), per_metric


def wrap_ccx(
    deck_path: str | Path,
    *,
    fine_deck_path: str | Path | None = None,
    ccx_bin: str | Path | None = None,
    mesh_tol: float = 0.05,
    seal_path: str | Path | None = None,
    timeout_s: float = 180.0,
    seed: str = "seamforge-wrap-ccx-v1",
) -> dict[str, Any]:
    """Run and ASME V&V 10 qualify any external CalculiX/Abaqus `.inp` deck."""
    t0 = time.perf_counter()
    try:
        resolved_ccx = discover_ccx_binary(str(ccx_bin) if ccx_bin else None)
    except FileNotFoundError as exc:
        payload = {
            "schema": "seamforge.wrap_ccx.v1",
            "passed": False,
            "exit_code": 1,
            "qualified": False,
            "evidence_tier": "D",
            "qualification_status": "TIER_D_NO_SOLVER_BINARY",
            "ccx_binary": None,
            "ccx_version": None,
            "mesh_tol": float(mesh_tol),
            "mesh_convergence_error": None,
            "quarantine_reasons": [str(exc)],
            "coarse": None,
            "fine": None,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }
        receipt_info = _seal_report(
            payload,
            seal_path,
            artifact_type="seamforge_wrap_ccx",
            key_id="seamforge-wrap-ccx",
            seed=seed,
        )
        if receipt_info:
            payload["receipt"] = receipt_info
        return payload

    ccx_version = _detect_ccx_version(resolved_ccx)
    coarse_run = _run_single_ccx_deck(Path(deck_path), resolved_ccx, timeout_s=timeout_s)

    fine_run: dict[str, Any] | None = None
    mesh_err: float | None = None
    metric_errors: dict[str, float] = {}
    mesh_refinement_verified = False
    quarantine_reasons: list[str] = []

    if not coarse_run["healthy"]:
        quarantine_reasons.extend(f"coarse:{r}" for r in coarse_run["failure_reasons"])

    if fine_deck_path is not None:
        fine_run = _run_single_ccx_deck(Path(fine_deck_path), resolved_ccx, timeout_s=timeout_s)
        if not fine_run["healthy"]:
            quarantine_reasons.extend(f"fine:{r}" for r in fine_run["failure_reasons"])

        mesh_err, metric_errors = _compute_mesh_refinement_errors(
            coarse_run["observables"], fine_run["observables"]
        )
        if mesh_err is None:
            quarantine_reasons.append("no_shared_observables_for_mesh_convergence")
        elif mesh_err >= float(mesh_tol):
            quarantine_reasons.append(
                f"mesh_convergence_exceeds_tol({mesh_err:.6f} >= {float(mesh_tol):.6f})"
            )
        else:
            mesh_refinement_verified = True

        qualified = len(quarantine_reasons) == 0
        evidence_tier = "C" if qualified else "D"
        passed = qualified
        qual_status = "TIER_C_QUALIFIED" if qualified else "TIER_D_QUARANTINED"
    else:
        if coarse_run["healthy"]:
            # Clean single-mesh run: exits 0, but strictly requires --fine-deck for Tier-C h->h/2 qualification.
            qualified = False
            evidence_tier = "D"
            passed = True
            qual_status = "CONVERGED_UNREFINED_SINGLE_MESH"
            quarantine_reasons.append(
                "single_mesh_only_no_fine_deck_h_refinement"
            )
        else:
            qualified = False
            evidence_tier = "D"
            passed = False
            qual_status = "TIER_D_SOLVER_FAILURE"

    payload = {
        "schema": "seamforge.wrap_ccx.v1",
        "standard": "ASME V&V 10",
        "passed": passed,
        "exit_code": 0 if passed else 1,
        "qualified": qualified,
        "evidence_tier": evidence_tier,
        "qualification_status": qual_status,
        "ccx_binary": resolved_ccx,
        "ccx_version": ccx_version,
        "mesh_tol": float(mesh_tol),
        "mesh_refinement_verified": mesh_refinement_verified,
        "mesh_convergence_error": mesh_err,
        "metric_refinement_errors": metric_errors,
        "quarantine_reasons": quarantine_reasons,
        "coarse": coarse_run,
        "fine": fine_run,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    receipt_info = _seal_report(
        payload,
        seal_path,
        artifact_type="seamforge_wrap_ccx",
        key_id="seamforge-wrap-ccx",
        seed=seed,
    )
    if receipt_info:
        payload["receipt"] = receipt_info
    return payload


def format_wrap_ccx_report(report: dict[str, Any]) -> str:
    status = "PASS" if report["passed"] else "FAIL"
    coarse = report.get("coarse") or {}
    c_obs = coarse.get("observables") or {}
    lines = [
        f"[wrap-ccx: {status}] Tier {report['evidence_tier']} "
        f"(qualified={report['qualified']}, status={report['qualification_status']})",
        f"  Solver     : CalculiX ccx {report.get('ccx_version')} ({report.get('ccx_binary')})",
        f"  Coarse Deck: {coarse.get('path')} (rc={coarse.get('returncode')}, "
        f"errors={len(coarse.get('errors', []))}, "
        f"neg_eig={coarse.get('negative_eigenvalue_count', 0)}, "
        f"cutbacks={coarse.get('unconverged_cutbacks', 0)})",
        f"  Observables: max|u|={c_obs.get('max_displacement_mag')}, "
        f"max_vm_stress={c_obs.get('max_von_mises_stress')}",
    ]
    if report.get("fine") is not None:
        fine = report["fine"]
        f_obs = fine.get("observables") or {}
        lines.append(
            f"  Fine Deck  : {fine.get('path')} (rc={fine.get('returncode')}, "
            f"max|u|={f_obs.get('max_displacement_mag')}, "
            f"max_vm_stress={f_obs.get('max_von_mises_stress')})"
        )
        lines.append(
            f"  Mesh Gate  : h->h/2 rel_err={report['mesh_convergence_error']} "
            f"(tol={report['mesh_tol']}, verified={report['mesh_refinement_verified']})"
        )
    for reason in report.get("quarantine_reasons", []):
        lines.append(f"  NOTE/GATE  : {reason}")
    if "receipt" in report:
        rcpt = report["receipt"]
        lines.append(
            f"  Sealed     : {rcpt['seal_path']} "
            f"(merkle={rcpt['merkle_root_hex'][:16]}..., pubkey={rcpt['public_key_hex'][:16]}...)"
        )
    return "\n".join(lines)


# ===========================================================================
# Tool 4: seamforge wrap-openfoam <case_dir> [--fine-case <dir>]
# ===========================================================================


_FOAM_BLOCK_COMMENT_RE = re.compile(r"/\*.*?\*/", re.DOTALL)
_FOAM_LINE_COMMENT_RE = re.compile(r"//[^\n]*")
_FOAM_DIM_ENTRY_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_.-]*)\s+(?:[A-Za-z_][A-Za-z0-9_.-]*\s+)?"
    r"\[([^\]]+)\]\s+([+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][+-]?\d+)?)\s*;",
    re.MULTILINE,
)
_FOAM_SCALAR_ENTRY_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_.-]*)\s+([^\s;{}]+)\s*;",
    re.MULTILINE,
)
_FOAM_HEX_CELLS_RE = re.compile(
    r"\bhex\s*\([^)]+\)\s*\(\s*(\d+)\s+(\d+)\s+(\d+)\s*\)",
    re.IGNORECASE,
)
_FOAM_TIME_RE = re.compile(r"^\s*Time\s*=\s*([^\s]+)")
_FOAM_COURANT_RE = re.compile(
    r"(?:Interface\s+)?Courant\s+Number\s+mean:\s*([^\s]+)\s+max:\s*([^\s]+)",
    re.IGNORECASE,
)
_FOAM_CONTINUITY_RE = re.compile(
    r"time\s+step\s+continuity\s+errors\s*:\s*sum\s+local\s*=\s*([^,\s]+)\s*,\s*"
    r"global\s*=\s*([^,\s]+)\s*,\s*cumulative\s*=\s*([^\s,]+)",
    re.IGNORECASE,
)
_FOAM_RESIDUAL_RE = re.compile(
    r"Solving\s+for\s+([A-Za-z0-9_.-]+)\s*,\s*Initial\s+residual\s*=\s*([^,\s]+)\s*,\s*"
    r"Final\s+residual\s*=\s*([^,\s]+)\s*,\s*No\s+Iterations\s+(\d+)",
    re.IGNORECASE,
)
_FOAM_FUNC_SCALAR_RE = re.compile(
    r"^\s*(?:(Cd|Cl|Cm|CmPitch|Cs|pressureDrop|deltaP|p_drop|Nusselt|Nu_avg|heatFlux)\s*[:=]\s*([^\s,;]+)"
    r"|(areaAverage|volAverage|sum|min|max)\s*\(\s*([A-Za-z0-9_.-]+)\s*\)\s*=\s*([^\s,;]+))",
    re.IGNORECASE,
)
_FOAM_UTILITY_LOGS = frozenset(
    {
        "log.blockmesh",
        "log.snappyhexmesh",
        "log.checkmesh",
        "log.decomposepar",
        "log.reconstructpar",
        "log.setfields",
        "log.toposet",
        "log.renumbermesh",
        "log.potentialfoam",
        "log.surfacefeatureextract",
        "log.extrudemesh",
        "log.patchsummary",
    }
)


def _safe_parse_float(token: str) -> float:
    cleaned = token.strip().rstrip(",;)")
    try:
        return float(cleaned)
    except ValueError:
        low = cleaned.lower()
        if "nan" in low:
            return float("nan")
        if "inf" in low:
            return float("-inf") if low.startswith("-") else float("inf")
        raise


def _strip_foam_comments(text: str) -> str:
    no_block = _FOAM_BLOCK_COMMENT_RE.sub("", text)
    return _FOAM_LINE_COMMENT_RE.sub("", no_block)


def _parse_foam_dict(path: Path) -> dict[str, Any]:
    """Parse OpenFOAM dictionary key/value and dimensioned scalar entries."""
    if not path.exists():
        return {"exists": False, "path": str(path), "entries": {}, "dimensioned": {}}
    raw = path.read_text(encoding="utf-8", errors="replace")
    clean = _strip_foam_comments(raw)
    has_foamfile = "FoamFile" in clean

    dimensioned: dict[str, dict[str, Any]] = {}
    entries: dict[str, Any] = {}

    for m in _FOAM_DIM_ENTRY_RE.finditer(clean):
        key = m.group(1)
        dims = m.group(2).strip()
        val_str = m.group(3)
        try:
            val_f = float(val_str)
        except ValueError:
            val_f = float("nan")
        dimensioned[key] = {"dimensions": dims, "value": _finite_or_none(val_f)}
        entries[key] = _finite_or_none(val_f)

    for m in _FOAM_SCALAR_ENTRY_RE.finditer(clean):
        key = m.group(1)
        if key in dimensioned:
            continue
        raw_val = m.group(2).strip().strip('"').strip("'")
        try:
            fval = float(raw_val)
            entries[key] = _finite_or_none(fval)
        except ValueError:
            entries[key] = raw_val

    return {
        "exists": True,
        "path": str(path),
        "sha256": _file_sha256(path),
        "has_foamfile_header": has_foamfile,
        "entries": entries,
        "dimensioned": dimensioned,
    }


def _extract_openfoam_mesh_info(case_dir: Path) -> dict[str, Any]:
    """Extract cell count, spatial dimension, and checkMesh quality diagnostics."""
    n_cells: int | None = None
    source: str | None = None
    spatial_dim = 3
    checkmesh_failed_checks = 0
    checkmesh_ok: bool | None = None

    cm_log = case_dir / "log.checkMesh"
    if cm_log.exists():
        txt = cm_log.read_text(encoding="utf-8", errors="replace")
        m_cells = re.search(r"\bcells:\s*(\d+)", txt, re.IGNORECASE)
        if m_cells:
            n_cells = int(m_cells.group(1))
            source = "log.checkMesh"
        if re.search(r"Number of geometric \(non-empty/wedge\) directions\s*\(1 1 0\)|2-D", txt, re.IGNORECASE):
            spatial_dim = 2
        m_fail = re.search(r"Failed\s+(\d+)\s+mesh\s+checks", txt, re.IGNORECASE)
        if m_fail:
            checkmesh_failed_checks = int(m_fail.group(1))
            checkmesh_ok = False
        elif re.search(r"Mesh\s+OK\.", txt, re.IGNORECASE):
            checkmesh_ok = True

    if n_cells is None:
        bm_log = case_dir / "log.blockMesh"
        if bm_log.exists():
            txt = bm_log.read_text(encoding="utf-8", errors="replace")
            m_cells = re.search(r"\bnCells:\s*(\d+)", txt, re.IGNORECASE)
            if m_cells:
                n_cells = int(m_cells.group(1))
                source = "log.blockMesh"

    if n_cells is None:
        owner = case_dir / "constant" / "polyMesh" / "owner"
        if owner.exists():
            head = owner.read_text(encoding="utf-8", errors="replace")[:4096]
            m_cells = re.search(r"nCells\s*:\s*(\d+)", head)
            if m_cells:
                n_cells = int(m_cells.group(1))
                source = "constant/polyMesh/owner"

    bm_dict = case_dir / "system" / "blockMeshDict"
    if bm_dict.exists():
        clean_bm = _strip_foam_comments(bm_dict.read_text(encoding="utf-8", errors="replace"))
        if re.search(r"\btype\s+empty\s*;", clean_bm):
            spatial_dim = 2
        if n_cells is None:
            hex_matches = _FOAM_HEX_CELLS_RE.findall(clean_bm)
            if hex_matches:
                total = 0
                all_z_one = True
                for nx_s, ny_s, nz_s in hex_matches:
                    nx, ny, nz = int(nx_s), int(ny_s), int(nz_s)
                    total += nx * ny * nz
                    if nz != 1:
                        all_z_one = False
                n_cells = total
                source = "system/blockMeshDict"
                if all_z_one:
                    spatial_dim = 2

    return {
        "n_cells": n_cells,
        "cell_count_source": source,
        "spatial_dim": spatial_dim,
        "checkmesh_ok": checkmesh_ok,
        "checkmesh_failed_checks": checkmesh_failed_checks,
    }


def _parse_openfoam_postprocessing(case_dir: Path) -> dict[str, float]:
    """Extract final-time scalar observables from OpenFOAM postProcessing/*.dat tables."""
    pp_dir = case_dir / "postProcessing"
    if not pp_dir.is_dir():
        return {}
    observables: dict[str, float] = {}
    for dat in sorted(pp_dir.rglob("*.dat")):
        lines = dat.read_text(encoding="utf-8", errors="replace").splitlines()
        headers: list[str] = []
        last_vals: list[str] = []
        for raw in lines:
            s = raw.strip()
            if not s:
                continue
            if s.startswith("#"):
                hdr_tokens = s.lstrip("#").strip().split()
                if hdr_tokens and hdr_tokens[0].lower() == "time" and len(hdr_tokens) >= 2:
                    headers = hdr_tokens
                continue
            parts = s.replace("(", " ").replace(")", " ").split()
            if len(parts) >= 2:
                last_vals = parts
        if headers and last_vals:
            prefix = dat.parent.parent.name if dat.parent.parent != pp_dir else dat.stem
            for col_name, val_s in zip(headers[1:], last_vals[1:]):
                try:
                    val_f = float(val_s)
                except ValueError:
                    continue
                if math.isfinite(val_f):
                    key = col_name if col_name in {"Cd", "Cl", "Cm", "Cs"} else f"{prefix}.{col_name}"
                    observables[key] = val_f
    return observables


def _discover_openfoam_solver_logs(
    case_dir: Path,
    application: str | None,
    explicit_log: str | Path | None = None,
) -> list[Path]:
    if explicit_log is not None:
        p = Path(explicit_log)
        return [p] if p.exists() else []
    candidates = sorted(case_dir.glob("log.*"))
    solver_logs = [
        p for p in candidates
        if p.is_file() and p.name.lower() not in _FOAM_UTILITY_LOGS
    ]
    if application:
        preferred = case_dir / f"log.{application}"
        if preferred in solver_logs:
            solver_logs.remove(preferred)
            solver_logs.insert(0, preferred)
    if not solver_logs:
        solver_logs = [p for p in sorted(case_dir.glob("*.log")) if p.is_file()]
    return solver_logs


def _analyze_openfoam_case(
    case_dir: Path,
    *,
    explicit_log: str | Path | None = None,
    max_courant: float = 1.0,
    max_continuity: float = 1e-3,
    residual_tol: float = 1e-4,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if not case_dir.is_dir():
        return {
            "case_dir": str(case_dir),
            "exists": False,
            "healthy": False,
            "failure_reasons": [f"case_dir_not_found({case_dir})"],
            "observables": {},
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    control_dict = _parse_foam_dict(case_dir / "system" / "controlDict")
    transport_dict = _parse_foam_dict(case_dir / "constant" / "transportProperties")
    physical_dict = _parse_foam_dict(case_dir / "constant" / "physicalProperties")
    mesh_info = _extract_openfoam_mesh_info(case_dir)

    cd_entries = control_dict["entries"]
    application = str(cd_entries["application"]) if "application" in cd_entries else None
    delta_t = cd_entries.get("deltaT")
    end_time = cd_entries.get("endTime")
    dict_max_co = cd_entries.get("maxCo")

    effective_max_co = float(max_courant)
    if isinstance(dict_max_co, (int, float)) and math.isfinite(dict_max_co) and dict_max_co > 0.0:
        effective_max_co = min(effective_max_co, float(dict_max_co))

    prop_entries: dict[str, Any] = {}
    if transport_dict["exists"]:
        prop_entries.update(transport_dict["entries"])
    if physical_dict["exists"]:
        prop_entries.update(physical_dict["entries"])

    failure_reasons: list[str] = []
    if not control_dict["exists"]:
        failure_reasons.append("missing_system_controlDict")
    elif not application:
        failure_reasons.append("missing_controlDict_application")
    if isinstance(delta_t, (int, float)) and delta_t <= 0.0:
        failure_reasons.append(f"nonpositive_deltaT({delta_t})")
    if not transport_dict["exists"] and not physical_dict["exists"]:
        failure_reasons.append("missing_transport_or_physical_properties")
    elif not prop_entries:
        failure_reasons.append("empty_transport_or_physical_properties")
    for phys_key in ("nu", "rho", "mu"):
        pval = prop_entries.get(phys_key)
        if isinstance(pval, (int, float)) and pval <= 0.0:
            failure_reasons.append(f"nonpositive_{phys_key}({pval})")
    if mesh_info["checkmesh_failed_checks"] > 0:
        failure_reasons.append(
            f"checkMesh_failed_checks(count={mesh_info['checkmesh_failed_checks']})"
        )

    solver_logs = _discover_openfoam_solver_logs(case_dir, application, explicit_log=explicit_log)
    if not solver_logs:
        failure_reasons.append("missing_openfoam_solver_log")
        return {
            "case_dir": str(case_dir),
            "exists": True,
            "healthy": False,
            "application": application,
            "control_dict": control_dict,
            "transport_properties": transport_dict,
            "physical_properties": physical_dict,
            "mesh": mesh_info,
            "solver_log": None,
            "observables": _parse_openfoam_postprocessing(case_dir),
            "failure_reasons": failure_reasons,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    log_path = solver_logs[0]
    log_sha = _file_sha256(log_path)
    lines = log_path.read_text(encoding="utf-8", errors="replace").splitlines()

    time_steps: list[float] = []
    completed = False
    simple_converged = False
    fatal_errors: list[str] = []
    co_means: list[float] = []
    co_maxes: list[float] = []
    co_exceedances = 0
    cont_local: list[float] = []
    cont_global: list[float] = []
    cont_cum: list[float] = []
    non_finite_hits = 0
    field_hist: dict[str, list[tuple[float, float, int]]] = {}
    log_observables: dict[str, float] = {}

    for raw_line in lines:
        s = raw_line.strip()
        if not s:
            continue
        low = s.lower()

        if (
            "foam fatal error" in low
            or "foam fatal io error" in low
            or "sigfpe" in low
            or "floating point exception" in low
            or "maximum number of iterations exceeded" in low
        ):
            if s not in fatal_errors:
                fatal_errors.append(s)

        if s == "End" or "finalising parallel run" in low:
            completed = True
        if "simple solution converged" in low or "pimple: converged" in low:
            simple_converged = True

        m_t = _FOAM_TIME_RE.match(raw_line)
        if m_t:
            try:
                tv = _safe_parse_float(m_t.group(1))
                if math.isfinite(tv):
                    time_steps.append(tv)
                else:
                    non_finite_hits += 1
            except ValueError:
                pass
            continue

        m_co = _FOAM_COURANT_RE.search(raw_line)
        if m_co:
            try:
                c_mean = _safe_parse_float(m_co.group(1))
                c_max = _safe_parse_float(m_co.group(2))
                if not (math.isfinite(c_mean) and math.isfinite(c_max)):
                    non_finite_hits += 1
                    co_exceedances += 1
                else:
                    co_means.append(c_mean)
                    co_maxes.append(c_max)
                    if c_max > effective_max_co:
                        co_exceedances += 1
            except ValueError:
                pass
            continue

        m_cont = _FOAM_CONTINUITY_RE.search(raw_line)
        if m_cont:
            try:
                cl = _safe_parse_float(m_cont.group(1))
                cg = _safe_parse_float(m_cont.group(2))
                cc = _safe_parse_float(m_cont.group(3))
                if not (math.isfinite(cl) and math.isfinite(cg) and math.isfinite(cc)):
                    non_finite_hits += 1
                else:
                    cont_local.append(cl)
                    cont_global.append(cg)
                    cont_cum.append(cc)
            except ValueError:
                pass
            continue

        m_res = _FOAM_RESIDUAL_RE.search(raw_line)
        if m_res:
            fld = m_res.group(1)
            try:
                r_init = _safe_parse_float(m_res.group(2))
                r_fin = _safe_parse_float(m_res.group(3))
                n_it = int(m_res.group(4))
                if not (math.isfinite(r_init) and math.isfinite(r_fin)):
                    non_finite_hits += 1
                field_hist.setdefault(fld, []).append((r_init, r_fin, n_it))
            except ValueError:
                pass
            continue

        m_obs = _FOAM_FUNC_SCALAR_RE.match(raw_line)
        if m_obs:
            if m_obs.group(1):
                okey = m_obs.group(1)
                oval_s = m_obs.group(2)
            else:
                okey = f"{m_obs.group(3)}({m_obs.group(4)})"
                oval_s = m_obs.group(5)
            try:
                oval = _safe_parse_float(oval_s)
                if math.isfinite(oval):
                    log_observables[okey] = oval
                else:
                    non_finite_hits += 1
            except ValueError:
                pass

    observables = _parse_openfoam_postprocessing(case_dir)
    observables.update(log_observables)

    field_summaries: dict[str, dict[str, Any]] = {}
    stalled_fields: list[str] = []
    diverged_fields: list[str] = []
    unconverged_fields: list[str] = []

    for fld, hist in sorted(field_hist.items()):
        inits = [h[0] for h in hist]
        fins = [h[1] for h in hist]
        iters = [h[2] for h in hist]
        has_nonfinite = any(not (math.isfinite(a) and math.isfinite(b)) for a, b in zip(inits, fins))
        fin_last = fins[-1]
        init_first = inits[0]
        init_last = inits[-1]

        diverged = bool(
            has_nonfinite
            or (math.isfinite(fin_last) and fin_last > 1.0)
            or (
                len(hist) >= 4
                and math.isfinite(init_first)
                and math.isfinite(init_last)
                and init_first > 0.0
                and init_last > 10.0 * init_first
                and init_last > residual_tol
            )
        )
        stalled = False
        if not diverged and not simple_converged and len(hist) >= 6:
            tail_inits = inits[-5:]
            tail_fins = fins[-5:]
            if (
                all(math.isfinite(x) for x in tail_inits + tail_fins)
                and min(tail_inits) > residual_tol
                and tail_inits[-1] >= 0.98 * tail_inits[0]
                and fin_last > residual_tol
            ):
                stalled = True

        exceeds_tol = bool(
            not has_nonfinite and math.isfinite(fin_last) and fin_last > residual_tol
        )
        if diverged:
            diverged_fields.append(fld)
        elif stalled:
            stalled_fields.append(fld)
        elif exceeds_tol and not simple_converged:
            unconverged_fields.append(fld)

        finite_fins = [x for x in fins if math.isfinite(x)]
        field_summaries[fld] = {
            "steps_recorded": len(hist),
            "initial_first": _finite_or_none(init_first),
            "initial_last": _finite_or_none(init_last),
            "final_last": _finite_or_none(fin_last),
            "final_max": _finite_or_none(max(finite_fins)) if finite_fins else None,
            "total_iterations": int(sum(iters)),
            "stalled": stalled,
            "diverged": diverged,
            "exceeds_residual_tol": exceeds_tol,
        }

    co_max_peak = max(co_maxes) if co_maxes else None
    co_mean_peak = max(co_means) if co_means else None
    co_max_final = co_maxes[-1] if co_maxes else None

    max_local_cont = max((abs(x) for x in cont_local), default=None)
    max_global_cont = max((abs(x) for x in cont_global), default=None)
    max_cum_cont = max((abs(x) for x in cont_cum), default=None)
    final_cum_cont = cont_cum[-1] if cont_cum else None

    if fatal_errors:
        failure_reasons.append(f"openfoam_fatal_errors(count={len(fatal_errors)})")
    if non_finite_hits > 0:
        failure_reasons.append(f"non_finite_solver_values(count={non_finite_hits})")
    if not completed:
        failure_reasons.append("openfoam_log_missing_End_completion")
    if len(field_hist) == 0:
        failure_reasons.append("openfoam_log_missing_solver_residuals")
    if len(time_steps) == 0 and not simple_converged:
        failure_reasons.append("openfoam_log_missing_time_steps")
    if co_exceedances > 0:
        failure_reasons.append(
            f"courant_exceeds_limit(co_max_peak={co_max_peak}, limit={effective_max_co}, steps={co_exceedances})"
        )
    if max_global_cont is not None and max_global_cont > max_continuity:
        failure_reasons.append(
            f"global_continuity_exceeds_limit({max_global_cont:.3e} > {max_continuity:.3e})"
        )
    if max_cum_cont is not None and max_cum_cont > max_continuity:
        failure_reasons.append(
            f"cumulative_continuity_exceeds_limit({max_cum_cont:.3e} > {max_continuity:.3e})"
        )
    if diverged_fields:
        failure_reasons.append(f"residual_divergence(fields={','.join(diverged_fields)})")
    if stalled_fields:
        failure_reasons.append(f"residual_convergence_stall(fields={','.join(stalled_fields)})")
    if unconverged_fields:
        failure_reasons.append(
            f"final_residual_exceeds_tol(fields={','.join(unconverged_fields)}, tol={residual_tol:.1e})"
        )

    healthy = len(failure_reasons) == 0

    return {
        "case_dir": str(case_dir),
        "exists": True,
        "healthy": healthy,
        "application": application,
        "control_dict": {
            "exists": control_dict["exists"],
            "application": application,
            "deltaT": delta_t,
            "endTime": end_time,
            "maxCo": dict_max_co,
            "sha256": control_dict.get("sha256"),
        },
        "properties": {
            "transport_exists": transport_dict["exists"],
            "physical_exists": physical_dict["exists"],
            "transportModel": prop_entries.get("transportModel"),
            "nu": prop_entries.get("nu"),
            "rho": prop_entries.get("rho"),
            "mu": prop_entries.get("mu"),
        },
        "mesh": mesh_info,
        "solver_log": {
            "path": str(log_path),
            "filename": log_path.name,
            "sha256": log_sha,
            "time_step_count": len(time_steps),
            "final_time": _finite_or_none(time_steps[-1]) if time_steps else None,
            "completed": completed,
            "simple_converged": simple_converged,
            "fatal_errors": fatal_errors,
            "non_finite_hits": non_finite_hits,
        },
        "courant": {
            "limit": effective_max_co,
            "samples": len(co_maxes),
            "co_mean_peak": _finite_or_none(co_mean_peak),
            "co_max_peak": _finite_or_none(co_max_peak),
            "co_max_final": _finite_or_none(co_max_final),
            "exceedances": co_exceedances,
        },
        "continuity": {
            "limit": float(max_continuity),
            "samples": len(cont_cum),
            "max_local": _finite_or_none(max_local_cont),
            "max_abs_global": _finite_or_none(max_global_cont),
            "max_abs_cumulative": _finite_or_none(max_cum_cont),
            "final_cumulative": _finite_or_none(final_cum_cont),
        },
        "residuals": {
            "tol": float(residual_tol),
            "fields": field_summaries,
            "stalled_fields": stalled_fields,
            "diverged_fields": diverged_fields,
            "unconverged_fields": unconverged_fields,
        },
        "observables": observables,
        "failure_reasons": failure_reasons,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _compute_asme_vv20_roache_gci(
    coarse_obs: dict[str, float],
    fine_obs: dict[str, float],
    *,
    medium_obs: dict[str, float] | None = None,
    refinement_ratio: float = 2.0,
    order_p: float = 2.0,
    gci_tol: float = 0.05,
) -> dict[str, Any]:
    """Compute ASME V&V 20 Roache Grid Convergence Index (GCI_fine) for 2-grid or 3-grid studies."""
    r = float(refinement_ratio)
    p_formal = float(order_p)
    if r <= 1.0:
        return {
            "valid": False,
            "gci_fine": None,
            "gci_per_metric": {},
            "richardson_extrapolated": {},
            "relative_error_21": {},
            "monotonic_convergence": False,
            "convergence_regime": "invalid_refinement_ratio",
            "safety_factor_Fs": 3.0 if medium_obs is None else 1.25,
            "refinement_ratio_r": r,
            "order_p": p_formal,
            "reason": f"refinement_ratio_must_exceed_1(r={r})",
        }

    shared_keys = sorted(set(coarse_obs.keys()) & set(fine_obs.keys()))
    if medium_obs is not None:
        shared_keys = sorted(set(shared_keys) & set(medium_obs.keys()))

    if not shared_keys:
        return {
            "valid": False,
            "gci_fine": None,
            "gci_per_metric": {},
            "richardson_extrapolated": {},
            "relative_error_21": {},
            "monotonic_convergence": False,
            "convergence_regime": "no_shared_observables",
            "safety_factor_Fs": 3.0 if medium_obs is None else 1.25,
            "refinement_ratio_r": round(r, 6),
            "order_p": p_formal,
            "reason": "no_shared_observables_for_gci",
        }

    gci_per_metric: dict[str, float] = {}
    ext_per_metric: dict[str, float] = {}
    rel_err_21: dict[str, float] = {}
    obs_orders: dict[str, float] = {}
    mono_ratios: dict[str, float] = {}
    asymp_ratios: dict[str, float] = {}
    any_divergent = False
    any_oscillatory = False

    if medium_obs is None:
        fs = 3.0
        denom_rp = (r ** p_formal) - 1.0
        for k in shared_keys:
            f2 = float(coarse_obs[k])
            f1 = float(fine_obs[k])
            eps21 = abs(f1 - f2) / max(abs(f1), 1e-12)
            gci = fs * eps21 / denom_rp
            f_ext = ((r ** p_formal) * f1 - f2) / denom_rp
            rel_err_21[k] = round(eps21, 8)
            gci_per_metric[k] = round(gci, 8)
            ext_per_metric[k] = round(f_ext, 8)
        gci_max = max(gci_per_metric.values())
        within_tol = gci_max < float(gci_tol)
        return {
            "valid": within_tol,
            "grid_count": 2,
            "safety_factor_Fs": fs,
            "refinement_ratio_r": round(r, 6),
            "order_p": p_formal,
            "gci_fine": round(gci_max, 8),
            "gci_per_metric": gci_per_metric,
            "relative_error_21": rel_err_21,
            "richardson_extrapolated": ext_per_metric,
            "observed_orders": {},
            "monotonicity_ratios": {},
            "asymptotic_range_ratios": {},
            "monotonic_convergence": within_tol,
            "convergence_regime": "monotonic_2grid_verified" if within_tol else "gci_exceeds_tolerance",
        }

    fs = 1.25
    for k in shared_keys:
        f3 = float(coarse_obs[k])
        f2 = float(medium_obs[k])
        f1 = float(fine_obs[k])
        e32 = f3 - f2
        e21 = f2 - f1
        eps21 = abs(e21) / max(abs(f1), 1e-12)
        eps32 = abs(e32) / max(abs(f2), 1e-12)
        rel_err_21[k] = round(eps21, 8)

        if abs(e32) < 1e-15 and abs(e21) < 1e-15:
            mono_ratios[k] = 0.0
            obs_orders[k] = p_formal
            gci_per_metric[k] = 0.0
            ext_per_metric[k] = round(f1, 8)
            asymp_ratios[k] = 1.0
            continue

        if abs(e32) < 1e-15:
            any_divergent = True
            mono_ratios[k] = 1e6
            obs_orders[k] = 0.0
            gci_per_metric[k] = 1e6
            ext_per_metric[k] = round(f1, 8)
            continue

        ratio_R = e21 / e32
        mono_ratios[k] = round(ratio_R, 6)
        if abs(ratio_R) >= 1.0:
            any_divergent = True
            p_eff = p_formal
        elif ratio_R < 0.0:
            any_oscillatory = True
            p_eff = min(max(math.log(abs(e32 / max(abs(e21), 1e-15))) / math.log(r), 0.5), 4.0)
        else:
            p_eff = min(max(math.log(abs(e32 / max(abs(e21), 1e-15))) / math.log(r), 0.5), 4.0)

        obs_orders[k] = round(p_eff, 6)
        denom_rp = (r ** p_eff) - 1.0
        gci12 = fs * eps21 / denom_rp
        gci23 = fs * eps32 / denom_rp
        f_ext = ((r ** p_eff) * f1 - f2) / denom_rp
        gci_per_metric[k] = round(gci12, 8)
        ext_per_metric[k] = round(f_ext, 8)
        if gci12 > 1e-15:
            asymp_ratios[k] = round(gci23 / ((r ** p_eff) * gci12), 6)

    gci_max = max(gci_per_metric.values())
    if any_divergent:
        regime = "divergent_3grid"
        mono_ok = False
    elif any_oscillatory:
        regime = "oscillatory_3grid"
        mono_ok = False
    else:
        regime = "monotonic_3grid"
        mono_ok = True

    within_tol = (not any_divergent) and (gci_max < float(gci_tol))
    return {
        "valid": within_tol,
        "grid_count": 3,
        "safety_factor_Fs": fs,
        "refinement_ratio_r": round(r, 6),
        "order_p": round(min(obs_orders.values()), 6) if obs_orders else p_formal,
        "gci_fine": round(gci_max, 8),
        "gci_per_metric": gci_per_metric,
        "relative_error_21": rel_err_21,
        "richardson_extrapolated": ext_per_metric,
        "observed_orders": obs_orders,
        "monotonicity_ratios": mono_ratios,
        "asymptotic_range_ratios": asymp_ratios,
        "monotonic_convergence": mono_ok,
        "convergence_regime": regime,
    }


def wrap_openfoam(
    case_dir: str | Path,
    *,
    fine_case_dir: str | Path | None = None,
    medium_case_dir: str | Path | None = None,
    log_file: str | Path | None = None,
    refinement_ratio: float | None = None,
    order_p: float = 2.0,
    gci_tol: float = 0.05,
    max_courant: float = 1.0,
    max_continuity: float = 1e-3,
    residual_tol: float = 1e-4,
    seal_path: str | Path | None = None,
    seed: str = "seamforge-wrap-openfoam-v1",
) -> dict[str, Any]:
    """Audit and ASME V&V 20 qualify any external OpenFOAM case (with Roache GCI_fine)."""
    t0 = time.perf_counter()
    coarse_rep = _analyze_openfoam_case(
        Path(case_dir),
        explicit_log=log_file,
        max_courant=max_courant,
        max_continuity=max_continuity,
        residual_tol=residual_tol,
    )

    medium_rep: dict[str, Any] | None = None
    fine_rep: dict[str, Any] | None = None
    gci_rep: dict[str, Any] | None = None
    quarantine_reasons: list[str] = []

    if not coarse_rep["healthy"]:
        quarantine_reasons.extend(f"coarse:{r}" for r in coarse_rep["failure_reasons"])

    if medium_case_dir is not None:
        medium_rep = _analyze_openfoam_case(
            Path(medium_case_dir),
            max_courant=max_courant,
            max_continuity=max_continuity,
            residual_tol=residual_tol,
        )
        if not medium_rep["healthy"]:
            quarantine_reasons.extend(f"medium:{r}" for r in medium_rep["failure_reasons"])

    if fine_case_dir is not None:
        fine_rep = _analyze_openfoam_case(
            Path(fine_case_dir),
            max_courant=max_courant,
            max_continuity=max_continuity,
            residual_tol=residual_tol,
        )
        if not fine_rep["healthy"]:
            quarantine_reasons.extend(f"fine:{r}" for r in fine_rep["failure_reasons"])

        eff_r = float(refinement_ratio) if refinement_ratio is not None else 2.0
        if refinement_ratio is None:
            c_cells = (coarse_rep.get("mesh") or {}).get("n_cells")
            f_cells = (fine_rep.get("mesh") or {}).get("n_cells")
            dim = int((fine_rep.get("mesh") or {}).get("spatial_dim", 3))
            if medium_rep is not None:
                m_cells = (medium_rep.get("mesh") or {}).get("n_cells")
                if m_cells and f_cells and f_cells > m_cells:
                    eff_r = (float(f_cells) / float(m_cells)) ** (1.0 / max(dim, 1))
            elif c_cells and f_cells and f_cells > c_cells:
                eff_r = (float(f_cells) / float(c_cells)) ** (1.0 / max(dim, 1))

        gci_rep = _compute_asme_vv20_roache_gci(
            coarse_rep.get("observables") or {},
            fine_rep.get("observables") or {},
            medium_obs=(medium_rep.get("observables") if medium_rep is not None else None),
            refinement_ratio=eff_r,
            order_p=order_p,
            gci_tol=gci_tol,
        )
        if gci_rep["gci_fine"] is None:
            quarantine_reasons.append(gci_rep.get("reason", "gci_computation_unavailable"))
        elif gci_rep["convergence_regime"] == "divergent_3grid":
            quarantine_reasons.append("asme_vv20_grid_divergence(|R|>=1)")
        elif not gci_rep["valid"]:
            quarantine_reasons.append(
                f"gci_fine_exceeds_tol({gci_rep['gci_fine']:.6f} >= {float(gci_tol):.6f})"
            )

        qualified = len(quarantine_reasons) == 0
        evidence_tier = "C" if qualified else "D"
        passed = qualified
        qual_status = "TIER_C_ASME_VV20_QUALIFIED" if qualified else "TIER_D_QUARANTINED"
    else:
        if coarse_rep["healthy"]:
            qualified = False
            evidence_tier = "D"
            passed = True
            qual_status = "CONVERGED_UNREFINED_SINGLE_CASE"
            quarantine_reasons.append("single_mesh_only_no_fine_case_gci")
        else:
            qualified = False
            evidence_tier = "D"
            passed = False
            qual_status = "TIER_D_SOLVER_FAILURE"

    payload: dict[str, Any] = {
        "schema": "seamforge.wrap_openfoam.v1",
        "standard": "ASME V&V 20",
        "passed": passed,
        "exit_code": 0 if passed else 1,
        "qualified": qualified,
        "evidence_tier": evidence_tier,
        "qualification_status": qual_status,
        "gci_tol": float(gci_tol),
        "gci_fine": gci_rep["gci_fine"] if gci_rep else None,
        "monotonic_convergence": gci_rep["monotonic_convergence"] if gci_rep else None,
        "convergence_regime": gci_rep["convergence_regime"] if gci_rep else "single_case",
        "roache_gci": gci_rep,
        "quarantine_reasons": quarantine_reasons,
        "coarse": coarse_rep,
        "medium": medium_rep,
        "fine": fine_rep,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    receipt_info = _seal_report(
        payload,
        seal_path,
        artifact_type="seamforge_wrap_openfoam",
        key_id="seamforge-wrap-openfoam",
        seed=seed,
    )
    if receipt_info:
        payload["receipt"] = receipt_info
    return payload


def format_wrap_openfoam_report(report: dict[str, Any]) -> str:
    status = "PASS" if report["passed"] else "FAIL"
    coarse = report.get("coarse") or {}
    c_co = coarse.get("courant") or {}
    c_cont = coarse.get("continuity") or {}
    lines = [
        f"[wrap-openfoam: {status}] Tier {report['evidence_tier']} "
        f"(qualified={report['qualified']}, status={report['qualification_status']}, std={report['standard']})",
        f"  Coarse Case: {coarse.get('case_dir')} (app={coarse.get('application')}, "
        f"Co_max={c_co.get('co_max_peak')}, cont_cum={c_cont.get('final_cumulative')})",
        f"  Observables: {coarse.get('observables')}",
    ]
    if report.get("fine") is not None:
        fine = report["fine"]
        gci = report.get("roache_gci") or {}
        lines.append(
            f"  Fine Case  : {fine.get('case_dir')} (app={fine.get('application')}, "
            f"Co_max={(fine.get('courant') or {}).get('co_max_peak')})"
        )
        lines.append(
            f"  ASME VV20  : GCI_fine={report.get('gci_fine')} (tol={report.get('gci_tol')}, "
            f"r={gci.get('refinement_ratio_r')}, p={gci.get('order_p')}, "
            f"regime={report.get('convergence_regime')})"
        )
    for reason in report.get("quarantine_reasons", []):
        lines.append(f"  NOTE/GATE  : {reason}")
    if "receipt" in report:
        rcpt = report["receipt"]
        lines.append(
            f"  Sealed     : {rcpt['seal_path']} "
            f"(merkle={rcpt['merkle_root_hex'][:16]}..., pubkey={rcpt['public_key_hex'][:16]}...)"
        )
    return "\n".join(lines)


# ===========================================================================
# Tool 5: seamforge audit-abaqus <sta_or_dat_path> [--fine-path <path>]
# ===========================================================================


_ABQ_STA_ROW_RE = re.compile(
    r"^\s*(\d+)\s+(\d+)\s+(\d+)(U?)\s+(\d+)\s+(\d+)\s+(\d+)\s+"
    r"([+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][+-]?\d+)?)\s+"
    r"([+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][+-]?\d+)?)\s+"
    r"([+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][+-]?\d+)?)"
    r"(?:\s+([+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[Ee][+-]?\d+)?))?",
    re.IGNORECASE,
)
_ABQ_NEG_EIG_NUM_RE = re.compile(
    r"(?:system\s+matrix\s+has|there\s+are)\s+(\d+)\s+negative\s+eigenvalues?",
    re.IGNORECASE,
)


def _parse_abaqus_sta_file(sta_path: Path) -> dict[str, Any]:
    """Parse both Abaqus/Standard and CalculiX .sta status files."""
    if not sta_path.exists():
        return {
            "exists": False,
            "path": str(sta_path),
            "format": "none",
            "total_rows": 0,
            "converged_increments": 0,
            "unconverged_cutbacks": 0,
            "cutback_attempts": 0,
            "total_severe_discontinuity_iters": 0,
            "max_sdi_per_increment": 0,
            "total_equilibrium_iters": 0,
            "total_iterations": 0,
            "total_steps": 0,
            "final_total_time": None,
            "final_dof_monitor": None,
            "completed_successfully": None,
            "analysis_aborted": False,
        }

    text = sta_path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    low_full = text.lower()
    completed_ok: bool | None = None
    aborted = False
    if "the analysis has completed successfully" in low_full:
        completed_ok = True
    if "the analysis has not been completed" in low_full:
        completed_ok = False
        aborted = True

    abq_rows = 0
    ccx_rows = 0
    converged_incs = 0
    unconv_cutbacks = 0
    cutback_attempts = 0
    total_sdi = 0
    max_sdi = 0
    total_eq = 0
    total_it = 0
    steps: set[int] = set()
    final_tot_time: float | None = None
    final_dof_monitor: float | None = None

    for line in lines:
        m_abq = _ABQ_STA_ROW_RE.match(line)
        if m_abq:
            abq_rows += 1
            step = int(m_abq.group(1))
            att = int(m_abq.group(3))
            is_u = m_abq.group(4).upper() == "U"
            sdi = int(m_abq.group(5))
            eq_it = int(m_abq.group(6))
            tot_it = int(m_abq.group(7))
            tot_t = float(m_abq.group(8))
            dof_mon = float(m_abq.group(11)) if m_abq.group(11) is not None else None

            steps.add(step)
            total_sdi += sdi
            if sdi > max_sdi:
                max_sdi = sdi
            total_eq += eq_it
            total_it += tot_it
            if is_u:
                unconv_cutbacks += 1
                cutback_attempts += 1
            else:
                converged_incs += 1
                final_tot_time = tot_t
                if dof_mon is not None and math.isfinite(dof_mon):
                    final_dof_monitor = dof_mon
                if att > 1:
                    cutback_attempts += 1
            continue

        m_ccx = _STA_ROW_RE.match(line)
        if m_ccx:
            ccx_rows += 1
            step = int(m_ccx.group(1))
            att = int(m_ccx.group(3))
            is_u = m_ccx.group(4).upper() == "U"
            itrs = int(m_ccx.group(5))
            tot_t = float(m_ccx.group(6))
            steps.add(step)
            total_it += itrs
            total_eq += itrs
            if is_u:
                unconv_cutbacks += 1
                cutback_attempts += 1
            else:
                converged_incs += 1
                final_tot_time = tot_t
                if att > 1:
                    cutback_attempts += 1

    fmt = "abaqus" if abq_rows > 0 else ("calculix" if ccx_rows > 0 else "unknown")
    return {
        "exists": True,
        "path": str(sta_path),
        "sha256": _file_sha256(sta_path),
        "format": fmt,
        "total_rows": abq_rows + ccx_rows,
        "converged_increments": converged_incs,
        "unconverged_cutbacks": unconv_cutbacks,
        "cutback_attempts": cutback_attempts,
        "total_severe_discontinuity_iters": total_sdi,
        "max_sdi_per_increment": max_sdi,
        "total_equilibrium_iters": total_eq,
        "total_iterations": total_it,
        "total_steps": len(steps),
        "final_total_time": _finite_or_none(final_tot_time),
        "final_dof_monitor": _finite_or_none(final_dof_monitor),
        "completed_successfully": completed_ok,
        "analysis_aborted": aborted,
    }


def _scan_abaqus_diagnostics(text: str) -> dict[str, Any]:
    """Scan Abaqus/CalculiX .msg or .dat text for errors, eigenvalues, plasticity, and contact faults."""
    errors: list[str] = []
    warnings: list[str] = []
    neg_eig_count = 0
    singularity_count = 0
    sdi_lines = 0
    cutback_msgs = 0
    plasticity_faults = 0
    contact_faults = 0
    completed_ok: bool | None = None
    aborted = False
    has_solver_marker = False

    for raw in text.splitlines():
        s = raw.strip()
        if not s:
            continue
        low = s.lower()
        if re.search(
            r"\bstep\s+\d+\s+increment\s+\d+|\bequilibrium\s+iteration\s+\d+|"
            r"\bincrement\s+\d+\s+(?:starts|ends|attempt)|\bsummary\s+of\s+job\s+information",
            s,
            re.IGNORECASE,
        ):
            has_solver_marker = True
        if "***error" in low or low.startswith("*error"):
            if s not in errors:
                errors.append(s)
        elif "***warning" in low or low.startswith("*warning"):
            if s not in warnings:
                warnings.append(s)

        if "the analysis has completed successfully" in low:
            completed_ok = True
        if "the analysis has not been completed" in low:
            completed_ok = False
            aborted = True

        m_ne = _ABQ_NEG_EIG_NUM_RE.search(s)
        if m_ne:
            neg_eig_count += int(m_ne.group(1))
        elif re.search(
            r"negative\s+eigenvalue|matrix\s+is\s+not\s+positive\s+definite|nonpositive\s+jacobian",
            s,
            re.IGNORECASE,
        ):
            neg_eig_count += 1

        if re.search(r"numerical\s+singularity|zero\s+pivot", s, re.IGNORECASE):
            singularity_count += 1

        if re.search(r"severe\s+discontinuity\s+iteration\s+\d+", s, re.IGNORECASE):
            sdi_lines += 1

        if re.search(
            r"too\s+many\s+attempts\s+made\s+for\s+this\s+increment|"
            r"time\s+increment\s+required\s+is\s+less\s+than\s+the\s+minimum|"
            r"the\s+solution\s+appears\s+to\s+be\s+diverging|"
            r"increment\s+size\s+is\s+decreased|too\s+many\s+cutbacks",
            s,
            re.IGNORECASE,
        ):
            cutback_msgs += 1

        if re.search(
            r"strain\s+increment\s+has\s+exceeded\s+fifty\s+times|"
            r"will\s+not\s+attempt\s+the\s+plasticity\s+calculation|"
            r"plasticity[^\n]*did\s+not\s+converge|"
            r"excessive\s+distortion",
            s,
            re.IGNORECASE,
        ):
            plasticity_faults += 1

        if re.search(
            r"force\s+equilibrium\s+not\s+achieved|"
            r"contact[^\n]*not\s+converge|"
            r"severe\s+discontinuity[^\n]*not\s+achieved|"
            r"excessive\s+overclosure|contact\s+chattering",
            s,
            re.IGNORECASE,
        ):
            contact_faults += 1

    return {
        "errors": errors,
        "warnings": warnings[:25],
        "negative_eigenvalue_count": neg_eig_count,
        "numerical_singularity_count": singularity_count,
        "severe_discontinuity_lines": sdi_lines,
        "cutback_messages": cutback_msgs,
        "plasticity_nonconvergence_count": plasticity_faults,
        "contact_nonconvergence_count": contact_faults,
        "completed_successfully": completed_ok,
        "analysis_aborted": aborted,
        "has_solver_marker": has_solver_marker,
    }


def _parse_abaqus_dat_file(dat_path: Path) -> dict[str, Any]:
    """Parse Abaqus/Standard AND CalculiX .dat files for diagnostics and scalar observables."""
    if not dat_path.exists():
        return {"exists": False, "path": str(dat_path), "diagnostics": None, "observables": {}}

    text = dat_path.read_text(encoding="utf-8", errors="replace")
    diag = _scan_abaqus_diagnostics(text)
    ccx_obs = _parse_dat_file(dat_path)

    lines = text.splitlines()
    all_finite = bool(ccx_obs["all_finite"])
    max_disp_mag: float | None = ccx_obs["max_displacement_mag"]
    max_disp_comp: float | None = ccx_obs["max_displacement_component"]
    max_vm: float | None = ccx_obs["max_von_mises_stress"]
    max_s_comp: float | None = ccx_obs["max_stress_component"]
    max_peeq: float | None = None
    rf_mag: float | None = ccx_obs["reaction_force_mag"]

    active_cols: list[str] = []
    table_kind: str | None = None
    row_disp_mags: list[float] = []
    row_disp_comps: list[float] = []
    row_mises: list[float] = []
    row_peeq: list[float] = []
    row_rf_total: list[float] | None = None

    for raw in lines:
        s = raw.strip()
        if not s:
            continue
        up = s.upper()
        if "THE FOLLOWING TABLE IS PRINTED" in up:
            active_cols = []
            table_kind = None
            continue

        tokens = up.split()
        if ("NODE" in tokens or "ELEMENT" in tokens) and any(
            c in tokens for c in ("U1", "U2", "U3", "MISES", "S11", "PEEQ", "RF1", "RF2", "RF3")
        ):
            skip = {"NODE", "ELEMENT", "PT", "FOOT-", "NOTE", "FOOTNOTE"}
            active_cols = [t for t in tokens if t not in skip]
            if any(c in active_cols for c in ("U1", "U2", "U3")):
                table_kind = "disp"
            elif any(c in active_cols for c in ("MISES", "S11", "PEEQ")):
                table_kind = "stress"
            elif any(c in active_cols for c in ("RF1", "RF2", "RF3")):
                table_kind = "rf"
            continue

        if not active_cols or table_kind is None:
            continue

        if up.startswith("MAXIMUM") or up.startswith("MINIMUM") or up.startswith("TOTAL"):
            nums = _FLOAT_TOKEN_RE.findall(s)
            vals = []
            for n_s in nums:
                v = float(n_s.replace("D", "E").replace("d", "e"))
                if not math.isfinite(v):
                    all_finite = False
                else:
                    vals.append(v)
            if len(vals) >= len(active_cols):
                col_map = dict(zip(active_cols, vals[: len(active_cols)]))
                if table_kind == "disp" and (up.startswith("MAXIMUM") or up.startswith("MINIMUM")):
                    comps = [abs(col_map[c]) for c in ("U1", "U2", "U3") if c in col_map]
                    if comps:
                        row_disp_comps.append(max(comps))
                        if "MAGNITUDE" in col_map:
                            row_disp_mags.append(abs(col_map["MAGNITUDE"]))
                elif table_kind == "stress" and up.startswith("MAXIMUM"):
                    if "MISES" in col_map:
                        row_mises.append(abs(col_map["MISES"]))
                    if "PEEQ" in col_map:
                        row_peeq.append(abs(col_map["PEEQ"]))
                elif table_kind == "rf" and up.startswith("TOTAL"):
                    rf_vec = [col_map.get("RF1", 0.0), col_map.get("RF2", 0.0), col_map.get("RF3", 0.0)]
                    row_rf_total = rf_vec
            continue

        parts = s.split()
        if parts and parts[0].isdigit():
            lead = 2 if (table_kind == "stress" and len(parts) >= 2 and parts[1].isdigit()) else 1
            val_tokens = parts[lead:]
            if len(val_tokens) >= len(active_cols):
                try:
                    vals = [
                        float(tok.replace("D", "E").replace("d", "e"))
                        for tok in val_tokens[: len(active_cols)]
                    ]
                except ValueError:
                    continue
                if not all(math.isfinite(v) for v in vals):
                    all_finite = False
                    continue
                col_map = dict(zip(active_cols, vals))
                if table_kind == "disp":
                    u1 = col_map.get("U1", 0.0)
                    u2 = col_map.get("U2", 0.0)
                    u3 = col_map.get("U3", 0.0)
                    row_disp_mags.append(math.sqrt(u1 * u1 + u2 * u2 + u3 * u3))
                    row_disp_comps.append(max(abs(u1), abs(u2), abs(u3)))
                elif table_kind == "stress":
                    if "MISES" in col_map:
                        row_mises.append(abs(col_map["MISES"]))
                    elif all(c in col_map for c in ("S11", "S22", "S33", "S12")):
                        row_mises.append(
                            _von_mises(
                                col_map["S11"],
                                col_map["S22"],
                                col_map["S33"],
                                col_map.get("S12", 0.0),
                                col_map.get("S13", 0.0),
                                col_map.get("S23", 0.0),
                            )
                        )
                    if "PEEQ" in col_map:
                        row_peeq.append(abs(col_map["PEEQ"]))

    if row_disp_mags:
        best_dm = max(row_disp_mags)
        max_disp_mag = best_dm if max_disp_mag is None else max(max_disp_mag, best_dm)
    if row_disp_comps:
        best_dc = max(row_disp_comps)
        max_disp_comp = best_dc if max_disp_comp is None else max(max_disp_comp, best_dc)
    if row_mises:
        best_vm = max(row_mises)
        max_vm = best_vm if max_vm is None else max(max_vm, best_vm)
    if row_peeq:
        max_peeq = max(row_peeq)
    if row_rf_total is not None:
        rf_mag = math.sqrt(sum(c * c for c in row_rf_total))

    return {
        "exists": True,
        "path": str(dat_path),
        "sha256": _file_sha256(dat_path),
        "diagnostics": diag,
        "observables": {
            "all_finite": all_finite,
            "max_displacement_mag": _finite_or_none(max_disp_mag),
            "max_displacement_component": _finite_or_none(max_disp_comp),
            "max_von_mises_stress": _finite_or_none(max_vm),
            "max_stress_component": _finite_or_none(max_s_comp),
            "max_peeq": _finite_or_none(max_peeq),
            "reaction_force_mag": _finite_or_none(rf_mag),
        },
    }


def _analyze_abaqus_run(
    primary_path: Path,
    *,
    include_siblings: bool = True,
    max_cutbacks: int = 0,
    max_sdi: int = 8,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if not primary_path.exists():
        return {
            "path": str(primary_path),
            "exists": False,
            "healthy": False,
            "failure_reasons": [f"abaqus_log_not_found({primary_path})"],
            "observables": {},
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    ext = primary_path.suffix.lower()
    stem = primary_path.with_suffix("")
    sta_path = primary_path if ext == ".sta" else (stem.with_suffix(".sta") if include_siblings else Path(""))
    msg_path = primary_path if ext == ".msg" else (stem.with_suffix(".msg") if include_siblings else Path(""))
    dat_path = primary_path if ext == ".dat" else (stem.with_suffix(".dat") if include_siblings else Path(""))

    files_inspected: list[str] = []
    sta_info = _parse_abaqus_sta_file(sta_path) if str(sta_path) and sta_path.exists() else _parse_abaqus_sta_file(Path("__missing__"))
    if sta_info["exists"]:
        files_inspected.append(str(sta_path))

    msg_diag: dict[str, Any] | None = None
    if str(msg_path) and msg_path.exists():
        files_inspected.append(str(msg_path))
        msg_diag = _scan_abaqus_diagnostics(msg_path.read_text(encoding="utf-8", errors="replace"))

    dat_info = _parse_abaqus_dat_file(dat_path) if str(dat_path) and dat_path.exists() else _parse_abaqus_dat_file(Path("__missing__"))
    if dat_info["exists"]:
        files_inspected.append(str(dat_path))

    extra_diag: dict[str, Any] | None = None
    if str(primary_path) not in files_inspected:
        files_inspected.append(str(primary_path))
        raw_txt = primary_path.read_text(encoding="utf-8", errors="replace")
        extra_diag = _scan_abaqus_diagnostics(raw_txt)
        if not sta_info["exists"]:
            sta_info = _parse_abaqus_sta_file(primary_path)

    all_errors: list[str] = []
    all_warnings: list[str] = []
    neg_eig_total = 0
    singularity_total = 0
    msg_sdi_lines = 0
    cutback_msgs = 0
    plasticity_faults = 0
    contact_faults = 0
    completed_ok = sta_info["completed_successfully"]
    aborted = bool(sta_info["analysis_aborted"])
    has_solver_marker = False

    for d in (msg_diag, dat_info.get("diagnostics"), extra_diag):
        if not d:
            continue
        for e in d["errors"]:
            if e not in all_errors:
                all_errors.append(e)
        for w in d["warnings"]:
            if w not in all_warnings:
                all_warnings.append(w)
        neg_eig_total += int(d["negative_eigenvalue_count"])
        singularity_total += int(d["numerical_singularity_count"])
        msg_sdi_lines += int(d["severe_discontinuity_lines"])
        cutback_msgs += int(d["cutback_messages"])
        plasticity_faults += int(d["plasticity_nonconvergence_count"])
        contact_faults += int(d["contact_nonconvergence_count"])
        if d.get("has_solver_marker"):
            has_solver_marker = True
        if d["analysis_aborted"]:
            aborted = True
            completed_ok = False
        elif d["completed_successfully"] is True and completed_ok is None:
            completed_ok = True

    unconverged_cutbacks = max(int(sta_info["unconverged_cutbacks"]), cutback_msgs)
    total_sdi = max(int(sta_info["total_severe_discontinuity_iters"]), msg_sdi_lines)
    max_sdi_inc = int(sta_info["max_sdi_per_increment"])

    observables: dict[str, Any] = dict(dat_info.get("observables") or {})
    if sta_info.get("final_dof_monitor") is not None:
        observables["final_dof_monitor"] = sta_info["final_dof_monitor"]
    all_finite = bool(observables.get("all_finite", True))

    has_numeric_obs = any(
        observables.get(k) is not None
        for k in (
            "max_displacement_mag",
            "max_displacement_component",
            "max_von_mises_stress",
            "max_stress_component",
            "max_peeq",
            "reaction_force_mag",
            "final_dof_monitor",
        )
    )
    has_recognized_evidence = bool(
        (sta_info["exists"] and sta_info["total_rows"] > 0)
        or has_numeric_obs
        or (completed_ok is True and has_solver_marker)
    )

    failure_reasons: list[str] = []
    if not has_recognized_evidence:
        failure_reasons.append("unrecognized_or_empty_abaqus_solver_log")
    if aborted:
        failure_reasons.append("analysis_not_completed_aborted")
    if all_errors:
        failure_reasons.append(f"abaqus_fatal_errors(count={len(all_errors)})")
    if unconverged_cutbacks > int(max_cutbacks):
        failure_reasons.append(
            f"unconverged_cutbacks(count={unconverged_cutbacks}, max_allowed={int(max_cutbacks)})"
        )
    if max_sdi_inc > int(max_sdi) or msg_sdi_lines > int(max_sdi) * 2:
        failure_reasons.append(
            f"excessive_severe_discontinuity_iters(max_per_inc={max_sdi_inc}, total={total_sdi}, max_allowed={int(max_sdi)})"
        )
    if neg_eig_total > 0:
        failure_reasons.append(f"negative_eigenvalues(count={neg_eig_total})")
    if singularity_total > 0:
        failure_reasons.append(f"numerical_singularities(count={singularity_total})")
    if plasticity_faults > 0:
        failure_reasons.append(f"plastic_strain_nonconvergence(count={plasticity_faults})")
    if contact_faults > 0:
        failure_reasons.append(f"contact_nonconvergence(count={contact_faults})")
    if not all_finite:
        failure_reasons.append("non_finite_observables")

    healthy = len(failure_reasons) == 0

    return {
        "path": str(primary_path),
        "sha256": _file_sha256(primary_path),
        "exists": True,
        "files_inspected": files_inspected,
        "healthy": healthy,
        "completed_successfully": completed_ok,
        "analysis_aborted": aborted,
        "unconverged_cutbacks": unconverged_cutbacks,
        "total_severe_discontinuity_iters": total_sdi,
        "max_sdi_per_increment": max_sdi_inc,
        "negative_eigenvalue_count": neg_eig_total,
        "numerical_singularity_count": singularity_total,
        "plasticity_nonconvergence_count": plasticity_faults,
        "contact_nonconvergence_count": contact_faults,
        "errors": all_errors,
        "warnings": all_warnings[:25],
        "sta": sta_info if sta_info["exists"] else None,
        "observables": observables,
        "failure_reasons": failure_reasons,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _compute_abaqus_refinement_delta(
    coarse_obs: dict[str, Any],
    fine_obs: dict[str, Any],
) -> tuple[float | None, dict[str, float]]:
    keys = (
        "max_displacement_mag",
        "max_displacement_component",
        "max_von_mises_stress",
        "max_stress_component",
        "max_peeq",
        "reaction_force_mag",
        "final_dof_monitor",
    )
    per_metric: dict[str, float] = {}
    for k in keys:
        vc = coarse_obs.get(k)
        vf = fine_obs.get(k)
        if vc is None or vf is None:
            continue
        fc, ff = float(vc), float(vf)
        if not (math.isfinite(fc) and math.isfinite(ff)):
            per_metric[k] = 1e6
            continue
        denom = max(abs(ff), 1e-12)
        per_metric[k] = round(abs(ff - fc) / denom, 8)
    if not per_metric:
        return None, {}
    return max(per_metric.values()), per_metric


def audit_abaqus(
    sta_or_dat_path: str | Path,
    *,
    fine_path: str | Path | None = None,
    mesh_tol: float = 0.05,
    max_cutbacks: int = 0,
    max_sdi: int = 8,
    include_siblings: bool = True,
    seal_path: str | Path | None = None,
    seed: str = "seamforge-audit-abaqus-v1",
) -> dict[str, Any]:
    """Audit real Abaqus/CalculiX .sta/.msg/.dat solver logs and assign ASME V&V 10 Evidence Tiers."""
    t0 = time.perf_counter()
    coarse_rep = _analyze_abaqus_run(
        Path(sta_or_dat_path),
        include_siblings=include_siblings,
        max_cutbacks=max_cutbacks,
        max_sdi=max_sdi,
    )

    fine_rep: dict[str, Any] | None = None
    mesh_delta: float | None = None
    metric_deltas: dict[str, float] = {}
    mesh_refinement_verified = False
    quarantine_reasons: list[str] = []

    if not coarse_rep["healthy"]:
        quarantine_reasons.extend(f"coarse:{r}" for r in coarse_rep["failure_reasons"])

    if fine_path is not None:
        fine_rep = _analyze_abaqus_run(
            Path(fine_path),
            include_siblings=include_siblings,
            max_cutbacks=max_cutbacks,
            max_sdi=max_sdi,
        )
        if not fine_rep["healthy"]:
            quarantine_reasons.extend(f"fine:{r}" for r in fine_rep["failure_reasons"])

        mesh_delta, metric_deltas = _compute_abaqus_refinement_delta(
            coarse_rep.get("observables") or {},
            fine_rep.get("observables") or {},
        )
        if mesh_delta is None:
            quarantine_reasons.append("no_shared_observables_for_mesh_refinement_delta")
        elif mesh_delta >= float(mesh_tol):
            quarantine_reasons.append(
                f"mesh_refinement_delta_exceeds_tol({mesh_delta:.6f} >= {float(mesh_tol):.6f})"
            )
        else:
            mesh_refinement_verified = True

        qualified = len(quarantine_reasons) == 0
        evidence_tier = "C" if qualified else "D"
        passed = qualified
        qual_status = "TIER_C_ASME_VV10_QUALIFIED" if qualified else "TIER_D_QUARANTINED"
    else:
        if coarse_rep["healthy"]:
            qualified = False
            evidence_tier = "D"
            passed = True
            qual_status = "CONVERGED_UNREFINED_SINGLE_RUN"
            quarantine_reasons.append("single_mesh_only_no_fine_path_h_refinement")
        else:
            qualified = False
            evidence_tier = "D"
            passed = False
            qual_status = "TIER_D_SOLVER_FAILURE"

    payload: dict[str, Any] = {
        "schema": "seamforge.audit_abaqus.v1",
        "standard": "ASME V&V 10",
        "passed": passed,
        "exit_code": 0 if passed else 1,
        "qualified": qualified,
        "evidence_tier": evidence_tier,
        "qualification_status": qual_status,
        "mesh_tol": float(mesh_tol),
        "mesh_refinement_verified": mesh_refinement_verified,
        "mesh_refinement_delta": mesh_delta,
        "metric_refinement_deltas": metric_deltas,
        "quarantine_reasons": quarantine_reasons,
        "coarse": coarse_rep,
        "fine": fine_rep,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }

    receipt_info = _seal_report(
        payload,
        seal_path,
        artifact_type="seamforge_audit_abaqus",
        key_id="seamforge-audit-abaqus",
        seed=seed,
    )
    if receipt_info:
        payload["receipt"] = receipt_info
    return payload


def format_audit_abaqus_report(report: dict[str, Any]) -> str:
    status = "PASS" if report["passed"] else "FAIL"
    coarse = report.get("coarse") or {}
    c_obs = coarse.get("observables") or {}
    lines = [
        f"[audit-abaqus: {status}] Tier {report['evidence_tier']} "
        f"(qualified={report['qualified']}, status={report['qualification_status']}, std={report['standard']})",
        f"  Coarse Log : {coarse.get('path')} (cutbacks={coarse.get('unconverged_cutbacks', 0)}, "
        f"sdi_max={coarse.get('max_sdi_per_increment', 0)}, "
        f"neg_eig={coarse.get('negative_eigenvalue_count', 0)}, "
        f"plasticity_faults={coarse.get('plasticity_nonconvergence_count', 0)}, "
        f"contact_faults={coarse.get('contact_nonconvergence_count', 0)})",
        f"  Observables: max|u|={c_obs.get('max_displacement_mag')}, "
        f"max_vm_stress={c_obs.get('max_von_mises_stress')}, "
        f"max_peeq={c_obs.get('max_peeq')}, dof_mon={c_obs.get('final_dof_monitor')}",
    ]
    if report.get("fine") is not None:
        fine = report["fine"]
        lines.append(
            f"  Fine Log   : {fine.get('path')} (cutbacks={fine.get('unconverged_cutbacks', 0)}, "
            f"neg_eig={fine.get('negative_eigenvalue_count', 0)})"
        )
        lines.append(
            f"  Mesh Gate  : h->h/2 delta={report['mesh_refinement_delta']} "
            f"(tol={report['mesh_tol']}, verified={report['mesh_refinement_verified']})"
        )
    for reason in report.get("quarantine_reasons", []):
        lines.append(f"  NOTE/GATE  : {reason}")
    if "receipt" in report:
        rcpt = report["receipt"]
        lines.append(
            f"  Sealed     : {rcpt['seal_path']} "
            f"(merkle={rcpt['merkle_root_hex'][:16]}..., pubkey={rcpt['public_key_hex'][:16]}...)"
        )
    return "\n".join(lines)
