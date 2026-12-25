"""Universal Drop-In Scientific Audit Utilities for SeamForge v0.3.0.

Provides three standalone, domain-agnostic audit and qualification tools that
any external scientist or engineering lab can run directly on their own files:

  1. ``audit_lean`` (``seamforge audit-lean <path>``):
     Runs SeamForge's Faithfulness and Anti-Gaming Firewall on arbitrary external
     ``.lean`` files or directories (static junk/dimensional linter, isolated
     Lean 4 kernel compilation + strict ``#print axioms`` enforcement against
     ``{propext, Classical.choice, Quot.sound}``, live opaque ``VacQ``
     non-vacuity probing, and optional frozen-specification signature hashing).

  2. ``audit_stim`` (``seamforge audit-stim <circuit.stim>``):
     Audits arbitrary external ``.stim`` quantum error-correction circuits via
     Stim 1.16.0: exact noiseless determinism verification, shortest graphlike
     and general undetectable logical fault witness extraction, single-fault
     zero-detector-flip DEM confirmation, optional hook-error distance-collapse
     detection (``d_circ < d_code``), and optional ``R -> R + 2`` round-depth
     invariance gating (Tier C vs Tier D quarantine).

  3. ``wrap_ccx`` (``seamforge wrap-ccx <deck.inp>``):
     Wraps arbitrary external CalculiX/Abaqus ``.inp`` decks in an isolated
     temporary directory, runs native ``ccx``, parses stdout plus ``.sta``,
     ``.cvg``, ``.dat`` (and ``.frd`` fallback) for errors, negative eigenvalues,
     unconverged cutbacks, and peak displacement/stress observables, optionally
     checks ``h -> h/2`` mesh-refinement convergence against ``--fine-deck``,
     and assigns ASME V&V 10 Evidence Tiers (A-D).

All three tools emit structured JSON (``--json``) and can cryptographically seal
results offline via RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle receipts
(``--seal <out.json>``), verifiable offline with ``seamforge verify-receipts``.
"""

from __future__ import annotations

import hashlib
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


def _serialize_explained_witness(
    witness: list[stim.ExplainedError],
    dem_mechanisms: set[tuple[frozenset[int], int]],
    num_observables: int,
) -> dict[str, Any]:
    """Confirm a candidate logical fault witness against exact DEM single-fault mechanisms."""
    total_detectors: set[int] = set()
    total_obs_mask = 0
    single_fault_matches = 0
    faults: list[dict[str, Any]] = []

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

        in_dem = (det_ids, obs_mask) in dem_mechanisms
        if in_dem:
            single_fault_matches += 1
        total_detectors ^= set(det_ids)
        total_obs_mask ^= obs_mask

        loc_info: dict[str, Any] = {}
        if err.circuit_error_locations:
            loc0 = err.circuit_error_locations[0]
            paulis = [str(p.gate_target) for p in loc0.flipped_pauli_product]
            inst_off = (
                int(loc0.stack_frames[0].instruction_offset)
                if loc0.stack_frames
                else None
            )
            loc_info = {
                "tick_offset": int(loc0.tick_offset),
                "instruction_offset": inst_off,
                "flipped_pauli_product": paulis,
                "matching_circuit_locations": len(err.circuit_error_locations),
            }

        faults.append(
            {
                "dem_detectors": sorted(det_ids),
                "dem_observables": obs_ids,
                "in_dem": in_dem,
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
    return {
        "weight": len(witness),
        "single_fault_dem_matches": single_fault_matches,
        "witness_detector_flips": det_flips,
        "witness_observables_flipped": obs_flipped,
        "dem_witness_confirmed": confirmed,
        "faults": faults,
    }


def _analyze_single_stim_circuit(
    circuit_path: Path,
    *,
    max_search_errors: int = 4,
    noiseless_shots: int = 64,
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
            "errors": errors,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    # 2. Extract exact un-decomposed DEM single-fault mechanisms
    try:
        dem = circuit.detector_error_model(decompose_errors=False).flattened()
    except Exception as exc:
        errors.append(f"Noisy detector_error_model failed: {exc}")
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
            "errors": errors,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    dem_mechanisms: set[tuple[frozenset[int], int]] = set()
    num_dem_errors = 0
    for inst in dem:
        if inst.type != "error":
            continue
        num_dem_errors += 1
        d_set = frozenset(
            int(t.val) for t in inst.targets_copy() if t.is_relative_detector_id()
        )
        o_mask = 0
        for t in inst.targets_copy():
            if t.is_logical_observable_id():
                o_mask ^= 1 << int(t.val)
        dem_mechanisms.add((d_set, o_mask))

    has_noise = num_dem_errors > 0
    if not has_noise:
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
            "num_dem_errors": 0,
            "graphlike_distance": None,
            "search_distance": None,
            "d_circ": None,
            "witness_source": None,
            "dem_witness_confirmed": False,
            "witness": None,
            "errors": errors,
            "elapsed_s": round(time.perf_counter() - t0, 4),
        }

    # 3. Shortest graphlike logical error
    graphlike_witness: list[stim.ExplainedError] | None = None
    graphlike_note: str | None = None
    try:
        graphlike_witness = circuit.shortest_graphlike_error(
            ignore_ungraphlike_errors=True,
            canonicalize_circuit_errors=True,
        )
    except Exception as exc:
        graphlike_note = str(exc)

    # 4. General undetectable logical fault witness search (handles hypergraph/qLDPC errors)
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
            best_witness, dem_mechanisms, num_observables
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
        "errors": errors,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def audit_stim(
    circuit_path: str | Path,
    *,
    code_distance: int | None = None,
    fine_circuit_path: str | Path | None = None,
    max_search_errors: int = 4,
    seal_path: str | Path | None = None,
    seed: str = "seamforge-audit-stim-v1",
) -> dict[str, Any]:
    """Audit any external `.stim` circuit for determinism, hook collapse, and round invariance."""
    t0 = time.perf_counter()
    std_path = Path(circuit_path)
    std_rep = _analyze_single_stim_circuit(std_path, max_search_errors=max_search_errors)

    fine_rep: dict[str, Any] | None = None
    round_invariance_passed: bool | None = None
    quarantine_reasons: list[str] = []

    d_circ_std = std_rep.get("d_circ")
    d_circ_fine: int | None = None

    if not std_rep["deterministic"]:
        quarantine_reasons.append("non_deterministic_standard_circuit")
    elif std_rep["has_noise"] and not std_rep["dem_witness_confirmed"]:
        quarantine_reasons.append("unconfirmed_dem_witness_standard")

    if fine_circuit_path is not None:
        fine_rep = _analyze_single_stim_circuit(
            Path(fine_circuit_path), max_search_errors=max_search_errors
        )
        d_circ_fine = fine_rep.get("d_circ")
        if not fine_rep["deterministic"]:
            quarantine_reasons.append("non_deterministic_fine_circuit")
        elif fine_rep["has_noise"] and not fine_rep["dem_witness_confirmed"]:
            quarantine_reasons.append("unconfirmed_dem_witness_fine")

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

    qualified = len(quarantine_reasons) == 0
    if not qualified:
        evidence_tier = "D"
    elif fine_rep is not None and round_invariance_passed is True:
        evidence_tier = "C"
    elif std_rep["has_noise"] and std_rep["dem_witness_confirmed"]:
        evidence_tier = "B"
    else:
        evidence_tier = "B"

    # Hook collapse triggers exit 1 when --code-distance is supplied
    passed = bool(std_rep["deterministic"] and qualified and distance_ok)
    if hook_collapse_detected and fine_rep is None and evidence_tier != "D":
        # Preserves Tier C if R -> R+2 was verified (valid Tier-C hook counterexample),
        # otherwise marks Tier B/C with passed=False.
        pass

    payload: dict[str, Any] = {
        "schema": "seamforge.audit_stim.v1",
        "stim_version": stim.__version__,
        "passed": passed,
        "exit_code": 0 if passed else 1,
        "qualified": qualified,
        "evidence_tier": evidence_tier,
        "deterministic": std_rep["deterministic"],
        "code_distance_expected": code_distance,
        "d_circ": d_circ_std,
        "d_circ_fine": d_circ_fine,
        "graphlike_distance": std_rep.get("graphlike_distance"),
        "search_distance": std_rep.get("search_distance"),
        "hook_collapse_detected": hook_collapse_detected,
        "distance_retention": distance_retention,
        "dem_witness_confirmed": std_rep["dem_witness_confirmed"],
        "round_invariance_passed": round_invariance_passed,
        "quarantine_reasons": quarantine_reasons,
        "max_search_errors": int(max_search_errors),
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
        f"(qualified={report['qualified']}) | circuit={std['path']}",
        f"  Geometry   : qubits={std.get('num_qubits', 0)}, detectors={std.get('num_detectors', 0)}, "
        f"observables={std.get('num_observables', 0)}, ticks={std.get('num_ticks', 0)}",
        f"  Noiseless  : deterministic={report['deterministic']} "
        f"(det_flips={std.get('noiseless_detector_flips', 0)}, "
        f"obs_flips={std.get('noiseless_observable_flips', 0)})",
        f"  Distance   : d_circ={report['d_circ']} "
        f"(graphlike={report['graphlike_distance']}, search={report['search_distance']}, "
        f"expected={report['code_distance_expected']}, hook_collapse={report['hook_collapse_detected']})",
        f"  DEM Proof  : confirmed={report['dem_witness_confirmed']} "
        f"(source={std.get('witness_source')})",
    ]
    if report["fine"] is not None:
        lines.append(
            f"  Round Gate : d_circ_std={report['d_circ']} vs d_circ_fine={report['d_circ_fine']} "
            f"(round_invariance_passed={report['round_invariance_passed']})"
        )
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
