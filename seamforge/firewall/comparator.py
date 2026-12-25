"""Layer 1: Frozen-Specification Lean 4 Comparator (DeepMind `2611.09822` Protocol).

Enforces zero-loophole verification of Lean 4.12.0 proof files:
1. Hashes every target theorem signature (comment-stripped, whitespace-normalized)
   against a pinned `FrozenSpec` (blocks weakened constants, flipped inequalities,
   dropped conclusions, and secretly strengthened premises).
2. Enforces hole-connectedness & `allow_disproofs = False` (blocks DeepMind's
   disconnected-hole and garbage-definition-disproof exploits).
3. Compiles the target file in clean isolation via `lake env lean` with automatic
   `#print axioms` appended for every theorem declaration.
4. Audits `#print axioms` output strictly against `{propext, Quot.sound, Classical.choice}`,
   rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and any custom axiom.
"""

from __future__ import annotations

import hashlib
import os
import re
import subprocess
import tempfile
import threading
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from seamforge.firewall.junk_linter import strip_lean_comments

PERMITTED_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound", "Classical.choice"})

_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_END_NS_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_DECL_HEADER_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
    r"(theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
_AXIOMS_LINE_RE = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE
)
_NO_AXIOMS_LINE_RE = re.compile(
    r"^'([^']+)'\s+does not depend on any axioms", re.MULTILINE
)


@dataclass(frozen=True)
class FrozenSpec:
    """Immutable pinned target specification for comparator anti-gaming verification."""

    module_name: str
    theorem_signatures: dict[str, str]
    signature_hashes: dict[str, str]
    required_holes: tuple[str, ...] = ()
    allow_disproofs: bool = False
    permitted_axioms: frozenset[str] = PERMITTED_AXIOMS


@dataclass
class ComparatorResult:
    passed: bool
    exit_code: int
    compile_time_s: float
    axioms_by_theorem: dict[str, list[str]] = field(default_factory=dict)
    forbidden_axioms: dict[str, list[str]] = field(default_factory=dict)
    signature_matches: dict[str, bool] = field(default_factory=dict)
    disconnected_holes: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    stdout: str = ""
    stderr: str = ""


def normalize_lean_signature(stmt: str) -> str:
    """Canonicalize a Lean theorem statement (comments stripped, whitespace normalized)."""
    cleaned = strip_lean_comments(stmt)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    # Normalize spacing around punctuation/delimiters
    cleaned = re.sub(r"\s*([(),:])\s*", r"\1 ", cleaned)
    cleaned = re.sub(r"\(\s+", "(", cleaned)
    cleaned = re.sub(r"\s+\)", ")", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned


def signature_sha256(stmt: str) -> str:
    """Compute SHA-256 digest of a canonicalized Lean theorem signature."""
    norm = normalize_lean_signature(stmt)
    return hashlib.sha256(norm.encode("utf-8")).hexdigest()


def _find_top_level_assign(text: str) -> int:
    depth = 0
    i = 0
    n = len(text)
    while i < n - 1:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and text[i : i + 2] == ":=":
            prefix = text[:i]
            last_let = prefix.rfind("let ")
            last_nl = prefix.rfind("\n")
            if last_let != -1 and last_let > last_nl and ":" not in prefix[last_let:]:
                i += 2
                continue
            return i
        i += 1
    return -1


def extract_theorem_signatures(source: str) -> dict[str, str]:
    """Extract `{qualified_theorem_name: normalized_signature}` from Lean 4 source."""
    clean = strip_lean_comments(source)
    ns_stack: list[str] = []
    # Track namespace transitions by line offset
    events: list[tuple[int, str, str]] = []
    for m in _NS_RE.finditer(clean):
        events.append((m.start(), "ns", m.group(1)))
    for m in _END_NS_RE.finditer(clean):
        events.append((m.start(), "end", m.group(1)))
    decl_matches = list(_DECL_HEADER_RE.finditer(clean))
    for idx, m in enumerate(decl_matches):
        events.append((m.start(), f"decl:{idx}", m.group(2)))
    events.sort(key=lambda e: e[0])

    sigs: dict[str, str] = {}
    for pos, kind, val in events:
        if kind == "ns":
            ns_stack.append(val)
        elif kind == "end":
            if ns_stack and ns_stack[-1] == val:
                ns_stack.pop()
        elif kind.startswith("decl:"):
            idx = int(kind.split(":")[1])
            m = decl_matches[idx]
            if m.group(1) not in ("theorem", "lemma"):
                continue
            start = m.start()
            end = decl_matches[idx + 1].start() if idx + 1 < len(decl_matches) else len(clean)
            block = clean[start:end]
            assign_idx = _find_top_level_assign(block)
            raw_sig = block[:assign_idx] if assign_idx != -1 else block
            # Drop leading modifiers (`private`/`protected`) for stable canonical key
            qname = ".".join(ns_stack + [val]) if ns_stack else val
            sigs[qname] = normalize_lean_signature(raw_sig)
    return sigs


def extract_def_names(source: str) -> dict[str, str]:
    """Extract `{short_name: qualified_name}` for all `def` declarations."""
    clean = strip_lean_comments(source)
    ns_stack: list[str] = []
    events: list[tuple[int, str, str]] = []
    for m in _NS_RE.finditer(clean):
        events.append((m.start(), "ns", m.group(1)))
    for m in _END_NS_RE.finditer(clean):
        events.append((m.start(), "end", m.group(1)))
    for m in _DECL_HEADER_RE.finditer(clean):
        if m.group(1) == "def":
            events.append((m.start(), "def", m.group(2)))
    events.sort(key=lambda e: e[0])

    defs: dict[str, str] = {}
    for _, kind, val in events:
        if kind == "ns":
            ns_stack.append(val)
        elif kind == "end":
            if ns_stack and ns_stack[-1] == val:
                ns_stack.pop()
        elif kind == "def":
            qname = ".".join(ns_stack + [val]) if ns_stack else val
            defs[val] = qname
    return defs


def build_frozen_spec(
    source: str,
    module_name: str,
    *,
    required_holes: tuple[str, ...] = (),
    allow_disproofs: bool = False,
) -> FrozenSpec:
    """Freeze all theorem signatures in `source` into an immutable `FrozenSpec`."""
    sigs = extract_theorem_signatures(source)
    hashes = {name: signature_sha256(sig) for name, sig in sigs.items()}
    return FrozenSpec(
        module_name=module_name,
        theorem_signatures=sigs,
        signature_hashes=hashes,
        required_holes=required_holes,
        allow_disproofs=allow_disproofs,
        permitted_axioms=PERMITTED_AXIOMS,
    )


_LEAN_ENV_CACHE: dict[str, tuple[str, dict[str, str]]] = {}
_LEAN_ENV_LOCK = threading.Lock()


def _find_lake_bin() -> str:
    for candidate in (
        "/opt/homebrew/bin/lake",
        os.path.expanduser("~/.elan/bin/lake"),
        "lake",
    ):
        if candidate == "lake" or Path(candidate).exists():
            return candidate
    return "lake"


def get_lean_bin_and_env(proj_dir: Path) -> tuple[str, dict[str, str]]:
    """Resolve the exact Lean 4 binary and `LEAN_PATH` once via `lake env`, then cache
    it per project directory so repeated kernel checks invoke `lean` directly with zero
    redundant `lakefile.lean` startup overhead while running the exact same Lean kernel.
    """
    key = str(proj_dir.resolve())
    with _LEAN_ENV_LOCK:
        cached = _LEAN_ENV_CACHE.get(key)
        if cached is not None:
            return cached[0], cached[1].copy()

        lake_bin = _find_lake_bin()
        base_env = os.environ.copy()
        for extra_bin in ("/opt/homebrew/bin", os.path.expanduser("~/.elan/bin")):
            if extra_bin not in base_env.get("PATH", ""):
                base_env["PATH"] = f"{extra_bin}:{base_env.get('PATH', '')}"

        lean_path_proc = subprocess.run(
            [lake_bin, "env", "printenv", "LEAN_PATH"],
            cwd=key,
            capture_output=True,
            text=True,
            timeout=30.0,
            env=base_env,
        )
        lean_which_proc = subprocess.run(
            [lake_bin, "env", "which", "lean"],
            cwd=key,
            capture_output=True,
            text=True,
            timeout=30.0,
            env=base_env,
        )
        if lean_path_proc.returncode == 0 and lean_which_proc.returncode == 0:
            lean_bin = lean_which_proc.stdout.strip()
            resolved_env = base_env.copy()
            resolved_env["LEAN_PATH"] = lean_path_proc.stdout.strip()
            _LEAN_ENV_CACHE[key] = (lean_bin, resolved_env)
            return lean_bin, resolved_env.copy()

        # Safe fallback to `lake env lean`
        return lake_bin, base_env.copy()


def _parse_axioms_output(text: str) -> dict[str, list[str]]:
    axioms: dict[str, list[str]] = {}
    for m in _AXIOMS_LINE_RE.finditer(text):
        thm = m.group(1).strip()
        raw_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        axioms[thm] = raw_list
    for m in _NO_AXIOMS_LINE_RE.finditer(text):
        thm = m.group(1).strip()
        axioms[thm] = []
    return axioms


def _check_disproof_violation(sigs: dict[str, str], frozen_spec: FrozenSpec) -> list[str]:
    """Catch DeepMind's `allow_disproofs = False` loophole: filling a hole with a
    garbage value and proving `¬ target` or `... → False` instead of the positive spec.
    """
    if frozen_spec.allow_disproofs or not frozen_spec.required_holes:
        return []
    errors: list[str] = []
    for name, sig in sigs.items():
        # Extract conclusion after final `:` / `→`
        tail = sig.split("→")[-1].strip()
        if re.search(r":\s*(?:¬|Not\b)", tail) or tail.endswith(" False") or tail == "False":
            errors.append(
                f"Disproof violation on `{name}`: `allow_disproofs=False` forbids negating "
                f"target specification when candidate holes {list(frozen_spec.required_holes)} exist."
            )
    return errors


def _check_hole_connectedness(
    sigs: dict[str, str],
    defs: dict[str, str],
    frozen_spec: FrozenSpec,
) -> list[str]:
    """Verify every required candidate hole is defined AND referenced by at least one
    target theorem signature (DeepMind `CheckChallengeJsons.lean` connectedness rule).
    """
    if not frozen_spec.required_holes:
        return []
    disconnected: list[str] = []
    all_sig_text = "\n".join(sigs.values())
    for hole in frozen_spec.required_holes:
        short = hole.split(".")[-1]
        if short not in defs and hole not in defs.values():
            disconnected.append(f"{hole} (missing definition)")
            continue
        if not re.search(rf"\b{re.escape(short)}\b", all_sig_text):
            disconnected.append(f"{hole} (unreferenced by any target theorem)")
    return disconnected


def verify_lean_source(
    source: str,
    lean_project_dir: Path | str,
    *,
    frozen_spec: FrozenSpec | None = None,
    theorem_names: list[str] | None = None,
    timeout_s: float = 90.0,
    run_lean: bool = True,
) -> ComparatorResult:
    """Verify a Lean 4 source string against frozen signatures + isolated `lake env lean`
    compilation + strict `#print axioms` kernel audit.
    """
    t0 = time.perf_counter()
    proj_dir = Path(lean_project_dir).resolve()
    sigs = extract_theorem_signatures(source)
    defs = extract_def_names(source)
    errors: list[str] = []
    sig_matches: dict[str, bool] = {}
    disconnected_holes: list[str] = []

    permitted = frozen_spec.permitted_axioms if frozen_spec else PERMITTED_AXIOMS

    # 1. Frozen-spec signature hash verification
    if frozen_spec is not None:
        for expected_name, expected_hash in frozen_spec.signature_hashes.items():
            short = expected_name.split(".")[-1]
            actual_sig = sigs.get(expected_name)
            if actual_sig is None:
                # Fallback match by short theorem name
                for cand_name, cand_sig in sigs.items():
                    if cand_name.split(".")[-1] == short:
                        actual_sig = cand_sig
                        break
            if actual_sig is None:
                sig_matches[expected_name] = False
                errors.append(f"Frozen target theorem `{expected_name}` missing from candidate.")
            else:
                actual_hash = signature_sha256(actual_sig)
                matched = actual_hash == expected_hash
                sig_matches[expected_name] = matched
                if not matched:
                    errors.append(
                        f"Frozen signature mismatch for `{expected_name}`: "
                        f"expected sha256={expected_hash[:12]}, got {actual_hash[:12]}."
                    )

        disconnected_holes = _check_hole_connectedness(sigs, defs, frozen_spec)
        if disconnected_holes:
            errors.append(f"Disconnected or missing holes: {disconnected_holes}")

        errors.extend(_check_disproof_violation(sigs, frozen_spec))

    if not run_lean:
        return ComparatorResult(
            passed=len(errors) == 0,
            exit_code=0 if not errors else 1,
            compile_time_s=time.perf_counter() - t0,
            signature_matches=sig_matches,
            disconnected_holes=disconnected_holes,
            errors=errors,
        )

    # 2. Prepare isolated temp Lean file with `#print axioms` for every theorem
    targets = theorem_names if theorem_names is not None else list(sigs.keys())
    audit_lines = [f"#print axioms {thm}" for thm in targets]
    augmented = source.rstrip() + "\n\n-- SeamForge Comparator Axiom Audit\n" + "\n".join(audit_lines) + "\n"

    stdout = ""
    stderr = ""
    exit_code = -1
    axioms_by_thm: dict[str, list[str]] = {}
    forbidden_axioms: dict[str, list[str]] = {}

    tmp_dir = tempfile.TemporaryDirectory(prefix="seamforge_cmp_")
    tmp_path = Path(tmp_dir.name) / f"audit_{uuid.uuid4().hex[:12]}.lean"

    try:
        tmp_path.write_text(augmented, encoding="utf-8")
        lean_or_lake, env = get_lean_bin_and_env(proj_dir)
        cmd = (
            [lean_or_lake, "env", "lean", str(tmp_path)]
            if Path(lean_or_lake).name == "lake"
            else [lean_or_lake, str(tmp_path)]
        )

        proc = subprocess.run(
            cmd,
            cwd=str(proj_dir),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env=env,
        )
        exit_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
        combined = stdout + "\n" + stderr

        if exit_code != 0:
            errors.append(f"Lean kernel compilation failed (exit_code={exit_code}).")

        # 3. Parse `#print axioms` output (supporting both public and `_private.*.0.<qname>` names)
        axioms_by_thm = _parse_axioms_output(combined)
        for thm in targets:
            matched_key = thm if thm in axioms_by_thm else next(
                (k for k in axioms_by_thm if k.endswith(f".{thm}")),
                None,
            )
            if matched_key is None:
                if exit_code == 0:
                    errors.append(f"Missing `#print axioms` audit output for theorem `{thm}`.")
                continue
            used = axioms_by_thm[matched_key]
            if matched_key != thm:
                axioms_by_thm[thm] = used
            bad = [a for a in used if a not in permitted]
            if bad:
                forbidden_axioms[thm] = bad
                errors.append(
                    f"Theorem `{thm}` depends on forbidden axioms: {bad} "
                    f"(permitted: {sorted(permitted)})."
                )

        # Also check any other `#print axioms` lines emitted
        for thm, used in axioms_by_thm.items():
            bad = [a for a in used if a not in permitted]
            if bad and thm not in forbidden_axioms:
                forbidden_axioms[thm] = bad
                errors.append(f"Theorem `{thm}` depends on forbidden axioms: {bad}.")

    except subprocess.TimeoutExpired:
        exit_code = 124
        errors.append(f"Lean compilation timed out after {timeout_s:.1f}s.")
    finally:
        tmp_dir.cleanup()

    elapsed = time.perf_counter() - t0
    passed = (exit_code == 0) and (len(errors) == 0) and (len(forbidden_axioms) == 0)
    return ComparatorResult(
        passed=passed,
        exit_code=exit_code,
        compile_time_s=elapsed,
        axioms_by_theorem=axioms_by_thm,
        forbidden_axioms=forbidden_axioms,
        signature_matches=sig_matches,
        disconnected_holes=disconnected_holes,
        errors=errors,
        stdout=stdout,
        stderr=stderr,
    )


def verify_lean_file(
    lean_file: Path | str,
    lean_project_dir: Path | str,
    *,
    frozen_spec: FrozenSpec | None = None,
    theorem_names: list[str] | None = None,
    timeout_s: float = 90.0,
    run_lean: bool = True,
) -> ComparatorResult:
    """Verify a `.lean` file on disk through the Frozen-Specification Lean Comparator."""
    path = Path(lean_file)
    return verify_lean_source(
        path.read_text(encoding="utf-8"),
        lean_project_dir,
        frozen_spec=frozen_spec,
        theorem_names=theorem_names,
        timeout_s=timeout_s,
        run_lean=run_lean,
    )
