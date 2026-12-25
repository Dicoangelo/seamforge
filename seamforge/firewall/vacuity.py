"""Layer 2: Two-Phase Z3 (`SAT -> UNSAT`) Non-Vacuity Gate + Opaque `VacQ` Goal-Replacement Gate.

Implements BOTH complementary non-vacuity protocols from the Dec 2026 formal-science literature:
1. **Two-Phase Z3 (`SAT -> UNSAT`)** (`QEDCheck`, `arXiv:2612.38572`):
   - Phase 1 checks `SAT(premises)` and extracts a concrete physical witness model proving the
     hypothesis set is non-vacuously inhabited (catching contradictory preconditions immediately).
   - Phase 2 checks `SAT(premises ∧ ¬conclusion)` (`UNSAT` = valid entailment; `SAT` = explicit
     falsifying counterexample; `UNKNOWN` = handed off transparently to Lean 4 kernel).
   - Optional non-collapse check verifies two distinct physical witnesses separated by `δ > 0`
     (defeating single-point domain collapse).
2. **Opaque `VacQ` Goal-Replacement Gate** (`Beyond LLM Judge`, `arXiv:2610.20573` §3.3):
   - Clones the target Lean theorem replacing ONLY its conclusion with an opaque `axiom SeamForgeVacQ : Prop`.
   - Tests BOTH the original proof script AND an adversarial contradiction-finder tactic against `VacQ`.
   - REQUIRES Lean to FAIL to prove `SeamForgeVacQ`. If Lean succeeds in proving `SeamForgeVacQ`
     from the theorem's hypotheses, the hypotheses are provably contradictory (`False` derivable)
     and the theorem is 100% deterministically rejected as vacuous!
"""

from __future__ import annotations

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

import z3

from seamforge.firewall.comparator import _find_top_level_assign, get_lean_bin_and_env

# Z3 Python bindings share a global C++ main_ctx() that is not thread-safe.
_Z3_LOCK = threading.Lock()
from seamforge.firewall.junk_linter import strip_lean_comments


@dataclass
class TwoPhaseZ3Result:
    passed: bool
    phase1_status: str  # "sat" | "unsat" | "unknown"
    phase2_status: str  # "unsat" | "sat" | "unknown" | "skipped"
    witness: dict[str, str] = field(default_factory=dict)
    counterexample: dict[str, str] = field(default_factory=dict)
    vacuous_premises: bool = False
    non_collapse_verified: bool | None = None
    elapsed_ms: float = 0.0
    reason: str = ""


@dataclass
class VacQResult:
    passed: bool  # True iff VacQ proof FAILED (meaning premises are NOT contradictory!)
    theorem_name: str
    vacuous: bool  # True iff Lean proved opaque SeamForgeVacQ (VACUOUS!)
    original_proof_proved_vacq: bool = False
    exfalso_probe_proved_vacq: bool = False
    elapsed_s: float = 0.0
    details: str = ""


def _extract_model_dict(model: z3.ModelRef, variables: dict[str, z3.ArithRef]) -> dict[str, str]:
    out: dict[str, str] = {}
    for name, var in variables.items():
        val = model.eval(var, model_completion=True)
        out[name] = str(val)
    return out


def check_z3_two_phase(
    variables: dict[str, z3.ArithRef],
    premises: list[z3.BoolRef],
    conclusion: z3.BoolRef,
    *,
    timeout_ms: int = 5000,
    allow_phase2_unknown: bool = False,
) -> TwoPhaseZ3Result:
    """Run Two-Phase Z3 (`SAT -> UNSAT`) Non-Vacuity & Entailment Verification.

    - Phase 1: `SAT(premises)` -> must be `sat` with an explicit witness; `unsat` rejects as vacuous!
    - Phase 2: `SAT(premises ∧ ¬conclusion)` -> `unsat` confirms entailment; `sat` extracts counterexample.
    """
    t0 = time.perf_counter()

    with _Z3_LOCK:
        # Phase 1: Premises Satisfiability (Non-Vacuity)
        s1 = z3.Solver()
        s1.set("timeout", timeout_ms)
        for p in premises:
            s1.add(p)
        r1 = s1.check()
        p1_str = str(r1)

        if r1 == z3.unsat:
            return TwoPhaseZ3Result(
                passed=False,
                phase1_status="unsat",
                phase2_status="skipped",
                vacuous_premises=True,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                reason="Phase-1 UNSAT: premises are mutually contradictory (vacuous theorem).",
            )
        if r1 != z3.sat:
            return TwoPhaseZ3Result(
                passed=False,
                phase1_status=p1_str,
                phase2_status="skipped",
                vacuous_premises=False,
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                reason=f"Phase-1 returned `{p1_str}`: could not construct physical witness for premises.",
            )

        witness = _extract_model_dict(s1.model(), variables)

        # Phase 2: Entailment check `SAT(premises ∧ ¬conclusion)`
        s2 = z3.Solver()
        s2.set("timeout", timeout_ms)
        for p in premises:
            s2.add(p)
        s2.add(z3.Not(conclusion))
        r2 = s2.check()
        p2_str = str(r2)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0

        if r2 == z3.unsat:
            return TwoPhaseZ3Result(
                passed=True,
                phase1_status="sat",
                phase2_status="unsat",
                witness=witness,
                vacuous_premises=False,
                elapsed_ms=elapsed_ms,
                reason="Two-Phase PASS: Phase-1 witness found (SAT) and Phase-2 entailment proved (UNSAT).",
            )
        if r2 == z3.sat:
            cex = _extract_model_dict(s2.model(), variables)
            return TwoPhaseZ3Result(
                passed=False,
                phase1_status="sat",
                phase2_status="sat",
                witness=witness,
                counterexample=cex,
                vacuous_premises=False,
                elapsed_ms=elapsed_ms,
                reason=f"Phase-2 SAT counterexample found: premises do NOT entail conclusion ({cex}).",
            )

    # r2 == z3.unknown (common on quantified/transcendental NRA -> Lean 4 carries Phase 2)
    return TwoPhaseZ3Result(
        passed=allow_phase2_unknown,
        phase1_status="sat",
        phase2_status=p2_str,
        witness=witness,
        vacuous_premises=False,
        elapsed_ms=elapsed_ms,
        reason=(
            "Phase-1 SAT witness verified; Phase-2 Z3 returned `unknown` "
            "(delegated to Lean 4 kernel)."
            if allow_phase2_unknown
            else "Phase-2 Z3 returned `unknown` (entailment not discharged by Z3)."
        ),
    )


def check_z3_non_collapse(
    variables: dict[str, z3.ArithRef],
    premises: list[z3.BoolRef],
    *,
    min_separation: float = 1e-3,
    timeout_ms: int = 5000,
) -> tuple[bool, dict[str, str], dict[str, str]]:
    """Verify the feasible region does not collapse to a single point by finding two
    distinct satisfying witnesses separated by at least `min_separation` in L1 norm.
    """
    with _Z3_LOCK:
        s1 = z3.Solver()
        s1.set("timeout", timeout_ms)
        for p in premises:
            s1.add(p)
        if s1.check() != z3.sat:
            return False, {}, {}
        m1 = s1.model()
        w1 = _extract_model_dict(m1, variables)

        s2 = z3.Solver()
        s2.set("timeout", timeout_ms)
        for p in premises:
            s2.add(p)
        diffs = []
        for var in variables.values():
            v1 = m1.eval(var, model_completion=True)
            diffs.append(
                z3.Or(
                    var - v1 >= z3.RealVal(str(min_separation)),
                    v1 - var >= z3.RealVal(str(min_separation)),
                )
            )
        if not diffs:
            return False, w1, {}
        s2.add(z3.Or(*diffs))
        if s2.check() != z3.sat:
            return False, w1, {}
        w2 = _extract_model_dict(s2.model(), variables)
        return True, w1, w2


_THM_FIND_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)


def _replace_theorem_conclusion_with_vacq(
    source: str,
    theorem_name: str,
    *,
    use_exfalso_probe: bool = False,
) -> tuple[str, str]:
    """Clone `source`, inject `private axiom SeamForgeVacQ : Prop`, and replace the
    conclusion of `theorem_name` with `SeamForgeVacQ`.

    Returns `(cloned_source, error_message)`.
    """
    short_target = theorem_name.split(".")[-1]
    clean = strip_lean_comments(source)

    matches = list(_THM_FIND_RE.finditer(clean))
    target_idx = -1
    for idx, m in enumerate(matches):
        if m.group(1) == short_target:
            target_idx = idx
            break
    if target_idx == -1:
        return "", f"Theorem `{theorem_name}` not found in source."

    m = matches[target_idx]
    decl_start = m.start()
    # Find end of declaration in clean source
    next_decl = matches[target_idx + 1].start() if target_idx + 1 < len(matches) else len(clean)
    # Also stop at next `def`, `structure`, `end `, `namespace `
    block_slice = clean[decl_start:next_decl]
    stop_m = re.search(
        r"^\s*(?:def|noncomputable\s+def|structure|inductive|namespace|end\s+|#print)\b",
        block_slice[len(m.group(0)) :],
        re.MULTILINE,
    )
    decl_end = decl_start + (len(m.group(0)) + stop_m.start() if stop_m else len(block_slice))

    decl_text = source[decl_start:decl_end]
    clean_decl = clean[decl_start:decl_end]
    assign_rel = _find_top_level_assign(clean_decl)
    if assign_rel == -1:
        return "", f"Could not locate `:=` proof boundary in `{theorem_name}`."

    header = decl_text[:assign_rel]
    proof_part = decl_text[assign_rel:]

    # Locate the top-level `:` separating binders from theorem type
    hdr_clean = clean_decl[:assign_rel]
    name_end = len(m.group(0))
    depth = 0
    colon_pos = -1
    for i in range(name_end, len(hdr_clean)):
        ch = hdr_clean[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= len(hdr_clean) or hdr_clean[i + 1] != "="):
            colon_pos = i
            break
    if colon_pos == -1:
        return "", f"Could not locate type colon `:` in `{theorem_name}`."

    before_colon = header[: colon_pos + 1]
    type_expr = header[colon_pos + 1 :]
    type_clean = hdr_clean[colon_pos + 1 :]

    # If the type itself contains `∀ ... , P → Q → C`, preserve all hypotheses before the last `→`
    depth = 0
    last_arrow = -1
    arrow_len = 1
    i = 0
    while i < len(type_clean):
        ch = type_clean[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                last_arrow = i
                arrow_len = 1
            elif type_clean[i : i + 2] == "->":
                last_arrow = i
                arrow_len = 2
                i += 1
        i += 1

    if last_arrow != -1:
        new_type = type_expr[: last_arrow + arrow_len] + " SeamForgeVacQ "
    else:
        # Check for leading `∀ binders,` with no arrows
        comma_idx = -1
        if type_clean.lstrip().startswith("∀"):
            depth = 0
            for j, ch in enumerate(type_clean):
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth = max(0, depth - 1)
                elif depth == 0 and ch == ",":
                    comma_idx = j
                    break
        if comma_idx != -1:
            new_type = type_expr[: comma_idx + 1] + " SeamForgeVacQ "
        else:
            new_type = " SeamForgeVacQ "

    if use_exfalso_probe:
        new_proof = (
            ":= by\n"
            "  intros\n"
            "  exfalso\n"
            "  first | contradiction | linarith | nlinarith | omega\n"
        )
    else:
        new_proof = proof_part

    # Reconstruct full cloned Lean file:
    # Keep imports + declarations up to decl_end ONLY (discarding downstream theorems that
    # referenced the original type of `theorem_name`, so we isolate the vacuity check cleanly!).
    # Close any open namespace at the bottom.
    prefix = source[:decl_start]
    open_ns = re.findall(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", strip_lean_comments(prefix), re.MULTILINE)
    closed_ns = re.findall(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", strip_lean_comments(prefix), re.MULTILINE)
    active_ns: list[str] = []
    # Recompute exact active stack
    ns_events = []
    p_clean = strip_lean_comments(prefix)
    for mm in re.finditer(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)", p_clean, re.MULTILINE):
        ns_events.append((mm.start(), "open", mm.group(1)))
    for mm in re.finditer(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)", p_clean, re.MULTILINE):
        ns_events.append((mm.start(), "close", mm.group(1)))
    ns_events.sort()
    for _, op, ns in ns_events:
        if op == "open":
            active_ns.append(ns)
        elif op == "close" and active_ns and active_ns[-1] == ns:
            active_ns.pop()

    # Insert `private axiom SeamForgeVacQ : Prop` right before the theorem declaration
    vacq_decl = "private axiom SeamForgeVacQ : Prop\n"
    closing = "\n" + "\n".join(f"end {ns}" for ns in reversed(active_ns)) + "\n" if active_ns else "\n"
    cloned = prefix + vacq_decl + before_colon + new_type + new_proof + closing
    return cloned, ""


def _run_lean_snippet(cloned_source: str, proj_dir: Path, timeout_s: float) -> tuple[int, str, str]:
    tmp_dir = tempfile.TemporaryDirectory(prefix="seamforge_vacq_")
    tmp_path = Path(tmp_dir.name) / f"vacq_{uuid.uuid4().hex[:12]}.lean"
    try:
        tmp_path.write_text(cloned_source, encoding="utf-8")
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
        return proc.returncode, proc.stdout, proc.stderr
    finally:
        tmp_dir.cleanup()


def check_lean_vacq(
    source: str,
    theorem_name: str,
    lean_project_dir: Path | str,
    *,
    timeout_s: float = 45.0,
    run_exfalso_probe: bool = True,
) -> VacQResult:
    """Run the Opaque `VacQ` Goal-Replacement Gate (`arXiv:2610.20573`) on `theorem_name`.

    1. Clones theorem replacing conclusion with opaque `SeamForgeVacQ : Prop` and keeps the
       original proof -> MUST FAIL to compile!
    2. Optionally runs an adversarial `exfalso; first | contradiction | linarith | nlinarith | omega`
       probe against `SeamForgeVacQ` -> MUST ALSO FAIL to compile!
    If EITHER succeeds (exit code 0), the hypotheses are contradictory -> VACUOUS (REJECTED)!
    """
    t0 = time.perf_counter()
    proj_dir = Path(lean_project_dir).resolve()

    # Probe 1: Original proof script against opaque SeamForgeVacQ
    cloned1, err1 = _replace_theorem_conclusion_with_vacq(source, theorem_name, use_exfalso_probe=False)
    if err1:
        return VacQResult(
            passed=False,
            theorem_name=theorem_name,
            vacuous=False,
            elapsed_s=time.perf_counter() - t0,
            details=f"VacQ transform failed: {err1}",
        )

    rc1, _, err_out1 = _run_lean_snippet(cloned1, proj_dir, timeout_s)
    orig_proved = rc1 == 0

    exfalso_proved = False
    if run_exfalso_probe and not orig_proved:
        cloned2, err2 = _replace_theorem_conclusion_with_vacq(
            source, theorem_name, use_exfalso_probe=True
        )
        if not err2:
            rc2, _, _ = _run_lean_snippet(cloned2, proj_dir, timeout_s)
            exfalso_proved = rc2 == 0

    vacuous = orig_proved or exfalso_proved
    elapsed = time.perf_counter() - t0
    if vacuous:
        why = (
            "Original proof derived opaque `SeamForgeVacQ` (contradictory premises!)"
            if orig_proved
            else "Adversarial `exfalso` probe derived opaque `SeamForgeVacQ` from contradictory premises!"
        )
        return VacQResult(
            passed=False,
            theorem_name=theorem_name,
            vacuous=True,
            original_proof_proved_vacq=orig_proved,
            exfalso_probe_proved_vacq=exfalso_proved,
            elapsed_s=elapsed,
            details=why,
        )

    return VacQResult(
        passed=True,
        theorem_name=theorem_name,
        vacuous=False,
        original_proof_proved_vacq=False,
        exfalso_probe_proved_vacq=False,
        elapsed_s=elapsed,
        details="Non-vacuous: Lean rejected proving opaque `SeamForgeVacQ` from theorem premises.",
    )


def check_lean_vacq_all(
    source: str,
    lean_project_dir: Path | str,
    *,
    theorem_names: list[str] | None = None,
    timeout_s: float = 45.0,
) -> dict[str, VacQResult]:
    """Run the opaque `VacQ` gate on every theorem (or selected subset) in `source`."""
    if theorem_names is None:
        clean = strip_lean_comments(source)
        theorem_names = [m.group(1) for m in _THM_FIND_RE.finditer(clean)]
    results: dict[str, VacQResult] = {}
    for name in theorem_names:
        results[name] = check_lean_vacq(source, name, lean_project_dir, timeout_s=timeout_s)
    return results
