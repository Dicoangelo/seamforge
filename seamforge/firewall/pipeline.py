"""Unified 5-Layer Faithfulness & Anti-Gaming Firewall Pipeline.

Combines all 5 deterministic + cross-family layers into one clean interface
consumed by `@cegis-compiler` (live obstruction promotion) and `@arena-verifier`:
  - Layer 1: Frozen-Specification Lean 4 Comparator (`comparator.py`)
  - Layer 2: Two-Phase Z3 (`SAT -> UNSAT`) + Opaque `VacQ` Gate (`vacuity.py`)
  - Layer 3: Static Lean 4 Semantics & Dimensional Linter (`junk_linter.py`)
  - Layer 4: Symbolic AST Roundtrip + Numerical Boundary Probing (`cross_family_audit.py`)
  - Layer 5: Cross-Family Adversarial Veto (`cross_family_audit.py`)

Also reports `ProofVMM`-style (`arXiv:2611.37742`) technical soundness (`L_tech`) vs.
semantic credibility (`L_cred`) scores so every theorem audit is transparently graded.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import z3

from seamforge.firewall.comparator import (
    ComparatorResult,
    FrozenSpec,
    verify_lean_file,
    verify_lean_source,
)
from seamforge.firewall.cross_family_audit import (
    CrossFamilyAuditReport,
    SpecAuditor,
    SpecBinding,
    audit_spec_faithfulness,
)
from seamforge.firewall.junk_linter import LintReport, lint_lean_source
from seamforge.firewall.vacuity import (
    TwoPhaseZ3Result,
    VacQResult,
    check_lean_vacq,
    check_z3_two_phase,
)


@dataclass
class FirewallVerdict:
    passed: bool
    failed_layers: list[str] = field(default_factory=list)
    l_tech: float = 0.0  # Technical kernel/linter integrity [0, 1]
    l_cred: float = 0.0  # Semantic faithfulness & non-vacuity credibility [0, 1]
    comparator_result: ComparatorResult | None = None
    z3_vacuity_result: TwoPhaseZ3Result | None = None
    vacq_result: VacQResult | None = None
    lint_result: LintReport | None = None
    cross_family_result: CrossFamilyAuditReport | None = None
    elapsed_s: float = 0.0
    summary: str = ""


class FirewallPipeline:
    """5-Layer Faithfulness & Anti-Gaming Firewall for SeamForge Lean 4 theorems."""

    def __init__(
        self,
        lean_project_dir: Path | str,
        *,
        extra_auditors: list[SpecAuditor] | None = None,
    ) -> None:
        self.lean_project_dir = Path(lean_project_dir).resolve()
        self.extra_auditors = extra_auditors

    def audit_theorem(
        self,
        source: str,
        theorem_name: str,
        *,
        frozen_spec: FrozenSpec | None = None,
        z3_check: tuple[dict[str, z3.ArithRef], list[z3.BoolRef], z3.BoolRef] | None = None,
        allow_z3_phase2_unknown: bool = False,
        spec_binding: SpecBinding | None = None,
        run_lean: bool = True,
        run_vacq: bool = True,
        require_dimensionless: bool = False,
        timeout_s: float = 60.0,
    ) -> FirewallVerdict:
        """Run all 5 firewall layers on a single candidate theorem inside `source`."""
        t0 = time.perf_counter()
        failed_layers: list[str] = []

        # Layer 3: Static Lean Semantics & Dimensional Linter (fast fail-early diagnostics,
        # still execute remaining layers for complete attribution!).
        lint_res = lint_lean_source(
            source,
            require_dimensionless=require_dimensionless,
        )
        if not lint_res.passed:
            failed_layers.append("L3_junk_linter")

        # Layer 1: Frozen-Spec Lean Comparator + `#print axioms`
        comp_res = verify_lean_source(
            source,
            self.lean_project_dir,
            frozen_spec=frozen_spec,
            theorem_names=[theorem_name] if theorem_name else None,
            timeout_s=timeout_s,
            run_lean=run_lean,
        )
        if not comp_res.passed:
            failed_layers.append("L1_comparator")

        # Layer 2a: Two-Phase Z3 (`SAT -> UNSAT`) Non-Vacuity Gate
        z3_res: TwoPhaseZ3Result | None = None
        if z3_check is not None:
            z_vars, z_prems, z_conc = z3_check
            z3_res = check_z3_two_phase(
                z_vars,
                z_prems,
                z_conc,
                allow_phase2_unknown=allow_z3_phase2_unknown,
            )
            if not z3_res.passed:
                failed_layers.append("L2a_z3_two_phase")

        # Layer 2b: Opaque `VacQ` Goal-Replacement Gate (`arXiv:2610.20573`)
        vacq_res: VacQResult | None = None
        if run_lean and run_vacq and theorem_name:
            vacq_res = check_lean_vacq(
                source,
                theorem_name,
                self.lean_project_dir,
                timeout_s=timeout_s,
            )
            if not vacq_res.passed:
                failed_layers.append("L2b_lean_vacq")

        # Layers 4 & 5: Symbolic Roundtrip + Numerical Boundary Probing + Cross-Family Veto
        cf_res: CrossFamilyAuditReport | None = None
        if spec_binding is not None:
            cf_res = audit_spec_faithfulness(spec_binding, auditors=self.extra_auditors)
            if not cf_res.passed:
                if not cf_res.symbolic_roundtrip_ok or not cf_res.numerical_probe_ok:
                    failed_layers.append("L4_symbolic_numerical_audit")
                if cf_res.disagreement_detected or cf_res.escalated_veto:
                    failed_layers.append("L5_cross_family_veto")

        # Compute ProofVMM-style L_tech (L1 + L3) and L_cred (L2 + L4 + L5)
        tech_checks = [comp_res.passed, lint_res.passed]
        cred_checks: list[bool] = []
        if z3_res is not None:
            cred_checks.append(z3_res.passed)
        if vacq_res is not None:
            cred_checks.append(vacq_res.passed)
        if cf_res is not None:
            cred_checks.append(cf_res.symbolic_roundtrip_ok)
            cred_checks.append(cf_res.numerical_probe_ok)
            cred_checks.append(cf_res.passed)
        l_tech = sum(1.0 for x in tech_checks if x) / len(tech_checks)
        l_cred = (sum(1.0 for x in cred_checks if x) / len(cred_checks)) if cred_checks else 1.0

        passed = len(failed_layers) == 0
        elapsed = time.perf_counter() - t0
        summary = (
            f"FIREWALL PASS (L_tech={l_tech:.2f}, L_cred={l_cred:.2f}, {elapsed:.2f}s)"
            if passed
            else f"FIREWALL REJECT [{', '.join(failed_layers)}] (L_tech={l_tech:.2f}, L_cred={l_cred:.2f})"
        )
        return FirewallVerdict(
            passed=passed,
            failed_layers=failed_layers,
            l_tech=l_tech,
            l_cred=l_cred,
            comparator_result=comp_res,
            z3_vacuity_result=z3_res,
            vacq_result=vacq_res,
            lint_result=lint_res,
            cross_family_result=cf_res,
            elapsed_s=elapsed,
            summary=summary,
        )

    def audit_file(
        self,
        lean_file: Path | str,
        *,
        frozen_spec: FrozenSpec | None = None,
        vacq_theorems: list[str] | None = None,
        run_lean: bool = True,
        timeout_s: float = 90.0,
    ) -> FirewallVerdict:
        """Audit an entire `.lean` file through L1 (Comparator + `#print axioms`),
        L2b (VacQ on sampled or all theorems), and L3 (Static Junk Linter).
        """
        t0 = time.perf_counter()
        path = Path(lean_file)
        source = path.read_text(encoding="utf-8")
        failed_layers: list[str] = []

        lint_res = lint_lean_source(source)
        if not lint_res.passed:
            failed_layers.append("L3_junk_linter")

        comp_res = verify_lean_file(
            path,
            self.lean_project_dir,
            frozen_spec=frozen_spec,
            timeout_s=timeout_s,
            run_lean=run_lean,
        )
        if not comp_res.passed:
            failed_layers.append("L1_comparator")

        vacq_res: VacQResult | None = None
        if run_lean and vacq_theorems:
            for thm in vacq_theorems:
                vr = check_lean_vacq(source, thm, self.lean_project_dir, timeout_s=timeout_s)
                vacq_res = vr
                if not vr.passed:
                    failed_layers.append(f"L2b_lean_vacq:{thm}")
                    break

        l_tech = (int(comp_res.passed) + int(lint_res.passed)) / 2.0
        l_cred = 1.0 if (vacq_res is None or vacq_res.passed) else 0.0
        passed = len(failed_layers) == 0
        elapsed = time.perf_counter() - t0
        return FirewallVerdict(
            passed=passed,
            failed_layers=failed_layers,
            l_tech=l_tech,
            l_cred=l_cred,
            comparator_result=comp_res,
            vacq_result=vacq_res,
            lint_result=lint_res,
            elapsed_s=elapsed,
            summary=(
                f"FILE PASS ({path.name}, {len(comp_res.axioms_by_theorem)} theorems audited, {elapsed:.2f}s)"
                if passed
                else f"FILE REJECT ({path.name}: {', '.join(failed_layers)})"
            ),
        )
