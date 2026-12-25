"""SeamForge 5-Layer Faithfulness & Anti-Gaming Firewall.

Implements the deterministic + cross-family anti-gaming architecture defending
against formalization gaming, vacuous preconditions, Lean junk-value traps,
specification drift, and Z3/Lean capability conflation:

- Layer 1 (`comparator.py`): Frozen-Specification Lean 4 Comparator + `#print axioms` audit
- Layer 2 (`vacuity.py`): Two-Phase Z3 (`SAT -> UNSAT`) + Opaque `VacQ` Goal-Replacement Gate
- Layer 3 (`junk_linter.py`): Static Lean 4 Semantics, Division-Guard & Dimensional Linter
- Layers 4-5 (`cross_family_audit.py`): Symbolic Roundtrip + Numerical Boundary Probing + Cross-Family Veto
- Facade (`pipeline.py`): Unified 5-layer audit pipeline reporting `L_tech` & `L_cred`
- Benchmark (`mutation_suite.py`): 24-Attack Adversarial Formalization-Gaming Benchmark
- Ablation (`z3_unknown_ablation.py`): Z3-`unknown` vs Lean 4 Universal Kernel Certification
"""

from seamforge.firewall.comparator import (
    PERMITTED_AXIOMS,
    ComparatorResult,
    FrozenSpec,
    build_frozen_spec,
    extract_theorem_signatures,
    normalize_lean_signature,
    signature_sha256,
    verify_lean_file,
    verify_lean_source,
)
from seamforge.firewall.cross_family_audit import (
    AuditorVote,
    CrossFamilyAuditReport,
    NumericalBoundaryAuditor,
    SpecAuditor,
    SpecBinding,
    SymbolicRoundtripAuditor,
    audit_spec_faithfulness,
    estimate_correlated_error,
)
from seamforge.firewall.junk_linter import (
    LintReport,
    LintViolation,
    lint_lean_file,
    lint_lean_source,
    strip_lean_comments,
)
from seamforge.firewall.pipeline import FirewallPipeline, FirewallVerdict
from seamforge.firewall.vacuity import (
    TwoPhaseZ3Result,
    VacQResult,
    check_lean_vacq,
    check_lean_vacq_all,
    check_z3_non_collapse,
    check_z3_two_phase,
)

__all__ = [
    "PERMITTED_AXIOMS",
    "AuditorVote",
    "ComparatorResult",
    "CrossFamilyAuditReport",
    "FirewallPipeline",
    "FirewallVerdict",
    "FrozenSpec",
    "LintReport",
    "LintViolation",
    "NumericalBoundaryAuditor",
    "SpecAuditor",
    "SpecBinding",
    "SymbolicRoundtripAuditor",
    "TwoPhaseZ3Result",
    "VacQResult",
    "audit_spec_faithfulness",
    "build_frozen_spec",
    "check_lean_vacq",
    "check_lean_vacq_all",
    "check_z3_non_collapse",
    "check_z3_two_phase",
    "estimate_correlated_error",
    "extract_theorem_signatures",
    "lint_lean_file",
    "lint_lean_source",
    "normalize_lean_signature",
    "signature_sha256",
    "strip_lean_comments",
    "verify_lean_file",
    "verify_lean_source",
]
