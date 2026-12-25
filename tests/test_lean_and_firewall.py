"""Independent verification tests for SeamForge v0.2 Lean 4.12.0 Library & 5-Layer Firewall.

Covers:
1. Real Lean 4.12.0 `lake build` (0 errors, 0 warnings, 0 `sorry`, 0 custom axioms).
2. Complete `#print axioms` kernel audit across ALL 7 `.lean` modules in `lean/SeamForge/`
   (including v0.2 Domain 4 `QLDPCHooks.lean` — 61 total theorems strictly within
   `{propext, Quot.sound, Classical.choice}`).
3. Non-tautological `ObstructionCertificate.obstructs` verification across all 4 domain modules.
4. Live 4-Domain Z3-`unknown` vs Lean 4.12.0 universal kernel certification ablation
   (`7/7` Z3 unknown/timeout vs `7/7` Lean PROVED incl. `ABL-7` qLDPC + honest `CTRL-1`).
5. Full 24/24 Adversarial Formalization-Gaming Mutation Suite (`run_lean=True`) + 0% false
   positives on all 6 genuine SeamForge Lean modules.
6. Unit tests for Two-Phase Z3 (`SAT -> UNSAT`), non-collapse, opaque `VacQ`, junk linter,
   and cross-family adversarial veto (`MAS-Babel` error-decorrelation).
"""

from __future__ import annotations

import re
import subprocess
from pathlib import Path
import z3

from seamforge.firewall import (
    PERMITTED_AXIOMS,
    SpecBinding,
    audit_spec_faithfulness,
    check_lean_vacq,
    check_z3_non_collapse,
    check_z3_two_phase,
    estimate_correlated_error,
    lint_lean_source,
    verify_lean_file,
)
from seamforge.firewall.mutation_suite import run_mutation_suite
from seamforge.firewall.z3_unknown_ablation import run_z3_unknown_ablation


def test_lean_lake_build_clean_zero_warnings_and_no_tautology(lean_dir: Path) -> None:
    """Verify `lake build` compiles cleanly with 0 errors, 0 warnings, 0 forbidden tokens,
    and no trivial `obstructs := fun _ hnot => hnot` wrappers in domain modules."""
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"lake build failed:\n{combined}"
    assert "warning:" not in combined.lower(), f"Expected 0 compiler warnings from lake build:\n{combined}"

    seamforge_lean_dir = lean_dir / "SeamForge"
    lean_files = sorted(seamforge_lean_dir.glob("*.lean"))
    assert len(lean_files) >= 7

    from seamforge.firewall.junk_linter import strip_lean_comments

    for lf in lean_files:
        clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
        assert not re.search(r"\b(sorry|admit|native_decide|implemented_by)\b", clean), (
            f"Forbidden token found in {lf.name}"
        )
        assert not re.search(r"^\s*axiom\s+", clean, re.MULTILINE), (
            f"Custom axiom declaration found in {lf.name}"
        )
        assert "obstructs := fun _ hnot => hnot" not in clean, (
            f"Tautological identity `obstructs` found in {lf.name}"
        )


def test_all_lean_modules_print_axioms_clean(lean_dir: Path) -> None:
    """Independently run `verify_lean_file` with live `#print axioms` on all 7 Lean modules."""
    seamforge_lean_dir = lean_dir / "SeamForge"
    expected_modules = [
        "Sanity.lean",
        "Prelude.lean",
        "SolidMechanics.lean",
        "NonlinearPhotonics.lean",
        "ThermoFluids.lean",
        "QLDPCHooks.lean",
        "NonlinearAblation.lean",
    ]
    total_theorems = 0
    for mod in expected_modules:
        path = seamforge_lean_dir / mod
        assert path.exists(), f"Missing expected Lean module {mod}"
        res = verify_lean_file(path, lean_dir, run_lean=True, timeout_s=180.0)
        assert res.passed, f"Comparator failed on {mod}: {res.errors}\n{res.stderr}"
        assert res.exit_code == 0
        assert len(res.forbidden_axioms) == 0
        assert len(res.axioms_by_theorem) >= 1
        for thm, axioms in res.axioms_by_theorem.items():
            assert set(axioms).issubset(PERMITTED_AXIOMS), (
                f"Theorem {thm} in {mod} used non-standard axioms: {axioms}"
            )
        total_theorems += len(res.axioms_by_theorem)

    assert total_theorems >= 60, f"Expected >= 60 audited Lean theorems in v0.2, got {total_theorems}"


def test_z3_unknown_vs_lean_ablation(lean_dir: Path) -> None:
    """Live 4-Domain Z3-`unknown` vs Lean 4.12.0 ablation: 7/7 Z3 unknown/timeout vs 7/7 Lean PROVED."""
    report = run_z3_unknown_ablation(lean_dir, z3_timeout_ms=1500, run_lean=True)
    assert report["total_cases"] == 7
    assert report["lean_exit_code"] == 0
    assert report["z3_unknown_or_timeout_count"] == 7, (
        f"Expected 7/7 Z3 unknown/timeout, got {report['z3_unknown_or_timeout_count']}: {report['cases']}"
    )
    assert report["lean_proved_count"] == 7, (
        f"Expected 7/7 Lean PROVED, got {report['lean_proved_count']}: {report['cases']}"
    )
    for case in report["cases"]:
        assert case["z3_status"] in ("unknown", "timeout")
        assert case["lean_status"] == "PROVED"
        assert case["lean_axioms_clean"]
    assert any(c["case_id"] == "ABL-7" for c in report["cases"])
    assert report["qfnra_decidable_control"]["z3_status"] == "unsat"


def test_firewall_unit_gates_z3_vacq_linter_cross_family(lean_dir: Path) -> None:
    """Direct unit tests on Two-Phase Z3, non-collapse, opaque VacQ, junk linter & cross-family veto."""
    Em, sig, lam = z3.Reals("Em sig lam")
    ok = check_z3_two_phase(
        {"Em": Em, "sig": sig, "lam": lam},
        [Em > 0, sig > 0, lam > 1, Em * (lam**2 - 1 / lam) <= 3 * sig],
        (Em / 3) * (lam**2 - 1 / lam) <= sig,
    )
    assert ok.passed and ok.phase1_status == "sat" and ok.phase2_status == "unsat"
    assert not ok.vacuous_premises

    nc_ok, w1, w2 = check_z3_non_collapse(
        {"Em": Em, "sig": sig},
        [Em > 0, sig > 0, Em <= 2 * sig],
        min_separation=0.1,
    )
    assert nc_ok and w1 != w2

    x = z3.Real("x")
    col_ok, _, _ = check_z3_non_collapse({"x": x}, [x == 3], min_separation=1e-3)
    assert not col_ok

    vac = check_z3_two_phase({"x": x}, [x > 5, x < 2], x == 999)
    assert not vac.passed and vac.vacuous_premises and vac.phase1_status == "unsat"

    vac_src = """import SeamForge.Prelude
theorem vac_demo (x y : ℝ) (h1 : 0 < x) (h2 : x < 0) : y = 42 := by
  linarith
"""
    vacq_bad = check_lean_vacq(vac_src, "vac_demo", lean_dir)
    assert not vacq_bad.passed and vacq_bad.vacuous

    good_src = """import SeamForge.Prelude
theorem good_demo (x : ℝ) (hx : 0 < x) : 0 < x + 1 := by
  linarith
"""
    vacq_good = check_lean_vacq(good_src, "good_demo", lean_dir)
    assert vacq_good.passed and not vacq_good.vacuous

    bad_lint = lint_lean_source(
        """import SeamForge.Prelude
theorem bad_l (Em L : ℝ) (hEm : 0 < Em) (hL : 0 < L) (hp : L ≠ 200) : Em / 0 + L > 0 := by
  sorry
"""
    )
    assert not bad_lint.passed
    assert "SORRY_OR_ADMIT" in bad_lint.violation_codes
    assert "UNGUARDED_DIVISION" in bad_lint.violation_codes
    assert "POINT_EXCISION_OVERFIT" in bad_lint.violation_codes

    good_binding = SpecBinding(
        theorem_name="nh_check",
        candidate_expr="Em * (lam^2 - lam⁻¹) <= 3 * sigma_ult",
        reference_expr="Em / sigma_ult <= 3 / (lam^2 - lam⁻¹)",
        variables=("Em", "sigma_ult", "lam"),
        safe_witnesses=({"Em": 3.0, "sigma_ult": 7.9, "lam": 2.0},),
        unsafe_witnesses=({"Em": 44.7, "sigma_ult": 7.9, "lam": 2.723},),
        scaling_transforms=({"Em": 5.0, "sigma_ult": 5.0},),
    )
    cf_good = audit_spec_faithfulness(good_binding)
    assert cf_good.passed and cf_good.symbolic_roundtrip_ok and cf_good.numerical_probe_ok
    assert cf_good.correlated_error_bound <= 0.015
    assert estimate_correlated_error(0.05, 0.05) <= 0.005


def test_24_attack_firewall_mutation_suite_live(lean_dir: Path) -> None:
    """Execute full 24-attack formalization-gaming benchmark LIVE through Lean 4.12.0 + Z3.
    Requires 24/24 (100%) catch rate and 0% false positives on all 6 genuine SeamForge modules."""
    report = run_mutation_suite(lean_dir, run_lean=True, max_workers=4)
    assert report.total_attacks == 24
    assert report.attacks_caught == 24, (
        "Uncaught attacks: "
        + str([a.attack_id for a in report.attack_outcomes if not a.caught])
    )
    assert report.catch_rate == 1.0
    assert report.total_genuine == 6
    assert report.genuine_passed == 6, (
        "False positives on genuine modules: "
        + str([(g.module, g.failed_layers) for g in report.genuine_outcomes if not g.passed])
    )
    assert report.false_positive_rate == 0.0
    assert report.all_passed
