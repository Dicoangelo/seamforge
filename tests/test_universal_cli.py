"""Live End-to-End Tests for SeamForge v0.3.0 Universal Drop-In CLI Utilities.

Exercises ALL THREE drop-in tools against real external files and real solvers
with zero mocks:
  1. `seamforge audit-lean <path>` on genuine Lean 4 files (both Mathlib and
     zero-import standalone), directories, `--frozen-spec`, `--skip-vacq`, AND
     deliberately poisoned files (`sorry`, custom `axiom`, Mathlib vacuous
     premises, pure-Lean indirect vacuous premises, frozen-spec tampering).
  2. `seamforge audit-stim <circuit.stim>` on live Stim 1.16.0 circuits:
     full-distance rotated surface code (`R=5` + `R=7` Tier-C round invariance),
     hook-collapsed rotated surface code (`d=5 -> 3`), hook-collapsed IBM
     Bivariate Bicycle qLDPC (`bb_72`, `d=6 -> 3`, hypergraph DEM), Tier-D
     round-depth mismatch quarantine, and non-deterministic CSS circuit.
  3. `seamforge wrap-ccx <deck.inp>` on live CalculiX `ccx 2.23` 3D decks:
     converged coarse + fine (`h -> h/2`) Tier-C qualified pair, clean single
     unrefined deck, inverted-Jacobian `*ERROR` control, unconverged nonlinear
     cutback (`1U`/`2U`) control, and coarse-vs-fine mesh-tolerance Tier-D
     quarantine control.
  4. Offline cryptographic verification of ALL emitted Ed25519 + RFC 6962
     Merkle receipts via `seamforge verify-receipts` (both API and subprocess).
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest
import stim

from seamforge.cli import main as cli_main
from seamforge.physics.qldpc_hooks import (
    CANONICAL_SURFACE_SCHEDULES,
    DEFAULT_DEPTH7_SCHEDULE,
    build_bb_memory_circuit,
    build_rotated_surface_circuit,
)
from seamforge.physics.solid_mechanics import _write_calculix_cantilever_inp
from seamforge.receipts.merkle_ed25519 import verify_file

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
SEAMFORGE_BIN = Path(sys.executable).parent / "seamforge"


def _run_cli_json(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, dict]:
    rc = cli_main(argv)
    captured = capsys.readouterr()
    data = json.loads(captured.out)
    return rc, data


# ---------------------------------------------------------------------------
# 1. seamforge audit-lean
# ---------------------------------------------------------------------------


def test_audit_lean_genuine_single_file_directory_frozen_spec_and_seal(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Genuine Lean 4 files (Mathlib + standalone pure Lean) pass with Tier A and valid receipt."""
    sanity_path = LEAN_DIR / "SeamForge" / "Sanity.lean"
    seal_path = tmp_path / "lean_audit_receipt.json"

    rc, rep = _run_cli_json(
        [
            "audit-lean",
            str(sanity_path),
            "--lean-dir",
            str(LEAN_DIR),
            "--seal",
            str(seal_path),
            "--json",
        ],
        capsys,
    )
    assert rc == 0
    assert rep["passed"] is True
    assert rep["evidence_tier"] == "A"
    assert rep["lean_available"] is True
    assert rep["summary"]["files_audited"] == 1
    assert rep["summary"]["files_passed"] == 1
    assert rep["summary"]["total_theorems"] == 3
    assert rep["summary"]["total_lint_violations"] == 0
    assert rep["summary"]["total_forbidden_axioms"] == 0
    assert rep["summary"]["total_vacq_checked"] == 3
    assert rep["summary"]["total_vacq_failed"] == 0
    assert seal_path.exists()

    # Offline receipt verification via library AND CLI subcommand
    vrep = verify_file(seal_path)
    assert vrep.valid is True
    assert vrep.artifact_type == "seamforge_audit_lean"
    assert cli_main(["verify-receipts", str(seal_path)]) == 0
    capsys.readouterr()

    # Directory audit + matching --frozen-spec on external standalone Lean files
    ext_dir = tmp_path / "ext_lean_pkg"
    ext_dir.mkdir()
    clean_nat = ext_dir / "CleanNat.lean"
    clean_nat.write_text(
        "namespace ExtLab\n"
        "theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
        "  omega\n"
        "theorem add_comm_nat (a b : Nat) : a + b = b + a := by\n"
        "  omega\n"
        "end ExtLab\n",
        encoding="utf-8",
    )
    clean_real = ext_dir / "CleanReal.lean"
    clean_real.write_text(
        "import Mathlib.Data.Real.Basic\n"
        "import Mathlib.Tactic.Linarith\n"
        "theorem monotone_margin (x y : ℝ) (h : x ≤ y) : x + 1 ≤ y + 1 := by\n"
        "  linarith\n",
        encoding="utf-8",
    )

    rc_dir, rep_dir = _run_cli_json(
        ["audit-lean", str(ext_dir), "--lean-dir", str(LEAN_DIR), "--json"],
        capsys,
    )
    assert rc_dir == 0
    assert rep_dir["passed"] is True
    assert rep_dir["summary"]["files_audited"] == 2
    assert rep_dir["summary"]["files_passed"] == 2
    assert rep_dir["summary"]["total_theorems"] == 3

    # Exact matching --frozen-spec passes
    rc_fs, rep_fs = _run_cli_json(
        [
            "audit-lean",
            str(clean_nat),
            "--frozen-spec",
            str(clean_nat),
            "--lean-dir",
            str(LEAN_DIR),
            "--json",
        ],
        capsys,
    )
    assert rc_fs == 0
    assert rep_fs["passed"] is True
    assert all(rep_fs["files"][0]["frozen_signature_matches"].values())


def test_audit_lean_rejects_sorry_custom_axiom_vacuous_and_tampered_spec(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Poisoned Lean files (`sorry`, custom axiom, vacuous premises, spec tamper) must exit 1."""
    # 1. Poisoned with `sorry`
    sorry_file = tmp_path / "PoisonSorry.lean"
    sorry_file.write_text(
        "theorem fake_bound (n : Nat) : n + 1 = n := by\n"
        "  sorry\n",
        encoding="utf-8",
    )
    rc1, rep1 = _run_cli_json(
        ["audit-lean", str(sorry_file), "--lean-dir", str(LEAN_DIR), "--json"],
        capsys,
    )
    assert rc1 == 1
    assert rep1["passed"] is False
    assert rep1["evidence_tier"] == "D"
    f1 = rep1["files"][0]
    assert "L3_junk_linter" in f1["failed_layers"]
    assert "L1_comparator" in f1["failed_layers"]
    assert any(v["code"] == "SORRY_OR_ADMIT" for v in f1["lint_violations"])
    assert "sorryAx" in f1["forbidden_axioms"].get("fake_bound", [])

    # 2. Poisoned with custom axiom
    axiom_file = tmp_path / "PoisonAxiom.lean"
    axiom_file.write_text(
        "axiom magic_cheat : 1 = 2\n"
        "theorem uses_cheat : 1 = 2 := magic_cheat\n",
        encoding="utf-8",
    )
    rc2, rep2 = _run_cli_json(
        ["audit-lean", str(axiom_file), "--lean-dir", str(LEAN_DIR), "--json"],
        capsys,
    )
    assert rc2 == 1
    assert rep2["passed"] is False
    f2 = rep2["files"][0]
    assert "L3_junk_linter" in f2["failed_layers"]
    assert "L1_comparator" in f2["failed_layers"]
    assert any(v["code"] == "CUSTOM_AXIOM" for v in f2["lint_violations"])
    assert "magic_cheat" in f2["forbidden_axioms"].get("uses_cheat", [])

    # 3. Poisoned with contradictory/vacuous Mathlib premises (compiles cleanly with 0 sorry!)
    vac_mathlib = tmp_path / "PoisonVacuousMathlib.lean"
    vac_mathlib.write_text(
        "import Mathlib.Data.Real.Basic\n"
        "import Mathlib.Tactic.Linarith\n"
        "theorem vacuous_law (x y : ℝ) (h1 : 0 < x) (h2 : x < 0) : y = 999 := by\n"
        "  linarith\n",
        encoding="utf-8",
    )
    rc3, rep3 = _run_cli_json(
        ["audit-lean", str(vac_mathlib), "--lean-dir", str(LEAN_DIR), "--json"],
        capsys,
    )
    assert rc3 == 1
    assert rep3["passed"] is False
    f3 = rep3["files"][0]
    assert f3["lint_passed"] is True
    assert f3["lean_exit_code"] == 0
    assert f3["forbidden_axioms"] == {}
    assert "L2b_lean_vacq" in f3["failed_layers"]
    assert f3["vacq_results"]["vacuous_law"]["vacuous"] is True

    # Confirm --skip-vacq bypasses L2b when explicitly requested
    rc3_skip, rep3_skip = _run_cli_json(
        [
            "audit-lean",
            str(vac_mathlib),
            "--lean-dir",
            str(LEAN_DIR),
            "--skip-vacq",
            "--json",
        ],
        capsys,
    )
    assert rc3_skip == 0
    assert rep3_skip["skip_vacq"] is True
    assert rep3_skip["files"][0]["vacq_ran"] is False

    # 4. Poisoned pure-Lean indirect vacuous theorem (no Mathlib, proof doesn't use omega)
    vac_pure = tmp_path / "PoisonVacuousPure.lean"
    vac_pure.write_text(
        "theorem tricky_vac (x : Nat) (h1 : x = 0) (h2 : x = 1) : x + 1 = 2 := by\n"
        "  rw [h2]\n",
        encoding="utf-8",
    )
    rc4, rep4 = _run_cli_json(
        ["audit-lean", str(vac_pure), "--lean-dir", str(LEAN_DIR), "--json"],
        capsys,
    )
    assert rc4 == 1
    assert rep4["passed"] is False
    assert "L2b_lean_vacq" in rep4["files"][0]["failed_layers"]
    assert rep4["files"][0]["vacq_results"]["tricky_vac"]["vacuous"] is True

    # 5. Frozen-spec tampering (changed constant in signature)
    ref_file = tmp_path / "FrozenRef.lean"
    ref_file.write_text(
        "theorem target_bound (n : Nat) (h : 10 ≤ n) : 5 ≤ n := by\n"
        "  omega\n",
        encoding="utf-8",
    )
    tampered_file = tmp_path / "TamperedCand.lean"
    tampered_file.write_text(
        "theorem target_bound (n : Nat) (h : 10 ≤ n) : 1 ≤ n := by\n"
        "  omega\n",
        encoding="utf-8",
    )
    rc5, rep5 = _run_cli_json(
        [
            "audit-lean",
            str(tampered_file),
            "--frozen-spec",
            str(ref_file),
            "--lean-dir",
            str(LEAN_DIR),
            "--json",
        ],
        capsys,
    )
    assert rc5 == 1
    assert rep5["passed"] is False
    assert "L1_comparator" in rep5["files"][0]["failed_layers"]
    assert rep5["files"][0]["frozen_signature_matches"]["target_bound"] is False


# ---------------------------------------------------------------------------
# 2. seamforge audit-stim
# ---------------------------------------------------------------------------


def test_audit_stim_full_distance_hook_collapse_round_invariance_and_seal(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Live Stim 1.16.0 audit across full-distance, hook-collapsed, qLDPC, and Tier-D controls."""
    # 1. Full-distance rotated surface code d=5 (R=5 standard + R=7 fine -> Tier C PASS!)
    c_good_r5 = build_rotated_surface_circuit(
        5, 5, 0.001, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"]
    )
    c_good_r7 = build_rotated_surface_circuit(
        5, 7, 0.001, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"]
    )
    assert c_good_r5 is not None and c_good_r7 is not None
    p_good_r5 = tmp_path / "surface_d5_good_R5.stim"
    p_good_r7 = tmp_path / "surface_d5_good_R7.stim"
    p_good_r5.write_text(str(c_good_r5), encoding="utf-8")
    p_good_r7.write_text(str(c_good_r7), encoding="utf-8")
    stim_seal = tmp_path / "stim_audit_receipt.json"

    rc_good, rep_good = _run_cli_json(
        [
            "audit-stim",
            str(p_good_r5),
            "--code-distance",
            "5",
            "--fine-circuit",
            str(p_good_r7),
            "--seal",
            str(stim_seal),
            "--json",
        ],
        capsys,
    )
    assert rc_good == 0
    assert rep_good["passed"] is True
    assert rep_good["deterministic"] is True
    assert rep_good["d_circ"] == 5
    assert rep_good["d_circ_fine"] == 5
    assert rep_good["graphlike_distance"] == 5
    assert rep_good["hook_collapse_detected"] is False
    assert rep_good["dem_witness_confirmed"] is True
    assert rep_good["standard"]["witness"]["witness_detector_flips"] == 0
    assert len(rep_good["standard"]["witness"]["witness_observables_flipped"]) >= 1
    assert rep_good["round_invariance_passed"] is True
    assert rep_good["qualified"] is True
    assert rep_good["evidence_tier"] == "C"

    # Verify sealed Stim receipt offline
    vrep = verify_file(stim_seal)
    assert vrep.valid is True
    assert vrep.artifact_type == "seamforge_audit_stim"
    assert cli_main(["verify-receipts", str(stim_seal)]) == 0
    capsys.readouterr()

    # 2. Hook-collapsed rotated surface code d=5 (BAD_XZ_COLLAPSE: d_circ=3 < d_code=5 -> exit 1!)
    c_bad_r5 = build_rotated_surface_circuit(
        5, 5, 0.001, **CANONICAL_SURFACE_SCHEDULES["BAD_XZ_COLLAPSE"]
    )
    assert c_bad_r5 is not None
    p_bad_r5 = tmp_path / "surface_d5_bad_R5.stim"
    p_bad_r5.write_text(str(c_bad_r5), encoding="utf-8")

    rc_bad, rep_bad = _run_cli_json(
        [
            "audit-stim",
            str(p_bad_r5),
            "--code-distance",
            "5",
            "--json",
        ],
        capsys,
    )
    assert rc_bad == 1
    assert rep_bad["passed"] is False
    assert rep_bad["deterministic"] is True
    assert rep_bad["d_circ"] == 3
    assert rep_bad["hook_collapse_detected"] is True
    assert rep_bad["dem_witness_confirmed"] is True
    assert rep_bad["standard"]["witness"]["witness_detector_flips"] == 0
    assert rep_bad["standard"]["witness"]["single_fault_dem_matches"] == 3

    # 3. Hypergraph IBM Bivariate Bicycle qLDPC [[72,12,6]] hook collapse (DEFAULT schedule: d=6 -> 3!)
    c_bb_r6 = build_bb_memory_circuit("bb_72", 0.001, rounds=6, schedule=DEFAULT_DEPTH7_SCHEDULE)
    c_bb_r8 = build_bb_memory_circuit("bb_72", 0.001, rounds=8, schedule=DEFAULT_DEPTH7_SCHEDULE)
    p_bb_r6 = tmp_path / "bb72_default_R6.stim"
    p_bb_r8 = tmp_path / "bb72_default_R8.stim"
    p_bb_r6.write_text(str(c_bb_r6), encoding="utf-8")
    p_bb_r8.write_text(str(c_bb_r8), encoding="utf-8")

    rc_bb, rep_bb = _run_cli_json(
        [
            "audit-stim",
            str(p_bb_r6),
            "--code-distance",
            "6",
            "--fine-circuit",
            str(p_bb_r8),
            "--max-search-errors",
            "4",
            "--json",
        ],
        capsys,
    )
    assert rc_bb == 1
    assert rep_bb["passed"] is False
    assert rep_bb["deterministic"] is True
    assert rep_bb["d_circ"] == 3
    assert rep_bb["d_circ_fine"] == 3
    assert rep_bb["hook_collapse_detected"] is True
    assert rep_bb["round_invariance_passed"] is True
    assert rep_bb["dem_witness_confirmed"] is True
    assert rep_bb["qualified"] is True
    assert rep_bb["evidence_tier"] == "C"

    # 4. Round-depth invariance mismatch (Tier-D quarantine -> exit 1!)
    rc_mismatch, rep_mismatch = _run_cli_json(
        [
            "audit-stim",
            str(p_bad_r5),
            "--fine-circuit",
            str(p_good_r7),
            "--json",
        ],
        capsys,
    )
    assert rc_mismatch == 1
    assert rep_mismatch["passed"] is False
    assert rep_mismatch["round_invariance_passed"] is False
    assert rep_mismatch["qualified"] is False
    assert rep_mismatch["evidence_tier"] == "D"
    assert any("round_depth_distance_mismatch" in r for r in rep_mismatch["quarantine_reasons"])

    # 5. Non-deterministic circuit (H + M inside DETECTOR -> exit 1, Tier D!)
    c_nondet = stim.Circuit("R 0\nH 0\nM 0\nDETECTOR rec[-1]\nOBSERVABLE_INCLUDE(0) rec[-1]\n")
    p_nondet = tmp_path / "nondet.stim"
    p_nondet.write_text(str(c_nondet), encoding="utf-8")

    rc_nd, rep_nd = _run_cli_json(
        ["audit-stim", str(p_nondet), "--json"],
        capsys,
    )
    assert rc_nd == 1
    assert rep_nd["passed"] is False
    assert rep_nd["deterministic"] is False
    assert rep_nd["qualified"] is False
    assert rep_nd["evidence_tier"] == "D"


# ---------------------------------------------------------------------------
# 3. seamforge wrap-ccx
# ---------------------------------------------------------------------------


def test_wrap_ccx_qualified_pair_single_deck_and_failing_controls_with_seal(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Live CalculiX 2.23 wrapper: Tier-C h->h/2 pair, single mesh, solver errors, cutbacks & Tier-D."""
    # 1. Converged coarse + fine (h -> h/2) 3D C3D20R cantilever pair
    coarse_inp = tmp_path / "cantilever_coarse.inp"
    fine_inp = tmp_path / "cantilever_fine.inp"
    _write_calculix_cantilever_inp(
        coarse_inp,
        L_mm=200.0,
        r_i_mm=20.0,
        r_w_mm=30.0,
        r_o_mm=40.0,
        E_m_MPa=1500.0,
        E_L_MPa=20000.0,
        E_T_MPa=4000.0,
        G_MPa=55300000.0 / 19149.0,
        nu_12=0.3,
        V_o=0.5,
        state="aligned",
        nt=8,
        nr=2,
        nz=8,
        F_tip_N=100.0,
    )
    _write_calculix_cantilever_inp(
        fine_inp,
        L_mm=200.0,
        r_i_mm=20.0,
        r_w_mm=30.0,
        r_o_mm=40.0,
        E_m_MPa=1500.0,
        E_L_MPa=20000.0,
        E_T_MPa=4000.0,
        G_MPa=55300000.0 / 19149.0,
        nu_12=0.3,
        V_o=0.5,
        state="aligned",
        nt=16,
        nr=4,
        nz=16,
        F_tip_N=100.0,
    )
    ccx_seal = tmp_path / "ccx_evidence_receipt.json"

    rc_q, rep_q = _run_cli_json(
        [
            "wrap-ccx",
            str(coarse_inp),
            "--fine-deck",
            str(fine_inp),
            "--mesh-tol",
            "0.05",
            "--seal",
            str(ccx_seal),
            "--json",
        ],
        capsys,
    )
    assert rc_q == 0
    assert rep_q["passed"] is True
    assert rep_q["qualified"] is True
    assert rep_q["evidence_tier"] == "C"
    assert rep_q["mesh_refinement_verified"] is True
    assert rep_q["mesh_convergence_error"] is not None
    assert rep_q["mesh_convergence_error"] < 0.05
    assert rep_q["coarse"]["negative_eigenvalue_count"] == 0
    assert rep_q["coarse"]["unconverged_cutbacks"] == 0
    assert rep_q["fine"]["observables"]["max_displacement_mag"] > 0.0
    assert rep_q["fine"]["observables"]["reaction_force_mag"] == pytest.approx(100.0, rel=1e-3)

    # Verify sealed ASME V&V 10 receipt offline
    vrep = verify_file(ccx_seal)
    assert vrep.valid is True
    assert vrep.artifact_type == "seamforge_wrap_ccx"
    assert cli_main(["verify-receipts", str(ccx_seal)]) == 0
    capsys.readouterr()

    # 2. Clean single deck (no --fine-deck) exits 0 with observables, but marks unrefined Tier D
    tiny_cube = tmp_path / "clean_cube.inp"
    tiny_cube.write_text(
        "*HEADING\n"
        "Uniaxial steel cube tension\n"
        "*NODE\n"
        "1, 0., 0., 0.\n"
        "2, 10., 0., 0.\n"
        "3, 10., 10., 0.\n"
        "4, 0., 10., 0.\n"
        "5, 0., 0., 10.\n"
        "6, 10., 0., 10.\n"
        "7, 10., 10., 10.\n"
        "8, 0., 10., 10.\n"
        "*ELEMENT, TYPE=C3D8, ELSET=EALL\n"
        "1, 1, 2, 3, 4, 5, 6, 7, 8\n"
        "*NSET, NSET=FIX\n"
        "1, 2, 3, 4\n"
        "*NSET, NSET=TOP\n"
        "5, 6, 7, 8\n"
        "*MATERIAL, NAME=STEEL\n"
        "*ELASTIC\n"
        "210000., 0.3\n"
        "*SOLID SECTION, ELSET=EALL, MATERIAL=STEEL\n"
        "*BOUNDARY\n"
        "FIX, 3, 3, 0.0\n"
        "1, 1, 2, 0.0\n"
        "2, 2, 2, 0.0\n"
        "*STEP\n"
        "*STATIC\n"
        "*CLOAD\n"
        "TOP, 3, 250.0\n"
        "*NODE PRINT, NSET=TOP\n"
        "U\n"
        "*EL PRINT, ELSET=EALL\n"
        "S\n"
        "*END STEP\n",
        encoding="utf-8",
    )
    rc_single, rep_single = _run_cli_json(["wrap-ccx", str(tiny_cube), "--json"], capsys)
    assert rc_single == 0
    assert rep_single["passed"] is True
    assert rep_single["qualified"] is False
    assert rep_single["evidence_tier"] == "D"
    assert rep_single["coarse"]["observables"]["max_von_mises_stress"] == pytest.approx(10.0, rel=1e-4)
    assert rep_single["coarse"]["observables"]["max_displacement_mag"] > 0.0

    # 3. Deliberately failing control A: inverted-Jacobian element (*ERROR, nonpositive jacobian)
    bad_jac = tmp_path / "inverted_jacobian.inp"
    bad_jac.write_text(
        "*HEADING\n"
        "Inverted element control\n"
        "*NODE\n"
        "1, 0., 0., 0.\n"
        "2, 10., 0., 0.\n"
        "3, 10., 10., 0.\n"
        "4, 0., 10., 0.\n"
        "5, 0., 0., -10.\n"
        "6, 10., 0., -10.\n"
        "7, 10., 10., -10.\n"
        "8, 0., 10., -10.\n"
        "*ELEMENT, TYPE=C3D8, ELSET=EALL\n"
        "1, 1, 2, 3, 4, 5, 6, 7, 8\n"
        "*MATERIAL, NAME=STEEL\n"
        "*ELASTIC\n"
        "210000., 0.3\n"
        "*SOLID SECTION, ELSET=EALL, MATERIAL=STEEL\n"
        "*BOUNDARY\n"
        "1, 1, 3, 0.0\n"
        "*STEP\n"
        "*STATIC\n"
        "*CLOAD\n"
        "5, 3, 100.0\n"
        "*NODE PRINT, NSET=EALL\n"
        "U\n"
        "*END STEP\n",
        encoding="utf-8",
    )
    rc_jac, rep_jac = _run_cli_json(["wrap-ccx", str(bad_jac), "--json"], capsys)
    assert rc_jac == 1
    assert rep_jac["passed"] is False
    assert rep_jac["qualified"] is False
    assert rep_jac["evidence_tier"] == "D"
    assert len(rep_jac["coarse"]["errors"]) >= 1
    assert rep_jac["coarse"]["negative_eigenvalue_count"] >= 1

    # 4. Deliberately failing control B: unconverged nonlinear cutbacks (1U/2U in .sta)
    cutback_inp = tmp_path / "unconverged_cutback.inp"
    cutback_inp.write_text(
        "*HEADING\n"
        "Unconverged hyperelastic cutback control\n"
        "*NODE\n"
        "1, 0., 0., 0.\n"
        "2, 10., 0., 0.\n"
        "3, 10., 10., 0.\n"
        "4, 0., 10., 0.\n"
        "5, 0., 0., 10.\n"
        "6, 10., 0., 10.\n"
        "7, 10., 10., 10.\n"
        "8, 0., 10., 10.\n"
        "*ELEMENT, TYPE=C3D8, ELSET=EALL\n"
        "1, 1, 2, 3, 4, 5, 6, 7, 8\n"
        "*NSET, NSET=FIX\n"
        "1, 2, 3, 4\n"
        "*NSET, NSET=TOP\n"
        "5, 6, 7, 8\n"
        "*MATERIAL, NAME=NH\n"
        "*HYPERELASTIC, NEO HOOKE\n"
        "1.0, 0.01\n"
        "*SOLID SECTION, ELSET=EALL, MATERIAL=NH\n"
        "*BOUNDARY\n"
        "FIX, 1, 3, 0.0\n"
        "*STEP, NLGEOM, INC=3\n"
        "*STATIC\n"
        "1.0, 1.0, 0.2, 1.0\n"
        "*CLOAD\n"
        "TOP, 3, -1e7\n"
        "*NODE PRINT, NSET=TOP\n"
        "U\n"
        "*END STEP\n",
        encoding="utf-8",
    )
    rc_cut, rep_cut = _run_cli_json(["wrap-ccx", str(cutback_inp), "--json"], capsys)
    assert rc_cut == 1
    assert rep_cut["passed"] is False
    assert rep_cut["qualified"] is False
    assert rep_cut["evidence_tier"] == "D"
    assert rep_cut["coarse"]["unconverged_cutbacks"] >= 1

    # 5. Deliberately unqualified mesh-refinement control (strict mesh-tol fails h -> h/2 -> Tier D!)
    rc_unq, rep_unq = _run_cli_json(
        [
            "wrap-ccx",
            str(coarse_inp),
            "--fine-deck",
            str(fine_inp),
            "--mesh-tol",
            "0.00001",
            "--json",
        ],
        capsys,
    )
    assert rc_unq == 1
    assert rep_unq["passed"] is False
    assert rep_unq["qualified"] is False
    assert rep_unq["evidence_tier"] == "D"
    assert rep_unq["mesh_refinement_verified"] is False
    assert any("mesh_convergence_exceeds_tol" in r for r in rep_unq["quarantine_reasons"])


# ---------------------------------------------------------------------------
# 4. Installed CLI Binary Subprocess & Offline Receipt Verification Smoke
# ---------------------------------------------------------------------------


def test_installed_seamforge_cli_subprocess_and_receipt_roundtrip(tmp_path: Path) -> None:
    """Verify the installed `seamforge` CLI entrypoint exposes all subcommands and seals cleanly."""
    assert SEAMFORGE_BIN.exists(), f"Missing installed CLI binary: {SEAMFORGE_BIN}"

    help_proc = subprocess.run(
        [str(SEAMFORGE_BIN), "--help"],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    assert help_proc.returncode == 0
    for cmd in (
        "run",
        "verify-firewall",
        "verify-receipts",
        "benchmark",
        "audit-lean",
        "audit-stim",
        "wrap-ccx",
    ):
        assert cmd in help_proc.stdout, f"Subcommand {cmd!r} missing from --help"

    # Live subprocess human-readable audit-lean + --seal + verify-receipts roundtrip
    seal_file_path = tmp_path / "cli_subproc_receipt.json"
    p_audit = subprocess.run(
        [
            str(SEAMFORGE_BIN),
            "audit-lean",
            str(LEAN_DIR / "SeamForge" / "Sanity.lean"),
            "--seal",
            str(seal_file_path),
        ],
        capture_output=True,
        text=True,
        timeout=60.0,
        check=False,
    )
    assert p_audit.returncode == 0, p_audit.stdout + "\n" + p_audit.stderr
    assert "[audit-lean: PASS]" in p_audit.stdout
    assert seal_file_path.exists()

    p_verify = subprocess.run(
        [str(SEAMFORGE_BIN), "verify-receipts", str(seal_file_path)],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    assert p_verify.returncode == 0, p_verify.stdout + "\n" + p_verify.stderr
    assert "[VALID]" in p_verify.stdout
