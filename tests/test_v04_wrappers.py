"""Live End-to-End Tests for SeamForge v0.4.0 Industrial Wrappers & Biased/Coherent Stim Audits.

Exercises all v0.4.0 additions against real OpenFOAM case layouts, real Abaqus/CalculiX
solver logs, live Stim 1.16.0 circuits (surface codes & IBM BB qLDPC), live Lean 4.12
kernel compilation of auto-emitted theorem witnesses, and offline Ed25519 + RFC 6962
Merkle receipt verification:

  1. `seamforge wrap-openfoam <case_dir> [--fine-case <dir>] [--medium-case <dir>]`:
     - Healthy 2-grid and 3-grid ASME V&V 20 Roache GCI_fine qualification (Tier C PASS)
       with real OpenFOAM dictionaries (`controlDict`, `transportProperties`,
       `physicalProperties`, `blockMeshDict`), `log.checkMesh`, `log.*`, and
       `postProcessing/*.dat`, plus offline Ed25519 receipt verification.
     - Failing/Tier-D quarantine controls: CFL blowup (`Co_max > 1`), continuity error
       blowup + `FOAM FATAL ERROR`, residual convergence stall, coarse-mesh GCI violation,
       3-grid grid divergence (`|R| >= 1`), and unrefined single-case grading.
  2. `seamforge audit-abaqus <sta_or_dat_path> [--fine-path <path>]`:
     - Healthy Abaqus/Standard coarse + fine (`h -> h/2`) pair across `.sta`/`.msg`/`.dat`
       (ASME V&V 10 Tier C PASS) plus offline Ed25519 receipt verification.
     - CalculiX `.sta`/`.dat` compatibility.
     - Failing/Tier-D quarantine controls: increment cutbacks (`1U`/`2U`), negative
       eigenvalues + zero pivot, excessive Severe Discontinuity Iterations (SDI) +
       contact non-convergence, plastic-strain non-convergence, and `h -> h/2` mesh
       refinement delta violation.
  3. Upgraded `seamforge audit-stim`:
     - Live `stim 1.16.0` Z-biased noise (`--noise-model biased --bias-eta 10|100`) on
       rotated surface codes (`d=5`, X-memory and Z-memory) and IBM BB qLDPC (`bb_72`,
       `[[72,12,6]]`), verifying exact `eta = p_Z / p_X`, physical X-vs-Z bias asymmetry,
       `Pi_hook_TO` hook collapse detection, and `R -> R + 2` Tier-C invariance.
     - Live `stim 1.16.0` Pauli-twirled coherent over-rotation
       (`--noise-model coherent-twirl --coherent-theta 0.04` and severe `0.30`) +
       `--noise-model si1000`, verifying exact `p_Z = sin^2(theta/2)`, coherent floor
       degradation detection, `Pi_hook_TO` witness extraction, LIVE Lean 4.12 kernel
       compilation + VacQ audit of the emitted Lean 4 theorem witness snippet, and
       offline Ed25519 receipt verification.
  4. Installed `seamforge` CLI subprocess roundtrip for all 5 drop-in tools.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

import pytest

from seamforge.cli import main as cli_main
from seamforge.physics.qldpc_hooks import (
    BLOCK_DEPTH7_SCHEDULE,
    CANONICAL_SURFACE_SCHEDULES,
    DEFAULT_DEPTH7_SCHEDULE,
    build_bb_memory_circuit,
    build_rotated_surface_circuit,
)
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
# Helpers to write realistic OpenFOAM case trees and Abaqus log sets
# ---------------------------------------------------------------------------


def _write_openfoam_case(
    case_dir: Path,
    *,
    application: str = "pimpleFoam",
    nx: int = 40,
    ny: int = 20,
    nz: int = 1,
    use_physical_props: bool = False,
    nu: float = 1.5e-5,
    delta_t: float = 0.005,
    max_co_dict: float = 1.0,
    co_series: list[tuple[float, float]] | None = None,
    continuity_cum: float = 1.2e-9,
    final_res_ux: float = 2.4e-6,
    final_res_p: float = 4.1e-6,
    stalled: bool = False,
    fatal_error: bool = False,
    completed: bool = True,
    cd_value: float = 1.350,
    dp_value: float = 42.50,
    checkmesh_failed: int = 0,
) -> Path:
    (case_dir / "system").mkdir(parents=True, exist_ok=True)
    (case_dir / "constant").mkdir(parents=True, exist_ok=True)
    (case_dir / "postProcessing" / "forceCoeffs" / "0").mkdir(parents=True, exist_ok=True)

    (case_dir / "system" / "controlDict").write_text(
        "FoamFile\n{\n    version 2.0;\n    format ascii;\n    class dictionary;\n"
        "    location \"system\";\n    object controlDict;\n}\n"
        f"application     {application};\n"
        "startFrom       startTime;\n"
        "startTime       0;\n"
        "stopAt          endTime;\n"
        "endTime         0.04;\n"
        f"deltaT          {delta_t};\n"
        "writeControl    timeStep;\n"
        "writeInterval   10;\n"
        "adjustTimeStep  yes;\n"
        f"maxCo           {max_co_dict};\n",
        encoding="utf-8",
    )

    if use_physical_props:
        (case_dir / "constant" / "physicalProperties").write_text(
            "FoamFile\n{\n    format ascii;\n    class dictionary;\n"
            "    location \"constant\";\n    object physicalProperties;\n}\n"
            "viscosityModel  constant;\n"
            f"nu              {nu};\n",
            encoding="utf-8",
        )
    else:
        (case_dir / "constant" / "transportProperties").write_text(
            "FoamFile\n{\n    version 2.0;\n    format ascii;\n    class dictionary;\n"
            "    location \"constant\";\n    object transportProperties;\n}\n"
            "transportModel  Newtonian;\n"
            f"nu              [0 2 -1 0 0 0 0] {nu};\n",
            encoding="utf-8",
        )

    (case_dir / "system" / "blockMeshDict").write_text(
        "FoamFile\n{\n    version 2.0;\n    format ascii;\n    class dictionary;\n"
        "    object blockMeshDict;\n}\n"
        "blocks\n(\n"
        f"    hex (0 1 2 3 4 5 6 7) ({nx} {ny} {nz}) simpleGrading (1 1 1)\n"
        ");\n"
        "boundary\n(\n"
        "    frontAndBack { type empty; faces (); }\n"
        ");\n",
        encoding="utf-8",
    )

    n_cells = nx * ny * nz
    cm_tail = (
        f"Failed {checkmesh_failed} mesh checks."
        if checkmesh_failed > 0
        else "Mesh OK."
    )
    (case_dir / "log.checkMesh").write_text(
        "Mesh stats\n"
        f"    cells:            {n_cells}\n"
        "Number of geometric (non-empty/wedge) directions (1 1 0)\n"
        f"{cm_tail}\n",
        encoding="utf-8",
    )

    co_vals = co_series or [(0.12, 0.42), (0.14, 0.48), (0.15, 0.51), (0.15, 0.50), (0.14, 0.49), (0.14, 0.48), (0.13, 0.47), (0.13, 0.46)]
    log_lines = [
        f"/* OpenFOAM {application} solver log */",
        "Create time",
        "Create mesh for time = 0",
        "Starting time loop",
    ]
    n_steps = len(co_vals)
    for idx, (co_m, co_x) in enumerate(co_vals, start=1):
        t_val = idx * delta_t
        if stalled:
            r_init_u = 0.032 + 0.0005 * (idx % 2)
            r_fin_u = 0.018
            r_init_p = 0.045
            r_fin_p = 0.025
        else:
            decay = 0.35 ** idx
            r_init_u = max(final_res_ux * 5.0, 0.1 * decay)
            r_fin_u = final_res_ux
            r_init_p = max(final_res_p * 5.0, 0.2 * decay)
            r_fin_p = final_res_p
        log_lines.extend(
            [
                f"Time = {t_val:.4f}",
                f"Courant Number mean: {co_m:.4f} max: {co_x:.4f}",
                f"smoothSolver:  Solving for Ux, Initial residual = {r_init_u:.6e}, Final residual = {r_fin_u:.6e}, No Iterations 4",
                f"GAMG:  Solving for p, Initial residual = {r_init_p:.6e}, Final residual = {r_fin_p:.6e}, No Iterations 6",
                f"time step continuity errors : sum local = {abs(continuity_cum) * 0.5:.6e}, global = {continuity_cum * 0.25:.6e}, cumulative = {continuity_cum:.6e}",
                f"pressureDrop = {dp_value:.6f}",
            ]
        )

    if fatal_error:
        log_lines.append("--> FOAM FATAL ERROR: Floating point exception in GAMG smoother")
    if completed:
        log_lines.append("End")

    (case_dir / f"log.{application}").write_text("\n".join(log_lines) + "\n", encoding="utf-8")

    (case_dir / "postProcessing" / "forceCoeffs" / "0" / "coefficient.dat").write_text(
        "# Force coefficients\n"
        "# Time          Cd            Cl            CmPitch\n"
        f"0.0100          {cd_value * 1.02:.6f}    0.012000      0.001000\n"
        f"{n_steps * delta_t:.4f}          {cd_value:.6f}    0.011500      0.000950\n",
        encoding="utf-8",
    )
    return case_dir


def _write_abaqus_job(
    base_dir: Path,
    stem: str,
    *,
    u3_max: float = -0.2410,
    mises_max: float = 142.50,
    peeq_max: float = 0.0042,
    rf3_total: float = 1000.0,
    cutbacks: int = 0,
    sdi_per_inc: int = 0,
    neg_eigs: int = 0,
    zero_pivot: bool = False,
    plasticity_fail: bool = False,
    contact_fail: bool = False,
    aborted: bool = False,
) -> Path:
    base_dir.mkdir(parents=True, exist_ok=True)
    sta_path = base_dir / f"{stem}.sta"
    msg_path = base_dir / f"{stem}.msg"
    dat_path = base_dir / f"{stem}.dat"

    sta_lines = [
        "Abaqus/Standard 2024                                  DATE 25-Dec-2026 TIME 06:15:00",
        "SUMMARY OF JOB INFORMATION:",
        " MONITOR NODE: 101  DOF: 3",
        " STEP  INC ATT SEVERE EQUIL TOTAL  TOTAL      STEP       INC OF       DOF    IF",
        "               DISCON ITERS ITERS  TIME/FREQ  TIME/FREQ  TIME/FREQ    MONITOR RIKS",
        f"   1     1   1     {sdi_per_inc:<2d}     2     {2 + sdi_per_inc:<2d}  0.250      0.250      0.2500       {u3_max * 0.25:.4E}",
    ]
    for c_idx in range(cutbacks):
        sta_lines.append(
            f"   1     2   {c_idx + 1}U    {sdi_per_inc:<2d}     8     {8 + sdi_per_inc:<2d}  0.250      0.250      0.2500       {u3_max * 0.25:.4E}"
        )
    if not aborted:
        sta_lines.append(
            f"   1     2   {cutbacks + 1}     {sdi_per_inc:<2d}     3     {3 + sdi_per_inc:<2d}  1.000      1.000      0.7500       {u3_max:.4E}"
        )
        sta_lines.append(" THE ANALYSIS HAS COMPLETED SUCCESSFULLY")
    else:
        sta_lines.append(" THE ANALYSIS HAS NOT BEEN COMPLETED")
    sta_path.write_text("\n".join(sta_lines) + "\n", encoding="utf-8")

    msg_lines = [
        "Abaqus/Standard 2024",
        "STEP 1 INCREMENT 1 STEP TIME 0.00",
    ]
    if neg_eigs > 0:
        msg_lines.append(f" ***WARNING: THE SYSTEM MATRIX HAS {neg_eigs} NEGATIVE EIGENVALUES.")
    if zero_pivot:
        msg_lines.append(" ***WARNING: SOLVER PROBLEM. ZERO PIVOT WHEN PROCESSING NODE 42 D.O.F. 3")
    if plasticity_fail:
        msg_lines.append(
            " ***WARNING: THE STRAIN INCREMENT HAS EXCEEDED FIFTY TIMES THE STRAIN TO CAUSE FIRST YIELD AT 6 POINTS"
        )
        msg_lines.append(" ***ERROR: PLASTICITY ALGORITHM DID NOT CONVERGE AT ELEMENT 19")
    if contact_fail:
        msg_lines.append(" SEVERE DISCONTINUITY ITERATION 1 ENDS")
        msg_lines.append(" ***WARNING: FORCE EQUILIBRIUM NOT ACHIEVED WITHIN TOLERANCE")
    if aborted:
        msg_lines.append(" ***ERROR: TOO MANY ATTEMPTS MADE FOR THIS INCREMENT")
        msg_lines.append(" THE ANALYSIS HAS NOT BEEN COMPLETED")
    else:
        msg_lines.append(" THE ANALYSIS HAS COMPLETED SUCCESSFULLY")
    msg_path.write_text("\n".join(msg_lines) + "\n", encoding="utf-8")

    dat_lines = [
        "Abaqus/Standard 2024",
        "   THE FOLLOWING TABLE IS PRINTED FOR ALL NODES",
        "    NODE FOOT-   U1          U2          U3",
        "           NOTE",
        "       1        0.0000E+00  0.0000E+00  0.0000E+00",
        f"     101       -1.2000E-03  4.0000E-04  {u3_max:.4E}",
        f" MAXIMUM       -1.2000E-03  4.0000E-04  {u3_max:.4E}",
        "",
        "   THE FOLLOWING TABLE IS PRINTED AT THE INTEGRATION POINTS FOR ELEMENT TYPE C3D20R",
        "    ELEMENT  PT FOOT-   MISES       S11         S22         S33         PEEQ",
        "                NOTE",
        f"        1     1        {mises_max:.4E}  {mises_max * 1.02:.4E}  1.1000E+01  4.0000E+00  {peeq_max:.4E}",
        f" MAXIMUM               {mises_max:.4E}  {mises_max * 1.02:.4E}  1.1000E+01  4.0000E+00  {peeq_max:.4E}",
        "",
        "   THE FOLLOWING TABLE IS PRINTED FOR ALL NODES",
        "    NODE FOOT-   RF1         RF2         RF3",
        "           NOTE",
        f" TOTAL          0.0000E+00  0.0000E+00  {rf3_total:.4E}",
        " THE ANALYSIS HAS COMPLETED SUCCESSFULLY" if not aborted else " THE ANALYSIS HAS NOT BEEN COMPLETED",
    ]
    dat_path.write_text("\n".join(dat_lines) + "\n", encoding="utf-8")
    return sta_path


# ---------------------------------------------------------------------------
# 1. seamforge wrap-openfoam
# ---------------------------------------------------------------------------


def test_wrap_openfoam_healthy_2grid_3grid_gci_and_ed25519_receipt(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Healthy 2-grid and 3-grid OpenFOAM cases achieve ASME V&V 20 Tier C and valid Ed25519 receipts."""
    # Exact 2nd-order converging sequence: f(h) = f_exact + C * h^2
    # Coarse h=4: Cd = 1.380, Medium h=2: Cd = 1.3575, Fine h=1: Cd = 1.351875 (exact=1.350)
    coarse_dir = _write_openfoam_case(
        tmp_path / "of_coarse",
        nx=40,
        ny=20,
        nz=1,
        use_physical_props=False,
        cd_value=1.3800,
        dp_value=42.80,
    )
    medium_dir = _write_openfoam_case(
        tmp_path / "of_medium",
        nx=80,
        ny=40,
        nz=1,
        use_physical_props=True,
        cd_value=1.3575,
        dp_value=42.20,
    )
    fine_dir = _write_openfoam_case(
        tmp_path / "of_fine",
        nx=160,
        ny=80,
        nz=1,
        use_physical_props=True,
        cd_value=1.351875,
        dp_value=42.05,
    )

    # 1. 2-grid study (coarse -> medium, r = 2.0 auto-detected from 2D blockMeshDict / checkMesh)
    seal_2g = tmp_path / "openfoam_2grid_receipt.json"
    rc2, rep2 = _run_cli_json(
        [
            "wrap-openfoam",
            str(coarse_dir),
            "--fine-case",
            str(medium_dir),
            "--gci-tol",
            "0.05",
            "--seal",
            str(seal_2g),
            "--json",
        ],
        capsys,
    )
    assert rc2 == 0
    assert rep2["passed"] is True
    assert rep2["qualified"] is True
    assert rep2["evidence_tier"] == "C"
    assert rep2["standard"] == "ASME V&V 20"
    assert rep2["qualification_status"] == "TIER_C_ASME_VV20_QUALIFIED"
    assert rep2["monotonic_convergence"] is True
    assert rep2["roache_gci"]["refinement_ratio_r"] == pytest.approx(2.0, rel=1e-4)
    # Exact 2-grid Roache GCI_fine for Cd: Fs=3.0, eps21=|1.3575-1.38|/1.3575, denom=2^2-1=3 => GCI = eps21
    expected_gci_cd = 3.0 * (abs(1.3575 - 1.3800) / 1.3575) / (2.0**2 - 1.0)
    assert rep2["roache_gci"]["gci_per_metric"]["Cd"] == pytest.approx(expected_gci_cd, rel=1e-4)
    assert rep2["roache_gci"]["richardson_extrapolated"]["Cd"] == pytest.approx(1.350, rel=1e-4)
    assert rep2["gci_fine"] < 0.05

    vrep = verify_file(seal_2g)
    assert vrep.valid is True
    assert vrep.artifact_type == "seamforge_wrap_openfoam"
    assert cli_main(["verify-receipts", str(seal_2g)]) == 0
    capsys.readouterr()

    # 2. 3-grid study (coarse -> medium -> fine, observed order p_obs = 2.0 exactly!)
    seal_3g = tmp_path / "openfoam_3grid_receipt.json"
    rc3, rep3 = _run_cli_json(
        [
            "wrap-openfoam",
            str(coarse_dir),
            "--medium-case",
            str(medium_dir),
            "--fine-case",
            str(fine_dir),
            "--gci-tol",
            "0.05",
            "--seal",
            str(seal_3g),
            "--json",
        ],
        capsys,
    )
    assert rc3 == 0
    assert rep3["qualified"] is True
    assert rep3["evidence_tier"] == "C"
    assert rep3["convergence_regime"] == "monotonic_3grid"
    assert rep3["monotonic_convergence"] is True
    assert rep3["roache_gci"]["safety_factor_Fs"] == 1.25
    assert rep3["roache_gci"]["observed_orders"]["Cd"] == pytest.approx(2.0, rel=1e-3)
    assert rep3["roache_gci"]["monotonicity_ratios"]["Cd"] == pytest.approx(0.25, rel=1e-3)
    assert rep3["roache_gci"]["asymptotic_range_ratios"]["Cd"] == pytest.approx(1.0, rel=1e-2)
    assert rep3["roache_gci"]["richardson_extrapolated"]["Cd"] == pytest.approx(1.350, rel=1e-4)
    assert verify_file(seal_3g).valid is True


def test_wrap_openfoam_quarantines_cfl_blowup_stall_continuity_and_coarse_gci(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """CFL blowup, continuity divergence, residual stall, and high GCI must quarantine Tier D."""
    # 1. CFL blowup (Co_max = 12.4 > 1.0)
    cfl_dir = _write_openfoam_case(
        tmp_path / "of_cfl_blowup",
        co_series=[(0.4, 0.9), (1.2, 4.5), (3.1, 12.4)],
    )
    cfl_seal = tmp_path / "of_cfl_quarantine.json"
    rc_cfl, rep_cfl = _run_cli_json(
        ["wrap-openfoam", str(cfl_dir), "--seal", str(cfl_seal), "--json"],
        capsys,
    )
    assert rc_cfl == 1
    assert rep_cfl["passed"] is False
    assert rep_cfl["qualified"] is False
    assert rep_cfl["evidence_tier"] == "D"
    assert rep_cfl["coarse"]["courant"]["co_max_peak"] == pytest.approx(12.4)
    assert any("courant_exceeds_limit" in r for r in rep_cfl["quarantine_reasons"])
    assert verify_file(cfl_seal).valid is True

    # 2. Continuity blowup + FOAM FATAL ERROR
    cont_dir = _write_openfoam_case(
        tmp_path / "of_cont_fatal",
        continuity_cum=0.085,
        fatal_error=True,
        completed=False,
    )
    rc_cont, rep_cont = _run_cli_json(["wrap-openfoam", str(cont_dir), "--json"], capsys)
    assert rc_cont == 1
    assert rep_cont["evidence_tier"] == "D"
    assert any("openfoam_fatal_errors" in r for r in rep_cont["quarantine_reasons"])
    assert any("cumulative_continuity_exceeds_limit" in r for r in rep_cont["quarantine_reasons"])

    # 3. Residual convergence stall (stuck flat at ~0.032 / 0.018)
    stall_dir = _write_openfoam_case(tmp_path / "of_stalled", stalled=True)
    rc_st, rep_st = _run_cli_json(["wrap-openfoam", str(stall_dir), "--json"], capsys)
    assert rc_st == 1
    assert rep_st["evidence_tier"] == "D"
    assert any("residual_convergence_stall" in r for r in rep_st["quarantine_reasons"])
    assert "Ux" in rep_st["coarse"]["residuals"]["stalled_fields"]

    # 4. Coarse-mesh GCI violation (f_coarse=1.80 vs f_fine=1.35 -> GCI_fine ~ 33% >= 5%)
    coarse_bad = _write_openfoam_case(tmp_path / "of_coarse_bad", nx=20, ny=10, nz=1, cd_value=1.80, dp_value=55.0)
    fine_ok = _write_openfoam_case(tmp_path / "of_fine_ok", nx=40, ny=20, nz=1, cd_value=1.35, dp_value=42.0)
    rc_gci, rep_gci = _run_cli_json(
        [
            "wrap-openfoam",
            str(coarse_bad),
            "--fine-case",
            str(fine_ok),
            "--gci-tol",
            "0.05",
            "--json",
        ],
        capsys,
    )
    assert rc_gci == 1
    assert rep_gci["passed"] is False
    assert rep_gci["qualified"] is False
    assert rep_gci["evidence_tier"] == "D"
    assert rep_gci["gci_fine"] > 0.25
    assert any("gci_fine_exceeds_tol" in r for r in rep_gci["quarantine_reasons"])

    # 5. 3-grid divergent OpenFOAM study (|R| >= 1) -> Tier D Quarantine
    div_c = _write_openfoam_case(tmp_path / "of_div_c", nx=20, ny=10, nz=1, cd_value=1.30, dp_value=40.0)
    div_m = _write_openfoam_case(tmp_path / "of_div_m", nx=40, ny=20, nz=1, cd_value=1.35, dp_value=41.0)
    div_f = _write_openfoam_case(tmp_path / "of_div_f", nx=80, ny=40, nz=1, cd_value=1.48, dp_value=45.0)
    rc_div, rep_div = _run_cli_json(
        [
            "wrap-openfoam",
            str(div_c),
            "--medium-case",
            str(div_m),
            "--fine-case",
            str(div_f),
            "--json",
        ],
        capsys,
    )
    assert rc_div == 1
    assert rep_div["qualified"] is False
    assert rep_div["evidence_tier"] == "D"
    assert rep_div["convergence_regime"] == "divergent_3grid"
    assert any("asme_vv20_grid_divergence" in r for r in rep_div["quarantine_reasons"])

    # 6. Clean single case (no --fine-case) exits 0 but remains unrefined Tier D
    rc_single, rep_single = _run_cli_json(["wrap-openfoam", str(fine_ok), "--json"], capsys)
    assert rc_single == 0
    assert rep_single["passed"] is True
    assert rep_single["qualified"] is False
    assert rep_single["evidence_tier"] == "D"
    assert rep_single["qualification_status"] == "CONVERGED_UNREFINED_SINGLE_CASE"


# ---------------------------------------------------------------------------
# 2. seamforge audit-abaqus
# ---------------------------------------------------------------------------


def test_audit_abaqus_healthy_pair_quarantines_and_ed25519_receipt(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Healthy Abaqus h->h/2 pair qualifies Tier C; cutbacks, negative eigenvalues, SDI, plasticity quarantine Tier D."""
    # 1. Healthy coarse + fine Abaqus job pair (h -> h/2 delta < 2%)
    coarse_sta = _write_abaqus_job(
        tmp_path / "abq_coarse",
        "bracket",
        u3_max=-0.2410,
        mises_max=142.50,
        peeq_max=0.00415,
        rf3_total=1000.0,
    )
    fine_sta = _write_abaqus_job(
        tmp_path / "abq_fine",
        "bracket",
        u3_max=-0.2435,
        mises_max=144.20,
        peeq_max=0.00422,
        rf3_total=1000.0,
    )
    abq_seal = tmp_path / "abaqus_qualified_receipt.json"
    rc_ok, rep_ok = _run_cli_json(
        [
            "audit-abaqus",
            str(coarse_sta),
            "--fine-path",
            str(fine_sta),
            "--mesh-tol",
            "0.05",
            "--seal",
            str(abq_seal),
            "--json",
        ],
        capsys,
    )
    assert rc_ok == 0
    assert rep_ok["passed"] is True
    assert rep_ok["qualified"] is True
    assert rep_ok["evidence_tier"] == "C"
    assert rep_ok["standard"] == "ASME V&V 10"
    assert rep_ok["mesh_refinement_verified"] is True
    assert rep_ok["mesh_refinement_delta"] < 0.05
    assert rep_ok["coarse"]["unconverged_cutbacks"] == 0
    assert rep_ok["coarse"]["negative_eigenvalue_count"] == 0
    assert rep_ok["fine"]["observables"]["max_von_mises_stress"] == pytest.approx(144.20)
    assert rep_ok["fine"]["observables"]["max_peeq"] == pytest.approx(0.00422)

    vrep = verify_file(abq_seal)
    assert vrep.valid is True
    assert vrep.artifact_type == "seamforge_audit_abaqus"
    assert cli_main(["verify-receipts", str(abq_seal)]) == 0
    capsys.readouterr()

    # 2. Cutbacks (1U/2U) + Negative Eigenvalues + Zero Pivot -> Tier D Quarantine
    bad_sta = _write_abaqus_job(
        tmp_path / "abq_bad_buckling",
        "buckling",
        cutbacks=2,
        neg_eigs=4,
        zero_pivot=True,
        aborted=True,
    )
    bad_seal = tmp_path / "abaqus_quarantine_receipt.json"
    rc_bad, rep_bad = _run_cli_json(
        ["audit-abaqus", str(bad_sta), "--seal", str(bad_seal), "--json"],
        capsys,
    )
    assert rc_bad == 1
    assert rep_bad["passed"] is False
    assert rep_bad["qualified"] is False
    assert rep_bad["evidence_tier"] == "D"
    assert rep_bad["coarse"]["unconverged_cutbacks"] >= 2
    assert rep_bad["coarse"]["negative_eigenvalue_count"] == 4
    assert rep_bad["coarse"]["numerical_singularity_count"] >= 1
    assert rep_bad["coarse"]["analysis_aborted"] is True
    assert verify_file(bad_seal).valid is True

    # 3. Excessive SDI + Contact & Plastic-Strain Non-Convergence -> Tier D Quarantine
    plast_sta = _write_abaqus_job(
        tmp_path / "abq_plast_contact",
        "contact_plast",
        sdi_per_inc=14,
        plasticity_fail=True,
        contact_fail=True,
    )
    rc_pc, rep_pc = _run_cli_json(["audit-abaqus", str(plast_sta), "--json"], capsys)
    assert rc_pc == 1
    assert rep_pc["evidence_tier"] == "D"
    assert rep_pc["coarse"]["max_sdi_per_increment"] == 14
    assert rep_pc["coarse"]["plasticity_nonconvergence_count"] >= 2
    assert rep_pc["coarse"]["contact_nonconvergence_count"] >= 1
    assert any("excessive_severe_discontinuity_iters" in r for r in rep_pc["quarantine_reasons"])
    assert any("plastic_strain_nonconvergence" in r for r in rep_pc["quarantine_reasons"])
    assert any("contact_nonconvergence" in r for r in rep_pc["quarantine_reasons"])

    # 4. Mesh-refinement delta exceeds tolerance -> Tier D Quarantine
    coarse_far = _write_abaqus_job(
        tmp_path / "abq_far_coarse",
        "bracket",
        u3_max=-0.1800,
        mises_max=110.0,
    )
    rc_far, rep_far = _run_cli_json(
        [
            "audit-abaqus",
            str(coarse_far),
            "--fine-path",
            str(fine_sta),
            "--mesh-tol",
            "0.05",
            "--json",
        ],
        capsys,
    )
    assert rc_far == 1
    assert rep_far["qualified"] is False
    assert rep_far["evidence_tier"] == "D"
    assert rep_far["mesh_refinement_delta"] > 0.20
    assert any("mesh_refinement_delta_exceeds_tol" in r for r in rep_far["quarantine_reasons"])

    # 5. CalculiX .sta/.dat compatibility check (7-column CalculiX .sta + CalculiX .dat)
    ccx_dir = tmp_path / "ccx_compat"
    ccx_dir.mkdir()
    ccx_sta = ccx_dir / "beam.sta"
    ccx_dat = ccx_dir / "beam.dat"
    ccx_sta.write_text(
        "SUMMARY OF JOB INFORMATION\n"
        "  STEP      INC     ATT  IRRS        TOTAL TIME     STEP TIME        INC TIME\n"
        "     1        1       1     1      0.100000E+01   0.100000E+01   0.100000E+01\n",
        encoding="utf-8",
    )
    ccx_dat.write_text(
        " displacements (vx,vy,vz) for set TIP and time  0.1000000E+01\n"
        "        10  0.000000E+00  0.000000E+00 -1.250000E-01\n"
        " stresses (elem, integ.pnt.,sxx,syy,szz,sxy,sxz,syz) for set EALL and time  0.1000000E+01\n"
        "         1   1  1.000000E+02  0.000000E+00  0.000000E+00  0.000000E+00  0.000000E+00  0.000000E+00\n",
        encoding="utf-8",
    )
    rc_ccx, rep_ccx = _run_cli_json(["audit-abaqus", str(ccx_sta), "--json"], capsys)
    assert rc_ccx == 0
    assert rep_ccx["passed"] is True
    assert rep_ccx["coarse"]["sta"]["format"] == "calculix"
    assert rep_ccx["coarse"]["observables"]["max_displacement_mag"] == pytest.approx(0.125)
    assert rep_ccx["coarse"]["observables"]["max_von_mises_stress"] == pytest.approx(100.0)


# ---------------------------------------------------------------------------
# 3. Upgraded seamforge audit-stim (Biased-Noise & Coherent Over-Rotation)
# ---------------------------------------------------------------------------


def test_audit_stim_biased_noise_surface_and_bb_qldpc(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Real Stim 1.16.0 biased-noise (eta=10, 100) audits on surface codes & IBM BB qLDPC."""
    # Rotated surface d=5 X-memory (Z-error sensitive) vs Z-memory (X-error sensitive)
    c_surf_x_cert_r5 = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"], basis="X"
    )
    c_surf_x_cert_r7 = build_rotated_surface_circuit(
        5, 7, 0.0, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"], basis="X"
    )
    c_surf_z_cert_r5 = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"], basis="Z"
    )
    c_surf_x_bad_z = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["BAD_Z_COLLAPSE"], basis="X"
    )
    assert c_surf_x_cert_r5 and c_surf_x_cert_r7 and c_surf_z_cert_r5 and c_surf_x_bad_z

    p_x_cert_r5 = tmp_path / "surf_d5_X_cert_R5.stim"
    p_x_cert_r7 = tmp_path / "surf_d5_X_cert_R7.stim"
    p_z_cert_r5 = tmp_path / "surf_d5_Z_cert_R5.stim"
    p_x_bad_z = tmp_path / "surf_d5_X_badZ_R5.stim"
    p_x_cert_r5.write_text(str(c_surf_x_cert_r5), encoding="utf-8")
    p_x_cert_r7.write_text(str(c_surf_x_cert_r7), encoding="utf-8")
    p_z_cert_r5.write_text(str(c_surf_z_cert_r5), encoding="utf-8")
    p_x_bad_z.write_text(str(c_surf_x_bad_z), encoding="utf-8")

    # 1. Hook-free X-memory d=5 under biased noise eta=100 (with R->R+2 Tier C gate)
    biased_seal = tmp_path / "stim_biased_cert_receipt.json"
    rc_xc, rep_xc = _run_cli_json(
        [
            "audit-stim",
            str(p_x_cert_r5),
            "--fine-circuit",
            str(p_x_cert_r7),
            "--code-distance",
            "5",
            "--noise-model",
            "biased",
            "--bias-eta",
            "100",
            "--seal",
            str(biased_seal),
            "--json",
        ],
        capsys,
    )
    assert rc_xc == 0
    assert rep_xc["passed"] is True
    assert rep_xc["evidence_tier"] == "C"
    assert rep_xc["noise_model"] == "biased"
    assert rep_xc["noise_params"]["eta_effective"] == pytest.approx(100.0, rel=1e-4)
    assert rep_xc["d_circ"] == 5
    assert rep_xc["d_circ_fine"] == 5
    assert rep_xc["pi_hook_to_triggered"] is False
    # Z-bias amplifies X-memory Z-error witness probability vs uniform depolarizing
    assert rep_xc["witness_amplification_ratio"] > 1.0
    assert verify_file(biased_seal).valid is True

    # 2. Hook-free Z-memory d=5 under biased noise eta=100 suppresses X-error witness vs uniform!
    rc_zc, rep_zc = _run_cli_json(
        [
            "audit-stim",
            str(p_z_cert_r5),
            "--code-distance",
            "5",
            "--noise-model",
            "biased",
            "--bias-eta",
            "100",
            "--json",
        ],
        capsys,
    )
    assert rc_zc == 0
    assert rep_zc["d_circ"] == 5
    assert rep_zc["witness_amplification_ratio"] < 1.0

    # 3. Z-hook-collapsing X-memory d=5 under biased noise eta=100 triggers Pi_hook_TO collapse!
    rc_xb, rep_xb = _run_cli_json(
        [
            "audit-stim",
            str(p_x_bad_z),
            "--code-distance",
            "5",
            "--noise-model",
            "biased",
            "--bias-eta",
            "100",
            "--json",
        ],
        capsys,
    )
    assert rc_xb == 1
    assert rep_xb["passed"] is False
    assert rep_xb["d_circ"] == 3
    assert rep_xb["hook_collapse_detected"] is True
    assert rep_xb["pi_hook_to_triggered"] is True
    assert rep_xb["pi_hook_to_value"] == pytest.approx(0.4, rel=1e-5)
    assert rep_xb["dem_witness_confirmed"] is True

    # 4. IBM BB qLDPC [[72,12,6]] DEFAULT (hook collapse d=6->3) vs BLOCK_CERTIFIED (d=6) under eta=100
    c_bb_bad = build_bb_memory_circuit("bb_72", 0.0, rounds=6, schedule=DEFAULT_DEPTH7_SCHEDULE)
    c_bb_good = build_bb_memory_circuit("bb_72", 0.0, rounds=6, schedule=BLOCK_DEPTH7_SCHEDULE)
    p_bb_bad = tmp_path / "bb72_default_noiseless.stim"
    p_bb_good = tmp_path / "bb72_block_noiseless.stim"
    p_bb_bad.write_text(str(c_bb_bad), encoding="utf-8")
    p_bb_good.write_text(str(c_bb_good), encoding="utf-8")

    rc_bbb, rep_bbb = _run_cli_json(
        [
            "audit-stim",
            str(p_bb_bad),
            "--code-distance",
            "6",
            "--noise-model",
            "biased",
            "--bias-eta",
            "100",
            "--json",
        ],
        capsys,
    )
    assert rc_bbb == 1
    assert rep_bbb["d_circ"] == 3
    assert rep_bbb["pi_hook_to_triggered"] is True
    assert rep_bbb["pi_hook_to_value"] == pytest.approx(0.5, rel=1e-5)
    assert rep_bbb["dem_witness_confirmed"] is True

    rc_bbg, rep_bbg = _run_cli_json(
        [
            "audit-stim",
            str(p_bb_good),
            "--code-distance",
            "6",
            "--noise-model",
            "biased",
            "--bias-eta",
            "10",
            "--json",
        ],
        capsys,
    )
    assert rc_bbg == 0
    assert rep_bbg["d_circ"] == 6
    assert rep_bbg["pi_hook_to_triggered"] is False
    assert rep_bbg["noise_params"]["eta_effective"] == pytest.approx(10.0, rel=1e-4)


def test_audit_stim_coherent_twirl_si1000_lean4_witness_and_seal(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Pauli-twirled coherent Z-over-rotation (theta=0.04 & 0.30) + SI1000 + live Lean 4.12 witness check."""
    c_surf_x_cert = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"], basis="X"
    )
    c_surf_x_bad = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["BAD_Z_COLLAPSE"], basis="X"
    )
    c_bb_bad = build_bb_memory_circuit("bb_72", 0.0, rounds=6, schedule=DEFAULT_DEPTH7_SCHEDULE)
    assert c_surf_x_cert and c_surf_x_bad

    p_cert = tmp_path / "surf_d5_X_cert.stim"
    p_bad = tmp_path / "surf_d5_X_badZ.stim"
    p_bb_bad = tmp_path / "bb72_default.stim"
    p_cert.write_text(str(c_surf_x_cert), encoding="utf-8")
    p_bad.write_text(str(c_surf_x_bad), encoding="utf-8")
    p_bb_bad.write_text(str(c_bb_bad), encoding="utf-8")

    # 1. Coherent twirl (theta=0.04 rad -> p_Z = sin^2(0.02)) on hook-free surface d=5
    rc_ct_ok, rep_ct_ok = _run_cli_json(
        [
            "audit-stim",
            str(p_cert),
            "--code-distance",
            "5",
            "--noise-model",
            "coherent-twirl",
            "--coherent-theta",
            "0.04",
            "--json",
        ],
        capsys,
    )
    expected_pz = math.sin(0.02) ** 2
    assert rc_ct_ok == 0
    assert rep_ct_ok["passed"] is True
    assert rep_ct_ok["noise_model"] == "coherent-twirl"
    assert rep_ct_ok["noise_params"]["p_coherent_z"] == pytest.approx(expected_pz, rel=1e-5)
    assert rep_ct_ok["d_circ"] == 5
    assert rep_ct_ok["witness_amplification_ratio"] > 1.0

    # 2. Coherent twirl (theta=0.04 rad) on hook-collapsed surface d=5 -> emits valid Lean 4 witness + receipt!
    lean_witness_file = tmp_path / "StimCoherentWitness.lean"
    coh_seal = tmp_path / "stim_coherent_receipt.json"
    rc_ct_bad, rep_ct_bad = _run_cli_json(
        [
            "audit-stim",
            str(p_bad),
            "--code-distance",
            "5",
            "--noise-model",
            "coherent-twirl",
            "--coherent-theta",
            "0.04",
            "--emit-lean",
            str(lean_witness_file),
            "--seal",
            str(coh_seal),
            "--json",
        ],
        capsys,
    )
    assert rc_ct_bad == 1
    assert rep_ct_bad["d_circ"] == 3
    assert rep_ct_bad["pi_hook_to_triggered"] is True
    assert rep_ct_bad["effective_distance_reduced"] is True
    assert lean_witness_file.exists()
    assert "stim_pi_hook_to_collapse_witness" in rep_ct_bad["lean_witness_snippet"]
    assert "stim_coherent_twirl_pz_witness" in rep_ct_bad["lean_witness_snippet"]
    assert verify_file(coh_seal).valid is True

    # Independently compile & VacQ-verify the emitted Lean 4 witness through seamforge audit-lean!
    rc_lean, rep_lean = _run_cli_json(
        [
            "audit-lean",
            str(lean_witness_file),
            "--lean-dir",
            str(LEAN_DIR),
            "--json",
        ],
        capsys,
    )
    assert rc_lean == 0, f"Emitted Lean witness failed audit-lean: {rep_lean}"
    assert rep_lean["passed"] is True
    assert rep_lean["evidence_tier"] == "A"
    assert rep_lean["summary"]["total_theorems"] == 2
    assert rep_lean["summary"]["total_lint_violations"] == 0
    assert rep_lean["summary"]["total_forbidden_axioms"] == 0
    assert rep_lean["summary"]["total_vacq_failed"] == 0

    # 3. Severe coherent Z over-rotation (theta=0.30 rad, p_Z ~ 0.0223 >> p=0.001) triggers coherent floor collapse!
    rc_sev, rep_sev = _run_cli_json(
        [
            "audit-stim",
            str(p_cert),
            "--code-distance",
            "5",
            "--noise-model",
            "coherent-twirl",
            "--coherent-theta",
            "0.30",
            "--json",
        ],
        capsys,
    )
    assert rc_sev == 1
    assert rep_sev["coherent_floor_degradation"] is True
    assert rep_sev["effective_distance_reduced"] is True
    assert rep_sev["d_eff_weighted"] < 4.0

    # 4. BB qLDPC [[72,12,6]] under SI1000 & coherent-twirl (theta=0.04)
    rc_si, rep_si = _run_cli_json(
        [
            "audit-stim",
            str(p_bb_bad),
            "--code-distance",
            "6",
            "--noise-model",
            "si1000",
            "--json",
        ],
        capsys,
    )
    assert rc_si == 1
    assert rep_si["noise_model"] == "si1000"
    assert rep_si["d_circ"] == 3
    assert rep_si["pi_hook_to_triggered"] is True
    assert rep_si["dem_witness_confirmed"] is True

    rc_bb_ct, rep_bb_ct = _run_cli_json(
        [
            "audit-stim",
            str(p_bb_bad),
            "--code-distance",
            "6",
            "--noise-model",
            "coherent-twirl",
            "--coherent-theta",
            "0.04",
            "--json",
        ],
        capsys,
    )
    assert rc_bb_ct == 1
    assert rep_bb_ct["d_circ"] == 3
    assert rep_bb_ct["pi_hook_to_triggered"] is True
    assert rep_bb_ct["dem_witness_confirmed"] is True


# ---------------------------------------------------------------------------
# 4. Installed CLI Subprocess Smoke Across All 5 Universal Tools
# ---------------------------------------------------------------------------


def test_v04_cli_exposes_all_five_dropin_tools_and_seals_via_subprocess(tmp_path: Path) -> None:
    """Verify the installed `seamforge` binary exposes wrap-openfoam and audit-abaqus and seals cleanly."""
    assert SEAMFORGE_BIN.exists(), f"Missing installed CLI binary: {SEAMFORGE_BIN}"

    help_proc = subprocess.run(
        [str(SEAMFORGE_BIN), "--help"],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    assert help_proc.returncode == 0
    for cmd in ("audit-lean", "audit-stim", "wrap-ccx", "wrap-openfoam", "audit-abaqus"):
        assert cmd in help_proc.stdout, f"Subcommand {cmd!r} missing from --help"

    coarse_of = _write_openfoam_case(tmp_path / "sub_of_c", nx=20, ny=10, nz=1, cd_value=1.38, dp_value=42.8)
    fine_of = _write_openfoam_case(tmp_path / "sub_of_f", nx=40, ny=20, nz=1, cd_value=1.3575, dp_value=42.2)
    of_seal = tmp_path / "sub_of_receipt.json"
    p_of = subprocess.run(
        [
            str(SEAMFORGE_BIN),
            "wrap-openfoam",
            str(coarse_of),
            "--fine-case",
            str(fine_of),
            "--seal",
            str(of_seal),
        ],
        capture_output=True,
        text=True,
        timeout=30.0,
        check=False,
    )
    assert p_of.returncode == 0, p_of.stdout + "\n" + p_of.stderr
    assert "[wrap-openfoam: PASS]" in p_of.stdout
    assert of_seal.exists()

    coarse_abq = _write_abaqus_job(tmp_path / "sub_abq_c", "part", u3_max=-0.241, mises_max=142.5)
    fine_abq = _write_abaqus_job(tmp_path / "sub_abq_f", "part", u3_max=-0.243, mises_max=144.0)
    abq_seal = tmp_path / "sub_abq_receipt.json"
    p_abq = subprocess.run(
        [
            str(SEAMFORGE_BIN),
            "audit-abaqus",
            str(coarse_abq),
            "--fine-path",
            str(fine_abq),
            "--seal",
            str(abq_seal),
        ],
        capture_output=True,
        text=True,
        timeout=30.0,
        check=False,
    )
    assert p_abq.returncode == 0, p_abq.stdout + "\n" + p_abq.stderr
    assert "[audit-abaqus: PASS]" in p_abq.stdout
    assert abq_seal.exists()

    p_vr = subprocess.run(
        [str(SEAMFORGE_BIN), "verify-receipts", str(of_seal), str(abq_seal)],
        capture_output=True,
        text=True,
        timeout=15.0,
        check=False,
    )
    assert p_vr.returncode == 0, p_vr.stdout + "\n" + p_vr.stderr
    assert p_vr.stdout.count("[VALID]") == 2


# ---------------------------------------------------------------------------
# 5. Adversarial Bad-Input & Anti-Theatre Loud-Failure Regression Controls
# ---------------------------------------------------------------------------


def test_v04_adversarial_bad_inputs_fail_loudly(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Invalid Stim noise params, empty/garbage Abaqus logs, and End-only OpenFOAM logs must exit 1 Tier D."""
    # 1. audit-stim invalid noise parameters & empty 0-byte circuit
    c_good = build_rotated_surface_circuit(
        5, 5, 0.0, **CANONICAL_SURFACE_SCHEDULES["CERT_NZ"], basis="Z"
    )
    assert c_good is not None
    p_good = tmp_path / "good.stim"
    p_good.write_text(str(c_good), encoding="utf-8")

    for bad_args in (
        ["audit-stim", str(p_good), "--noise-model", "uniform", "-p", "-0.1", "--json"],
        ["audit-stim", str(p_good), "--noise-model", "biased", "--bias-eta", "0", "--json"],
        ["audit-stim", str(p_good), "--noise-model", "coherent-twirl", "--coherent-theta", "-1", "--json"],
    ):
        rc, rep = _run_cli_json(bad_args, capsys)
        assert rc == 1, f"Expected rc=1 for {bad_args}, got {rep}"
        assert rep["passed"] is False
        assert rep["qualified"] is False
        assert rep["evidence_tier"] == "D"
        assert len(rep["quarantine_reasons"]) >= 1

    p_empty_stim = tmp_path / "empty.stim"
    p_empty_stim.write_text("", encoding="utf-8")
    rc_es, rep_es = _run_cli_json(["audit-stim", str(p_empty_stim), "--json"], capsys)
    assert rc_es == 1
    assert rep_es["passed"] is False
    assert rep_es["evidence_tier"] == "D"

    # 2. audit-abaqus empty file, arbitrary garbage text, and bare completion-line stub
    empty_sta = tmp_path / "empty.sta"
    empty_sta.write_text("", encoding="utf-8")
    garbage_sta = tmp_path / "garbage.sta"
    garbage_sta.write_text("hello world this is not an abaqus log at all\n", encoding="utf-8")
    stub_sta = tmp_path / "stub_only.sta"
    stub_sta.write_text("THE ANALYSIS HAS COMPLETED SUCCESSFULLY\n", encoding="utf-8")

    for bad_log in (empty_sta, garbage_sta, stub_sta):
        rc_a, rep_a = _run_cli_json(["audit-abaqus", str(bad_log), "--json"], capsys)
        assert rc_a == 1, f"Expected rc=1 for {bad_log.name}, got {rep_a}"
        assert rep_a["passed"] is False
        assert rep_a["qualified"] is False
        assert rep_a["evidence_tier"] == "D"
        assert any("unrecognized_or_empty_abaqus_solver_log" in r for r in rep_a["quarantine_reasons"])

    # 3. wrap-openfoam End-only solver log, garbage solver log, and empty controlDict
    of_end_only = _write_openfoam_case(tmp_path / "of_end_only")
    (of_end_only / "log.pimpleFoam").write_text("End\n", encoding="utf-8")
    rc_eo, rep_eo = _run_cli_json(["wrap-openfoam", str(of_end_only), "--json"], capsys)
    assert rc_eo == 1
    assert rep_eo["passed"] is False
    assert rep_eo["qualified"] is False
    assert rep_eo["evidence_tier"] == "D"
    assert any("openfoam_log_missing_solver_residuals" in r for r in rep_eo["quarantine_reasons"])

    of_empty_dict = _write_openfoam_case(tmp_path / "of_empty_dict")
    (of_empty_dict / "system" / "controlDict").write_text("", encoding="utf-8")
    rc_ed, rep_ed = _run_cli_json(["wrap-openfoam", str(of_empty_dict), "--json"], capsys)
    assert rc_ed == 1
    assert rep_ed["passed"] is False
    assert rep_ed["evidence_tier"] == "D"
    assert any("missing_controlDict_application" in r for r in rep_ed["quarantine_reasons"])

