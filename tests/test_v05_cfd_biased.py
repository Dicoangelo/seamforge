"""Live End-to-End Tests for SeamForge v0.5.0 Multi-Grid CFD & Biased/Coherent qLDPC.

Verifies:
  1. Multi-grid (h, h/2, h/4 -> 16x16, 32x32, 64x64) 2D laminar lid-driven cavity
     and developing Poiseuille channel CFD runs through authentic OpenFOAM case trees
     into `wrap_openfoam` (ASME V&V 20 Tier C pass, Roache `GCI_fine < 0.03`, monotonic
     2nd-order convergence, honest backend disclosure, and Ed25519 receipt + tamper test).
  2. CFL-unstable (`dt` too large) multi-grid CFD runs fail loudly (`exit_code=1`,
     `evidence_tier="D"`, `qualified=False`, Courant / grid-divergence quarantine).
  3. CLI `seamforge run-cfd` in-process and subprocess contract.
  4. Offline Ed25519 + RFC 6962 Merkle verification, 1-byte tamper rejection, and
     statistical integrity audit of `benchmarks/results/qldpc_v05_biased_sealed.json`
     across `eta in {1, 10, 100}` and `theta in {0.02, 0.04}` on `bb_72`, `bb_108`,
     and `gross_144`.
  5. Live Stim 1.16.0 noiseless determinism and biased/coherent DEM construction for
     `build_bb_sync_x_memory_circuit`.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

import pytest

from seamforge.benchmarks.run_qldpc_biased_v05 import (
    V05_SCHEDULES,
    build_bb_sync_x_memory_circuit,
    compile_x_sector_dem,
)
from seamforge.cli import main as cli_main
from seamforge.physics.qldpc_hooks import build_bb_code
from seamforge.receipts.merkle_ed25519 import verify_file
from seamforge.solvers.openfoam_native import (
    BACKEND_BUILTIN_FVM,
    BACKEND_NATIVE_OPENFOAM,
    detect_openfoam_binaries,
    run_multigrid_cfd,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
SEAMFORGE_BIN = Path(sys.executable).parent / "seamforge"


def _run_cli_json(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, dict]:
    rc = cli_main(argv)
    captured = capsys.readouterr()
    return rc, json.loads(captured.out)


def test_run_cfd_cavity_multigrid_tier_c_gci_and_ed25519_receipt(tmp_path: Path) -> None:
    """Verify 3-grid 16x16/32x32/64x64 lid-driven cavity Re=100 achieves Tier C,
    GCI_fine < 0.03, authentic OpenFOAM case trees, honest backend label, and valid Ed25519 seal."""
    case_root = tmp_path / "cavity_cases"
    seal_path = tmp_path / "cavity_cfd_receipt.json"

    rep = run_multigrid_cfd(
        case_type="cavity",
        reynolds=100.0,
        grids=(16, 32, 64),
        gci_tol=0.03,
        output_dir=case_root,
        backend="built_in_fvm_reference",
        seal_path=seal_path,
    )

    assert rep["passed"] is True
    assert rep["exit_code"] == 0
    assert rep["qualified"] is True
    assert rep["evidence_tier"] == "C"
    assert rep["qualification_status"] == "TIER_C_ASME_VV20_QUALIFIED"
    assert rep["solver_backend"] == BACKEND_BUILTIN_FVM
    assert rep["monotonic_convergence"] is True
    assert rep["convergence_regime"] == "monotonic_3grid"
    assert rep["gci_fine"] is not None and rep["gci_fine"] < 0.03
    assert len(rep["quarantine_reasons"]) == 0
    assert len(rep["grids"]) == 3

    # Verify authentic OpenFOAM directory structure for all 3 grids
    for g in rep["grids"]:
        cdir = Path(g["case_dir"])
        assert (cdir / "system" / "controlDict").is_file()
        assert (cdir / "system" / "blockMeshDict").is_file()
        assert (cdir / "system" / "fvSchemes").is_file()
        assert (cdir / "system" / "fvSolution").is_file()
        assert (cdir / "constant" / "transportProperties").is_file()
        assert (cdir / "0" / "U").is_file()
        assert (cdir / "0" / "p").is_file()
        assert (cdir / "log.icoFoam").is_file()
        assert (cdir / "postProcessing" / "probes" / "0" / "observables.dat").is_file()
        assert g["converged"] is True
        assert g["diverged"] is False
        assert g["co_max_peak"] < 1.0
        assert g["div_max_final"] < 1e-10

    # Fine 64x64 streamfunction should match Ghia-Ghia-Shin (1982) Re=100 ~ 0.1034 within 1%
    psi_fine = rep["grids"][2]["observables"]["psi_max"]
    assert abs(psi_fine - 0.103423) / 0.103423 < 0.01

    # Verify Ed25519 + RFC 6962 Merkle receipt offline AND reject 1-byte tamper
    ver = verify_file(seal_path, expected_public_key_hex=rep["receipt"]["public_key_hex"])
    assert ver.valid is True, f"Receipt verification failed: {ver.errors}"

    tampered_path = tmp_path / "cavity_cfd_tampered.json"
    raw_doc = json.loads(seal_path.read_text(encoding="utf-8"))
    raw_doc["payload"]["gci_fine"] = 0.0001
    tampered_path.write_text(json.dumps(raw_doc, indent=2), encoding="utf-8")
    ver_bad = verify_file(tampered_path)
    assert ver_bad.valid is False


def test_run_cfd_poiseuille_multigrid_tier_c_analytical_parity(tmp_path: Path) -> None:
    """Verify 3-grid 16x16/32x32/64x64 developing laminar Poiseuille channel achieves
    Tier C, GCI_fine < 0.03, ~2nd-order convergence, and analytical centerline u_max -> 1.50."""
    rep = run_multigrid_cfd(
        case_type="poiseuille",
        reynolds=40.0,
        grids=(16, 32, 64),
        gci_tol=0.03,
        output_dir=tmp_path / "poiseuille_cases",
        backend="built_in_fvm_reference",
    )

    assert rep["passed"] is True
    assert rep["exit_code"] == 0
    assert rep["qualified"] is True
    assert rep["evidence_tier"] == "C"
    assert rep["monotonic_convergence"] is True
    assert rep["gci_fine"] is not None and rep["gci_fine"] < 0.03

    # Exact Hagen-Poiseuille fully-developed centerline velocity = 1.5 * U_in = 1.50
    u_exit_fine = rep["grids"][2]["observables"]["u_exit_center"]
    assert abs(u_exit_fine - 1.5) < 0.005
    assert rep["observed_orders"]["probes.u_exit_center"] > 1.7


def test_run_cfd_cfl_unstable_quarantined_tier_d_and_honest_backend_error(tmp_path: Path) -> None:
    """Verify CFL-unstable dt fails loudly with Tier D quarantine (exit_code=1) and
    explicit native_openfoam backend refuses to fake OpenFOAM when absent on PATH."""
    rep_bad = run_multigrid_cfd(
        case_type="cavity",
        reynolds=100.0,
        grids=(16, 32, 64),
        dt=0.25,
        end_time=2.5,
        gci_tol=0.03,
        max_courant=1.0,
        output_dir=tmp_path / "cfl_bad",
        backend="built_in_fvm_reference",
    )

    assert rep_bad["passed"] is False
    assert rep_bad["exit_code"] == 1
    assert rep_bad["qualified"] is False
    assert rep_bad["evidence_tier"] == "D"
    assert rep_bad["qualification_status"] == "TIER_D_QUARANTINED"
    assert any("courant_exceeds_limit" in r for r in rep_bad["quarantine_reasons"])
    assert any(g["co_max_peak"] is not None and g["co_max_peak"] > 1.0 for g in rep_bad["grids"])

    bins = detect_openfoam_binaries()
    if not (bins["icoFoam"] and bins["blockMesh"]):
        with pytest.raises(FileNotFoundError):
            run_multigrid_cfd(case_type="cavity", backend=BACKEND_NATIVE_OPENFOAM)


def test_cli_run_cfd_inprocess_and_subprocess(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Verify `seamforge run-cfd` CLI exits 0 on converged Tier C and 1 on CFL-unstable Tier D."""
    seal_ok = tmp_path / "cli_cfd_ok.json"
    rc_ok, data_ok = _run_cli_json(
        [
            "run-cfd",
            "--case",
            "poiseuille",
            "--reynolds",
            "40",
            "--grids",
            "16,32,64",
            "--gci-tol",
            "0.03",
            "--seal",
            str(seal_ok),
            "--json",
        ],
        capsys,
    )
    assert rc_ok == 0
    assert data_ok["passed"] is True
    assert data_ok["evidence_tier"] == "C"
    assert data_ok["gci_fine"] < 0.03
    assert verify_file(seal_ok).valid is True

    rc_fail, data_fail = _run_cli_json(
        [
            "run-cfd",
            "--case",
            "cavity",
            "--dt",
            "0.25",
            "--end-time",
            "2.0",
            "--json",
        ],
        capsys,
    )
    assert rc_fail == 1
    assert data_fail["passed"] is False
    assert data_fail["evidence_tier"] == "D"

    # Subprocess smoke test on installed entrypoint
    exe = [str(SEAMFORGE_BIN)] if SEAMFORGE_BIN.exists() else [sys.executable, "-m", "seamforge.cli"]
    proc = subprocess.run(
        [*exe, "run-cfd", "--help"],
        capture_output=True,
        text=True,
        timeout=30.0,
        check=False,
    )
    assert proc.returncode == 0
    assert "--gci-tol" in proc.stdout
    assert "--max-courant" in proc.stdout


def test_qldpc_v05_biased_coherent_sealed_receipt_offline_and_tamper(tmp_path: Path) -> None:
    """Verify `benchmarks/results/qldpc_v05_biased_sealed.json` passes offline Ed25519 +
    RFC 6962 Merkle checks, fails on 1-byte tamper, and satisfies exact statistical invariants."""
    results_dir = REPO_ROOT / "benchmarks" / "results"
    receipt_path = results_dir / "qldpc_v05_biased_sealed.json"
    master_path = results_dir / "arena_master_manifest_sealed.json"
    assert receipt_path.is_file(), f"Missing sealed v0.5 biased qLDPC artifact: {receipt_path}"

    master = json.loads(master_path.read_text(encoding="utf-8"))
    pinned_pubkey = master["receipt"]["public_key_hex"]

    ver = verify_file(receipt_path, expected_public_key_hex=pinned_pubkey)
    assert ver.valid is True, f"Offline Ed25519 verification failed: {ver.errors}"

    # Tamper resistance: mutating 1 integer inside payload MUST break signature/hash verification
    doc = json.loads(receipt_path.read_text(encoding="utf-8"))
    tampered_doc = json.loads(receipt_path.read_text(encoding="utf-8"))
    tampered_doc["payload"]["total_shots_decoded"] += 1
    tampered_path = tmp_path / "qldpc_v05_tampered.json"
    tampered_path.write_text(json.dumps(tampered_doc, indent=2), encoding="utf-8")
    assert verify_file(tampered_path, expected_public_key_hex=pinned_pubkey).valid is False

    payload = doc["payload"]
    assert payload["schema"] == "seamforge.qldpc_v05_biased_showdown.v1"
    assert payload["version"] == "0.5.0"
    assert payload["total_shots_decoded"] >= 180_000
    assert payload["total_regimes"] == 15

    regimes = payload["regimes"]
    codes_seen = {r["code"] for r in regimes.values()}
    tags_seen = {r["noise_tag"] for r in regimes.values()}
    assert codes_seen == {"bb_72", "bb_108", "gross_144"}
    assert tags_seen == {
        "biased_eta1",
        "biased_eta10",
        "biased_eta100",
        "coherent_theta0.02",
        "coherent_theta0.04",
    }

    expected_arms = {"PINFORGE_DEFAULT", "IBM_BRAVYI_NATURE2024", "SEAMFORGE_V03_OPT"}
    for rkey, r in regimes.items():
        assert set(r["arms"].keys()) == expected_arms
        assert r["shots"] >= 10_000
        if r["noise_model"] == "coherent-twirl":
            expected_pcoh = math.sin(0.5 * r["coherent_theta"]) ** 2
            assert abs(r["p_coherent_z"] - expected_pcoh) < 1e-8
        for aname, arm in r["arms"].items():
            lo, hi = arm["wilson_95_ci"]
            assert 0.0 <= lo <= arm["p_L"] <= hi <= 1.0, f"Invalid Wilson CI in {rkey}/{aname}"
            assert abs(arm["p_L"] - arm["block_errors"] / arm["shots"]) < 1e-7
        for fam_name, comps in r["comparisons"].items():
            for aname, comp in comps.items():
                fp = comp["fisher_p_two_sided"]
                hp_fam = comp["holm_p_family"]
                hp_glob = comp["holm_p_global"]
                assert 0.0 <= fp <= 1.0, f"Invalid Fisher p in {rkey}/{fam_name}/{aname}"
                assert fp - 1e-12 <= hp_fam <= 1.0
                assert hp_fam - 1e-12 <= hp_glob <= 1.0
                assert comp["holm_verdict"] in {"win", "statistical_tie", "loss"}


def test_qldpc_v05_x_memory_circuit_builder_noiseless_and_dem() -> None:
    """Verify live Stim 1.16.0 noiseless determinism and biased/coherent DEM build for X-memory."""
    code = build_bb_code("bb_72")
    lm = code.l_dim * code.m_dim
    for _, sc, _ in V05_SCHEDULES:
        c0, _ = build_bb_sync_x_memory_circuit(
            "bb_72", 0.0, rounds=4, schedule=sc, noise_model="biased", bias_eta=1.0
        )
        dets0, obs0 = c0.compile_detector_sampler(seed=2026).sample(32, separate_observables=True)
        assert int(dets0.sum()) == 0
        assert int(obs0.sum()) == 0

    c_bias, p_bias = build_bb_sync_x_memory_circuit(
        "bb_72", 0.002, rounds=4, schedule=V05_SCHEDULES[2][1], noise_model="biased", bias_eta=100.0
    )
    assert p_bias is not None and abs(p_bias["eta_effective"] - 100.0) < 1e-3
    dem_b = compile_x_sector_dem(c_bias, lm, 4)
    assert dem_b["n_det"] == 5 * lm
    assert dem_b["n_err"] > 0

    c_coh, p_coh = build_bb_sync_x_memory_circuit(
        "bb_72",
        0.002,
        rounds=4,
        schedule=V05_SCHEDULES[2][1],
        noise_model="coherent-twirl",
        coherent_theta=0.04,
    )
    assert p_coh is not None and abs(p_coh["p_coherent_z"] - math.sin(0.02) ** 2) < 1e-9
    dem_c = compile_x_sector_dem(c_coh, lm, 4)
    assert dem_c["n_det"] == 5 * lm
    assert dem_c["n_err"] > 0
