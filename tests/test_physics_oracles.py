"""Independent verification tests for SeamForge v0.2 Physics & QEC Oracles + Qualification Gate.

Covers all 5 SeamForge oracles:
1. MIT FormalGen Pass-4 F3 (`strip.py`) exact 2D plane-stress incompressible Neo-Hookean parity
   AND both certified redesigns (compliant elastomer & staged release) passing full nonlinear FEM.
2. MIT FormalGen Pass-4 F1 (`beam.py`) exact native CalculiX `ccx 2.23` 3D `C3D20R` parity
   (`L/r_o = 5` `-27.5%` shear shortfall & `chi_A < 1` inversion) AND Timoshenko redesign pass.
3. Nonlinear Photonics full-wave sub-slab TMM Maxwell-Helmholtz + P1 heat BVP physics,
   exact `T_lin = 1.000000`, Poynting conservation, and `h -> h/2` Tier-C qualification.
4. Developing Thermo-Fluids 2D Navier-Stokes + conservative FVM Energy PDE inertial entry surge,
   wall superheat spike, exact mass/enthalpy conservation, and `h -> h/2` Tier-C qualification.
5. Domain 4 Circuit-Level qLDPC & Rotated Surface Hook-Error Oracle (`Stim 1.16.0` exact
   zero-detector-flip single-fault witnesses on `bb_72`, `gross_144`, `two_gross_288`,
   `surface d=5..11` + `R -> R+2` round-invariance qualification + `PinForge` showdown summary).
6. Mandatory Instrument Qualification Gate + `CoarseMeshFaultInjector` negative control across
   ALL 5 oracles x 4 fault modes (`20/20` quarantined Tier-D, `0` poisoning leaks).
"""

from __future__ import annotations

import pytest

from seamforge.physics import (
    FORMALGEN_BEAM_REFERENCE,
    FORMALGEN_STRIP_REFERENCE,
    CalculixCantileverOracle,
    CoarseMeshFaultInjector,
    EvidenceTier,
    NeoHookeanStripOracle,
    NonlinearPhotonicsOracle,
    QLDPCHookOracle,
    QualificationQuarantineError,
    ThermoFluidsOracle,
    can_synthesize_obstruction,
    discover_ccx_binary,
    require_qualified_for_synthesis,
    run_negative_control_suite,
)


def test_formalgen_f3_neohookean_strip_parity_and_redesigns(
    strip_oracle: NeoHookeanStripOracle,
) -> None:
    """Reproduce FormalGen Pass-4 F3 rupture (`c=0.66`, `>100 MPa`, `16-22 deg` stall)
    and verify both compliant-elastomer and staged-release redesigns pass Tier-C FEM."""
    orig_spec = strip_oracle.formalgen_original_spec()
    assert strip_oracle.linear_screen(orig_spec).passed

    parity_raw = strip_oracle.evaluate_raw(orig_spec, resolution="formalgen_parity")
    assert parity_raw.converged
    assert parity_raw.residual < 1e-5
    assert parity_raw.conservation_error < 1e-5
    assert parity_raw.details["first_fail_c"] is not None
    assert abs(parity_raw.details["first_fail_c"] - FORMALGEN_STRIP_REFERENCE["first_failure_cosine"]) <= 0.015
    assert not parity_raw.details["int_pass"]
    assert not parity_raw.details["kin_pass"]
    assert parity_raw.observables["peak_sigma1_MPa"] > 95.0
    assert 14.0 <= parity_raw.observables["final_angle_max_deg"] <= 23.0
    assert 600.0 <= parity_raw.observables["peak_force_N"] <= 700.0

    orig_res = strip_oracle.evaluate(orig_spec, qualify=True)
    assert orig_res.qualified and orig_res.evidence_tier == EvidenceTier.C.value
    assert not orig_res.passed and orig_res.is_qualified_counterexample()
    allowed, _ = can_synthesize_obstruction(orig_res)
    assert allowed

    redesigns = strip_oracle.formalgen_redesign_specs()
    assert len(redesigns) == 2
    for rspec in redesigns:
        assert strip_oracle.linear_screen(rspec).passed
        rres = strip_oracle.evaluate(rspec, qualify=True)
        assert rres.qualified and rres.evidence_tier == EvidenceTier.C.value
        assert rres.passed
        assert rres.observables["peak_sigma1_MPa"] < rspec.targets["sigma_ult_MPa"]
        if rspec.params.get("mode") == "staged_release":
            assert rres.observables["final_angle_max_deg"] <= 2.0


def test_formalgen_f1_calculix_ccx_2_23_parity_and_timoshenko_redesign(
    cantilever_oracle: CalculixCantileverOracle,
) -> None:
    """Reproduce FormalGen F1 in native CalculiX ccx 2.23 (`L/r_o=5`: `-27.5%`, `chi_A < 1`)
    and verify Timoshenko-corrected design passes ccx 2.23 within 2%."""
    assert discover_ccx_binary().endswith("ccx")

    f1_eb = cantilever_oracle.formalgen_f1_spec(law_mode="euler_bernoulli")
    assert cantilever_oracle.linear_screen(f1_eb).passed

    res_eb = cantilever_oracle.evaluate(f1_eb, qualify=True)
    assert res_eb.qualified and res_eb.evidence_tier == EvidenceTier.C.value
    assert not res_eb.passed and res_eb.is_qualified_counterexample()
    assert abs(res_eb.observables["S_ratio_eb"] - FORMALGEN_BEAM_REFERENCE["L200_aligned_S_ratio"]) < 0.01
    assert abs(res_eb.observables["chi_fem"] - FORMALGEN_BEAM_REFERENCE["L200_aligned_chi_fem"]) < 0.01
    assert res_eb.observables["chi_fem"] < 1.0
    assert res_eb.conservation_error < 1e-4

    f1_timo = cantilever_oracle.formalgen_f1_spec(law_mode="timoshenko")
    res_timo = cantilever_oracle.evaluate(f1_timo, qualify=True)
    assert res_timo.qualified and res_timo.evidence_tier == EvidenceTier.C.value
    assert res_timo.passed
    assert abs(res_timo.observables["S_ratio_timo"] - 1.0) < 0.02


def test_nonlinear_photonics_physics_and_qualification(
    photonics_oracle: NonlinearPhotonicsOracle,
) -> None:
    """Verify full-wave TMM Maxwell-Helmholtz + P1 heat BVP exact T_lin=1, nonlinear collapse,
    Poynting flux conservation, and strictly separated train (Si/SiO2) vs OOD stacks."""
    train = photonics_oracle.train_catalog()
    ood = photonics_oracle.ood_catalog()
    assert len(train) >= 6 and len(ood) >= 20
    assert all(s.params["mat_H"] == "Si" and s.params["mat_L"] == "SiO2" for s in train)
    assert all(not (s.params["mat_H"] == "Si" and s.params["mat_L"] == "SiO2") for s in ood)

    seam_fails = safe_passes = 0
    for spec in train:
        assert photonics_oracle.linear_screen(spec).passed
        res = photonics_oracle.evaluate(spec, qualify=True)
        assert res.qualified and res.evidence_tier == EvidenceTier.C.value
        assert abs(res.observables["T_lin_lossless"] - 1.0) < 1e-9
        assert res.residual < 1e-7 and res.conservation_error < 0.015
        if res.passed:
            safe_passes += 1
        else:
            seam_fails += 1
            assert res.is_qualified_counterexample()
    assert seam_fails >= 2 and safe_passes >= 2


def test_thermo_fluids_physics_and_qualification(
    thermo_oracle: ThermoFluidsOracle,
) -> None:
    """Verify 2D developing NS + strictly conservative FVM energy PDE catches both inertial
    entry pressure surges and wall superheat spikes with exact mass/enthalpy conservation."""
    train = thermo_oracle.train_catalog()
    ood = thermo_oracle.ood_catalog()
    assert len(train) >= 6 and len(ood) >= 16
    assert all(s.params["fluid"] == "Water" for s in train)
    assert all(s.params["fluid"] != "Water" for s in ood)

    seam_fails = safe_passes = 0
    for spec in train:
        assert thermo_oracle.linear_screen(spec).passed
        res = thermo_oracle.evaluate(spec, qualify=True)
        assert res.qualified and res.evidence_tier == EvidenceTier.C.value
        assert res.residual < 1e-7 and res.conservation_error < 1e-6
        if res.passed:
            safe_passes += 1
        else:
            seam_fails += 1
            assert res.is_qualified_counterexample()
    assert seam_fails >= 2 and safe_passes >= 2


def test_qldpc_hooks_stim_physics_and_pinforge_showdown(
    qldpc_oracle: QLDPCHookOracle,
) -> None:
    """Verify Domain 4 Stim 1.16.0 exact 0-det-flip hook-error witness extraction, R -> R+2
    round-invariance qualification, train/OOD separation, and PinForge showdown metadata."""
    train = qldpc_oracle.train_catalog()
    ood = qldpc_oracle.ood_catalog()
    assert len(train) == 8 and len(ood) == 24
    # Strict OOD code separation: train has only bb_72 & surface_d5
    train_codes = {s.params["code_name"] for s in train}
    ood_codes = {s.params["code_name"] for s in ood}
    assert train_codes == {"bb_72", "surface_d5"}
    assert train_codes.isdisjoint(ood_codes)

    seam_fails = safe_passes = 0
    for spec in train:
        assert qldpc_oracle.linear_screen(spec).passed
        res = qldpc_oracle.evaluate(spec, qualify=True)
        assert res.qualified and res.evidence_tier == EvidenceTier.C.value
        assert res.mesh_convergence_error == 0.0
        assert res.conservation_error == 0.0
        if res.passed:
            safe_passes += 1
            assert res.witness["Pi_hook"] == 0.0
        else:
            seam_fails += 1
            assert res.is_qualified_counterexample()
            assert res.witness["Pi_hook"] > 0.0
    assert seam_fails == 4 and safe_passes == 4

    # Verify unseen OOD gross_144 DEFAULT collapses 12 -> 6 (-50%) with exact 0-det-flip DEM witness
    gross_def = next(s for s in ood if s.spec_id == "ood_gross144_default_fail")
    g_res = qldpc_oracle.evaluate(gross_def, qualify=True)
    assert g_res.qualified and not g_res.passed
    assert g_res.observables["d_circ"] == 6.0 and g_res.observables["d_code"] == 12.0
    assert g_res.observables["injected_det_flips"] == 0.0

    # Verify PinForge-CavityOSD showdown summary is present & populated
    pf = qldpc_oracle.pinforge_showdown_summary()
    assert isinstance(pf, dict) and len(pf) > 0


def test_coarse_mesh_poisoning_quarantine_all_5_oracles(
    strip_oracle: NeoHookeanStripOracle,
    cantilever_oracle: CalculixCantileverOracle,
    photonics_oracle: NonlinearPhotonicsOracle,
    thermo_oracle: ThermoFluidsOracle,
    qldpc_oracle: QLDPCHookOracle,
) -> None:
    """Mandatory negative control: 20/20 synthetic coarse-mesh / coarse-round / unconverged /
    broken-conservation / spurious-flip faults across ALL 5 oracles MUST quarantine as Tier-D."""
    pairs = [
        (strip_oracle, strip_oracle.train_catalog()[3]),
        (cantilever_oracle, cantilever_oracle.train_catalog()[2]),
        (photonics_oracle, photonics_oracle.train_catalog()[2]),
        (thermo_oracle, thermo_oracle.train_catalog()[4]),
        (qldpc_oracle, qldpc_oracle.train_catalog()[2]),
    ]
    report = run_negative_control_suite(pairs)
    assert report["total_fault_cases"] == 20
    assert report["quarantined_cases"] == 20, f"Missed quarantine: {report}"
    assert report["synthesis_blocked_cases"] == 20
    assert report["poisoning_leaks"] == 0
    assert report["passed"]

    # Explicitly verify `require_qualified_for_synthesis` raises on R=1 truncated qLDPC run
    faulty_q = CoarseMeshFaultInjector(qldpc_oracle, fault_mode="coarse_mesh")
    bad_q = faulty_q.evaluate(qldpc_oracle.train_catalog()[2], qualify=True)
    assert not bad_q.qualified and bad_q.evidence_tier == EvidenceTier.D.value
    with pytest.raises(QualificationQuarantineError):
        require_qualified_for_synthesis(bad_q)

    unqual_res = thermo_oracle.evaluate(thermo_oracle.train_catalog()[0], qualify=False)
    assert not unqual_res.qualified and unqual_res.evidence_tier == EvidenceTier.D.value
    with pytest.raises(QualificationQuarantineError):
        require_qualified_for_synthesis(unqual_res)
