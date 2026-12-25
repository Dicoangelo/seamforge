"""Independent Verification Suite for SeamForge v0.3.0 Anti-Theatre Hardening.

Audits all 3 pillars of SeamForge v0.3.0 live and offline with zero mocks:
  1. **Automated Dimensional-Matrix Nullspace Discovery (`dimensional_discovery.py`):**
     - AST/code audit confirming ZERO hardcoded domain switches, domain names, or leaked OOD
       targets inside the Section 1 discovery core.
     - Genuine `sympy.Matrix(D).nullspace()` execution, rank-nullity, and orthogonality across
       all 4 continuum SI variable tables + compressible SI variables + a brand-new unseen 5th
       synthetic physics domain (viscous Stokes-Reynolds drag) verified LIVE through Lean 4.12,
       `#print axioms`, Two-Phase Z3 (`SAT -> UNSAT`), live Lean `VacQ`, and junk linter!
     - Full audit of `v03_symbolic_and_retraction_sealed.json` competing-monomial leaderboards
       (`>= 20` candidates per domain, decoys beaten, 0% OOD false-pass rate across 71 specs).
  2. **High-Power qLDPC Showdown, IBM Bravyi Nature 2024, SI1000 vs Uniform & `tropidist` Census:**
     - Live verification of `BRAVYI_NATURE2024_SCHEDULE` and `SEAMFORGE_V03_OPT_SCHEDULE`,
       strictly identical synchronized measure-and-reset layout & noise gate counts across ALL 6
       schedules under BOTH `uniform` and `si1000` (zero layout confound!), live Stim ISD-2
       distance witnesses on `bb_72`, and live time-ordered `Pi_hook_TO` evaluation.
     - Independent machine-precision recomputation of ALL Wilson 95% CIs, per-round rates, fold
       reductions, exact two-sided Fisher's exact p-values, and Holm-Bonferroni family + global
       p-values across all 10 regimes (`1,350,000` shots; `>= 15k-30k` shots per regime).
     - Complete `tropidist` 360-X-order & 8,496-schedule conservation audit confirming honest
       reporting of static `Pi_hook(X)` false-reject rate (`49.53%` on `gross_144` `d=11`) and
       v0.3 time-ordered `Pi_hook_TO` `0.00%` false-reject rate & `100%` precision.
  3. **Symmetry-Breaking Compressible Retraction & 2nd-Order Lean 4 Upgrade:**
     - Live `lake build` (`0` errors, `0` warnings, `8` modules, `73` static Lean theorems).
     - Live 5-layer Firewall audit of `lean/SeamForge/SymmetryRetraction.lean`: `12` theorems,
       strictly `{propext, Classical.choice, Quot.sound}`, Two-Phase Z3 (`SAT -> UNSAT`),
       `4/4` live opaque `VacQ` PASS, junk linter PASS, non-tautological `obstructs`.
     - Live Tier-C `CompressibleNeoHookeanOracle` spot-checks confirming genuine Stage-1
       incompressible false-pass rupture (`J3 > 1`, `mesh_err < 0.20`) and truly safe control.
     - Full 4-stage retraction loop audit (`14/14` OOD & `15/15` Train Tier-C qualified,
       Stage 1 `50.0%` FP -> Stage 2 append-only `RETRACTED_SIMILARITY_BROKEN` -> Stage 3
       2nd-order Lean 4 + auto-discovery -> Stage 4 `0.0%` FP / `100.0%` Recall + `0.0%`
       Monotonic Non-Harm regression on all 18 original v0.2 incompressible OOD specs).
  4. **Master Manifest & Offline Cryptographic Receipt Verification (`42/42 VALID`):**
     - Verifies `arena_master_manifest_sealed.json` includes all 7 primary sealed receipts
       (5 v0.2 + 2 v0.3) and every sealed file/ledger/pre-commit in `benchmarks/results/`
       passes deterministic Ed25519 + RFC 6962 Merkle verification under the pinned public key.
"""

from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import re
import subprocess

from scipy.stats import fisher_exact
import sympy as sp
import z3

from seamforge.benchmarks.run_qldpc_v03_showdown import (
    BRAVYI_NATURE2024_SCHEDULE,
    SEAMFORGE_V03_OPT_SCHEDULE,
    SHOWDOWN_SCHEDULES,
    build_bb_sync_circuit,
    evaluate_time_ordered_pi_zero,
    holm_bonferroni,
    measure_stim_dem_distance_isd2,
    per_round_rate,
    verify_noiseless_circuit,
    wilson_ci_95,
)
from seamforge.firewall import (
    PERMITTED_AXIOMS,
    check_lean_vacq,
    check_z3_two_phase,
    lint_lean_file,
    verify_lean_file,
)
from seamforge.firewall.junk_linter import strip_lean_comments
from seamforge.physics import get_oracle
from seamforge.physics.qldpc_hooks import (
    DEFAULT_DEPTH7_SCHEDULE,
    DOUBLE_KILLER_SCHEDULE,
    verify_depth7_schedule,
)
from seamforge.receipts.merkle_ed25519 import sha256_hex, verify_file
from seamforge.synthesis.dimensional_discovery import (
    DimensionalNullspaceDiscoverer,
    PhysicalVariable,
    RawObservation,
    _training_doe_specs,
    build_si_variable_table,
    compute_dimensional_nullspace,
)
from seamforge.synthesis.symmetry_retraction import (
    V02_INCOMPRESSIBLE_TAU,
    CompressibleNeoHookeanOracle,
    build_compressible_si_variables,
)


# ---------------------------------------------------------------------------
# Pillar 1: Brutal Audit of Automated Dimensional-Matrix Nullspace Discovery
# ---------------------------------------------------------------------------


def test_dimensional_discovery_core_zero_hardcoded_domains_and_unseen_5th_physics(
    repo_root: Path,
    lean_dir: Path,
    tmp_path: Path,
) -> None:
    """Audit Section 1 of `dimensional_discovery.py` for zero hardcoded domain branches,
    verify live SymPy nullspace across all SI tables, and prove domain-agnosticity on a
    brand-new unseen synthetic 5th physics problem (inertial-viscous sphere drag) LIVE
    through Lean 4.12 + `#print axioms` + Two-Phase Z3 + live Lean `VacQ`."""
    disc_path = repo_root / "seamforge" / "synthesis" / "dimensional_discovery.py"
    src = disc_path.read_text(encoding="utf-8")
    sec2_idx = src.index("# SECTION 2:")
    core_src = src[:sec2_idx]

    # 1. Confirm genuine SymPy nullspace invocation inside discovery core
    assert "sp.Matrix(" in core_src, "Discovery core must construct SymPy dimensional matrix"
    assert ".nullspace()" in core_src, "Discovery core must invoke SymPy .nullspace()"

    # 2. Brutal AST scan: ZERO non-docstring references to any SeamForge domain/material/formula name
    tree = ast.parse(core_src)
    docstring_nodes: set[ast.AST] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                docstring_nodes.add(node.body[0].value)

    forbidden_tokens = [
        "solid_mechanics",
        "cantilever_beam",
        "nonlinear_photonics",
        "thermo_fluids",
        "qldpc",
        "FormalGen",
        "Timoshenko",
        "NeoHookean",
        "Kerr",
        "Poiseuille",
        "Graetz",
        "Bravyi",
        "Silicone",
        "Water",
        "Glycol",
        "Bamboo",
        "SiO2",
        "GaAs",
        "E_m",
        "sigma_ult",
        "I_cav",
        "q_w",
    ]
    leaked: list[tuple[str, int, str]] = []
    for node in ast.walk(tree):
        if node in docstring_nodes:
            continue
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            for tok in forbidden_tokens:
                if tok in node.value:
                    leaked.append((tok, getattr(node, "lineno", 0), node.value[:80]))
    assert not leaked, f"Hardcoded domain/material token leaked into Section 1 core: {leaked}"

    # 3. Verify training DOE vs OOD catalog strict disjointness on all 4 continuum suites
    for sname in ("solid_mechanics", "cantilever_beam", "nonlinear_photonics", "thermo_fluids"):
        orc = get_oracle(sname)
        tr_specs = _training_doe_specs(sname, orc)
        ood_specs = orc.ood_catalog()
        tr_ids = {s.spec_id for s in tr_specs}
        ood_ids = {s.spec_id for s in ood_specs}
        assert tr_ids.isdisjoint(ood_ids), f"Train/OOD spec ID leak in {sname}: {tr_ids & ood_ids}"

        # Independently verify SymPy dimensional nullspace rank-nullity & exact D * B == 0
        vars_tbl = build_si_variable_table(sname)
        ns = compute_dimensional_nullspace(vars_tbl)
        assert ns.rank_nullity_verified and ns.kernel_orthogonality_verified
        assert ns.matrix_rank + ns.nullity == len(vars_tbl)
        D = sp.Matrix([list(v.dims) for v in vars_tbl]).T
        B = sp.Matrix([list(b.exponents) for b in ns.basis_groups]).T
        assert (D * B) == sp.zeros(5, ns.nullity)

    # 4. Live end-to-end discovery on a brand-new UNSEEN 5th physics problem
    #    (Sphere laminar-to-turbulent transition: Re = rho * v * diam / mu <= 10)
    #    with an extra irrelevant decoy variable `kappa_th` to confirm decoy rejection!
    unseen_vars = [
        PhysicalVariable("rho_f", (1, -3, 0, 0, 0), "kg/m^3"),
        PhysicalVariable("vel", (0, 1, -1, 0, 0), "m/s"),
        PhysicalVariable("diam", (0, 1, 0, 0, 0), "m"),
        PhysicalVariable("visc", (1, -1, -1, 0, 0), "Pa*s"),
        PhysicalVariable("grav", (0, 1, -2, 0, 0), "m/s^2"),
    ]
    unseen_train = [
        RawObservation("st_s1", {"rho_f": 1000.0, "vel": 0.002, "diam": 0.001, "visc": 0.001, "grav": 9.8}, safe=True),
        RawObservation("st_s2", {"rho_f": 800.0,  "vel": 0.005, "diam": 0.002, "visc": 0.002, "grav": 1.6}, safe=True),
        RawObservation("st_s3", {"rho_f": 1200.0, "vel": 0.004, "diam": 0.001, "visc": 0.001, "grav": 24.8}, safe=True),
        RawObservation("st_s4", {"rho_f": 500.0,  "vel": 0.010, "diam": 0.003, "visc": 0.003, "grav": 3.7}, safe=True),
        RawObservation("st_f1", {"rho_f": 1000.0, "vel": 0.050, "diam": 0.001, "visc": 0.001, "grav": 9.8}, safe=False),
        RawObservation("st_f2", {"rho_f": 900.0,  "vel": 0.040, "diam": 0.002, "visc": 0.001, "grav": 1.6}, safe=False),
        RawObservation("st_f3", {"rho_f": 1500.0, "vel": 0.030, "diam": 0.002, "visc": 0.002, "grav": 24.8}, safe=False),
        RawObservation("st_f4", {"rho_f": 700.0,  "vel": 0.080, "diam": 0.003, "visc": 0.002, "grav": 3.7}, safe=False),
        # Unqualified outlier (must be quarantined by discoverer!)
        RawObservation("st_q1", {"rho_f": 1000.0, "vel": 9.9,   "diam": 0.01,  "visc": 0.001, "grav": 9.8}, safe=True, qualified=False),
    ]
    unseen_ood = [
        RawObservation("st_ood_s1", {"rho_f": 13600.0, "vel": 0.0005, "diam": 0.0005, "visc": 0.0015, "grav": 9.8}, safe=True),
        RawObservation("st_ood_s2", {"rho_f": 1.2,     "vel": 0.05,   "diam": 0.001,  "visc": 1.8e-5, "grav": 9.8}, safe=True),
        RawObservation("st_ood_f1", {"rho_f": 13600.0, "vel": 0.02,   "diam": 0.001,  "visc": 0.0015, "grav": 9.8}, safe=False),
        RawObservation("st_ood_f2", {"rho_f": 1.2,     "vel": 1.5,    "diam": 0.002,  "visc": 1.8e-5, "grav": 9.8}, safe=False),
    ]
    disc = DimensionalNullspaceDiscoverer(lean_dir=lean_dir, output_dir=tmp_path / "unseen_lean")
    res = disc.discover(
        "unseen_reynolds_sphere",
        unseen_vars,
        unseen_train,
        ood_observations=unseen_ood,
        verify_lean=True,
        run_vacq=True,
    )
    assert res.train_quarantined_count == 1
    assert res.nullspace.matrix_rank == 3 and res.nullspace.nullity == 2
    assert res.total_candidates_evaluated >= 20
    assert res.decoy_candidates_evaluated >= 4
    assert res.firewall["passed"] is True, f"Unseen 5th-domain Firewall failed: {res.firewall}"
    assert res.firewall["lean_compiled"] is True
    assert res.firewall["axioms_clean"] is True
    assert res.firewall["z3_phase1_sat"] is True and res.firewall["z3_phase2_unsat"] is True
    assert res.firewall["vacq_rejected"] is True
    assert res.firewall["junk_linter_clean"] is True
    assert res.ood_metrics is not None
    assert res.ood_metrics["false_pass_rate"] == 0.0
    assert res.ood_metrics["feasible_recall"] == 1.0


def test_v03_symbolic_discovery_sealed_artifact_audit(repo_root: Path) -> None:
    """Audit `v03_symbolic_and_retraction_sealed.json` dimensional-discovery pillar offline."""
    results_dir = repo_root / "benchmarks" / "results"
    master = json.loads((results_dir / "arena_master_manifest_sealed.json").read_text(encoding="utf-8"))
    pinned_pubkey = master["receipt"]["public_key_hex"]

    sym_path = results_dir / "v03_symbolic_and_retraction_sealed.json"
    rep = verify_file(sym_path, expected_public_key_hex=pinned_pubkey)
    assert rep.valid, f"v03_symbolic_and_retraction_sealed.json invalid: {rep.errors}"

    doc = json.loads(sym_path.read_text(encoding="utf-8"))
    disc = doc["payload"]["dimensional_nullspace_discovery"]
    assert disc["zero_hardcoded_domain_logic"] is True

    expected_suites = ("solid_mechanics", "cantilever_beam", "nonlinear_photonics", "thermo_fluids")
    for sname in expected_suites:
        sd = disc["suites"][sname]
        ns_live = compute_dimensional_nullspace(build_si_variable_table(sname))
        assert sd["nullspace"]["matrix_rank"] == ns_live.matrix_rank
        assert sd["nullspace"]["nullity"] == ns_live.nullity
        assert sd["nullspace"]["rank_nullity_verified"] is True
        assert sd["nullspace"]["kernel_orthogonality_verified"] is True
        assert [b["formula"] for b in sd["nullspace"]["basis_groups"]] == [
            b.formula for b in ns_live.basis_groups
        ]
        assert sd["total_candidates_evaluated"] >= 20
        assert sd["decoy_candidates_evaluated"] >= 10
        assert sd["selected_law"]["is_decoy"] is False
        assert sd["selected_law"]["train_fp"] == 0 and sd["selected_law"]["train_fn"] == 0
        fw = sd["firewall"]
        assert fw["passed"] is True
        assert fw["lean_compiled"] is True and fw["axioms_clean"] is True
        assert fw["z3_phase1_sat"] is True and fw["z3_phase2_unsat"] is True
        assert fw["vacq_rejected"] is True and fw["junk_linter_clean"] is True
        om = sd["ood_metrics"]
        assert om["false_pass_rate"] == 0.0
        assert om["feasible_recall"] >= 0.85

    pooled = disc["pooled_ood_summary"]
    assert pooled["suites_count"] == 4
    assert pooled["total_ood_specs"] == 71
    assert pooled["false_pass_rate"] == 0.0
    assert pooled["fp_unsafe"] == 0
    assert pooled["all_firewall_passed"] is True
    assert pooled["total_candidates_evaluated"] >= 2000


# ---------------------------------------------------------------------------
# Pillar 2: Brutal Statistical & Layout Audit of High-Power qLDPC v0.3 Showdown
# ---------------------------------------------------------------------------


def test_qldpc_v03_showdown_layout_control_bravyi_and_exact_statistics(repo_root: Path) -> None:
    """Audit `qldpc_v03_showdown_sealed.json` + live Stim circuit layout identity, IBM Bravyi
    Nature 2024 schedule distances, Wilson 95% CIs, Fisher + Holm p-values, and `tropidist` census."""
    results_dir = repo_root / "benchmarks" / "results"
    master = json.loads((results_dir / "arena_master_manifest_sealed.json").read_text(encoding="utf-8"))
    pinned_pubkey = master["receipt"]["public_key_hex"]

    q_path = results_dir / "qldpc_v03_showdown_sealed.json"
    rep = verify_file(q_path, expected_public_key_hex=pinned_pubkey)
    assert rep.valid, f"qldpc_v03_showdown_sealed.json invalid: {rep.errors}"

    # 1. Live verification of exact IBM Bravyi Nature 2024 schedule & strictly identical layout
    #    (qubit/detector/observable/gate/noise counts) across ALL 6 schedules under BOTH noise models!
    assert BRAVYI_NATURE2024_SCHEDULE == ((6, 2, 7), (4, 3, 5), (3, 4, 5), (1, 6, 2))
    for nm in ("uniform", "si1000"):
        sigs = {}
        for sname, sc, _ in SHOWDOWN_SCHEDULES:
            assert verify_depth7_schedule(sc)["valid"], f"Schedule {sname} failed depth-7 CSS check"
            circ = build_bb_sync_circuit("gross_144", 0.003, rounds=12, schedule=sc, noise_model=nm)
            gate_counts: dict[str, int] = {}
            for inst in circ:
                gate_counts[inst.name] = gate_counts.get(inst.name, 0) + len(inst.targets_copy())
            sigs[sname] = (circ.num_qubits, circ.num_detectors, circ.num_observables, gate_counts)
        ref_sig = next(iter(sigs.values()))
        for sname, sig in sigs.items():
            assert sig == ref_sig, f"Layout confound detected for {sname} under {nm}!"

    # 2. Live noiseless check + live Stim ISD-2 distance verification on bb_72 + time-ordered Pi_hook_TO
    verify_noiseless_circuit("bb_72", rounds=6, schedule=BRAVYI_NATURE2024_SCHEDULE, shots=50)
    verify_noiseless_circuit("bb_72", rounds=6, schedule=SEAMFORGE_V03_OPT_SCHEDULE, shots=50)
    isd_ibm = measure_stim_dem_distance_isd2("bb_72", BRAVYI_NATURE2024_SCHEDULE, rounds=6, n_trials=150)
    isd_def = measure_stim_dem_distance_isd2("bb_72", DEFAULT_DEPTH7_SCHEDULE, rounds=6, n_trials=150)
    isd_opt = measure_stim_dem_distance_isd2("bb_72", SEAMFORGE_V03_OPT_SCHEDULE, rounds=6, n_trials=150)
    assert isd_ibm["verified_d_circ_ub"] == 6 and isd_ibm["witness_det_flips"] == 0
    assert isd_def["verified_d_circ_ub"] == 3 and isd_def["witness_det_flips"] == 0
    assert isd_opt["verified_d_circ_ub"] == 6 and isd_opt["witness_det_flips"] == 0
    assert evaluate_time_ordered_pi_zero("bb_72", BRAVYI_NATURE2024_SCHEDULE) is True
    assert evaluate_time_ordered_pi_zero("gross_144", BRAVYI_NATURE2024_SCHEDULE) is True
    assert evaluate_time_ordered_pi_zero("gross_144", SEAMFORGE_V03_OPT_SCHEDULE) is True
    assert evaluate_time_ordered_pi_zero("gross_144", DEFAULT_DEPTH7_SCHEDULE) is False
    assert evaluate_time_ordered_pi_zero("gross_144", DOUBLE_KILLER_SCHEDULE) is False

    # 3. Audit sealed Part 1 distances (IBM Bravyi Nature 2024 exact: 6, 8, 10)
    doc = json.loads(q_path.read_text(encoding="utf-8"))
    payload = doc["payload"]
    brav = payload["part1_bravyi_and_distance_audit"]["bravyi_nature2024_verification"]
    assert brav["bb_72"]["stim_isd2_ub"] == 6 and brav["bb_72"]["tropidist_exact_d_Z"] == 6
    assert brav["bb_108"]["stim_isd2_ub"] == 8 and brav["bb_108"]["tropidist_exact_d_Z"] == 8
    assert brav["gross_144"]["stim_isd2_ub"] == 10 and brav["gross_144"]["tropidist_exact_d_Z"] == 10

    # 4. Audit sealed Part 2 `tropidist` 360-X-order & 8,496-schedule false-reject census
    c2 = payload["part2_tropidist_false_reject_census"]
    assert c2["total_valid_depth7_schedules"] == 8496
    assert c2["unique_depth7_x_orders"] == 360
    for cn in ("bb_72", "bb_90", "bb_108", "gross_144", "two_gross_288"):
        cc = c2["per_code_census"][cn]
        assert cc["x_orders_360"]["pi_hook_static_pass"] + cc["x_orders_360"]["pi_hook_static_fail"] == 360
        assert cc["all_8496_schedules"]["pi_hook_static_pass"] + cc["all_8496_schedules"]["pi_hook_static_fail"] == 8496
        assert cc["all_8496_schedules"]["pi_hook_time_ordered_pass"] + cc["all_8496_schedules"]["pi_hook_time_ordered_fail"] == 8496
        if "tropidist_exact_ground_truth" in cc:
            gt = cc["tropidist_exact_ground_truth"]
            assert sum(gt["exact_hist_d_Z"].values()) == 8496
            assert sum(gt["static_pi_hook"]["pass_by_d_Z"].values()) == cc["all_8496_schedules"]["pi_hook_static_pass"]
            assert sum(gt["static_pi_hook"]["fail_by_d_Z"].values()) == cc["all_8496_schedules"]["pi_hook_static_fail"]
            assert sum(gt["time_ordered_pi_hook_TO"]["pass_by_d_Z"].values()) == cc["all_8496_schedules"]["pi_hook_time_ordered_pass"]
            assert sum(gt["time_ordered_pi_hook_TO"]["fail_by_d_Z"].values()) == cc["all_8496_schedules"]["pi_hook_time_ordered_fail"]

    # Confirm honest false-reject reporting on gross_144 (static 49.53% vs time-ordered 0.00%)
    gross_gt = c2["per_code_census"]["gross_144"]["tropidist_exact_ground_truth"]
    assert gross_gt["static_pi_hook"]["catch_rate_on_worst_d_Z"]["rate"] == 1.0
    assert gross_gt["static_pi_hook"]["false_reject_on_optimal_min_dZ_dX"]["rejected"] == 212
    assert gross_gt["static_pi_hook"]["false_reject_on_optimal_min_dZ_dX"]["total_optimal"] == 428
    assert gross_gt["time_ordered_pi_hook_TO"]["false_reject_on_optimal_min_dZ_dX"]["rejected"] == 0
    assert gross_gt["time_ordered_pi_hook_TO"]["precision_all_rejected_strictly_degraded"]["precision"] == 1.0
    assert all(x["exact_match"] for x in c2["bb_72_stratified_live_stim_audit"])

    # 5. Independently recompute ALL high-power Monte Carlo statistics across all 10 regimes!
    mc = payload["part3_high_power_mc_showdown"]
    regimes = mc["regimes"]
    assert len(regimes) == 10
    noise_seen = {r["noise_model"] for r in regimes.values()}
    assert noise_seen == {"uniform", "si1000"}

    total_shots_recomp = 0
    fam_records: dict[str, list[dict]] = {
        "vs_PINFORGE_DEFAULT": [],
        "vs_IBM_BRAVYI_NATURE2024": [],
        "vs_DOUBLE_KILLER": [],
    }
    global_records: list[dict] = []

    for rkey, rdata in regimes.items():
        shots = int(rdata["shots"])
        rounds = int(rdata["rounds"])
        code = rdata["code"]
        assert shots >= 15000, f"Regime {rkey} underpowered ({shots} < 15000)"
        if code == "bb_108":
            assert shots >= 25000
        if code == "gross_144":
            assert shots >= 15000

        arms = rdata["arms"]
        assert set(arms.keys()) == {s[0] for s in SHOWDOWN_SCHEDULES}
        for sname, a in arms.items():
            k, n = int(a["block_errors"]), int(a["shots"])
            assert n == shots
            total_shots_recomp += n
            p_l = k / n
            assert abs(a["p_L"] - p_l) < 1e-7
            ci_lo, ci_hi = wilson_ci_95(k, n)
            assert abs(a["wilson_95_ci"][0] - ci_lo) < 1e-7
            assert abs(a["wilson_95_ci"][1] - ci_hi) < 1e-7
            assert abs(a["p_L_per_round"] - per_round_rate(p_l, rounds)) < 1e-7

        for fam, ref_name in (
            ("vs_PINFORGE_DEFAULT", "PINFORGE_DEFAULT"),
            ("vs_IBM_BRAVYI_NATURE2024", "IBM_BRAVYI_NATURE2024"),
            ("vs_DOUBLE_KILLER", "DOUBLE_KILLER"),
        ):
            ref = arms[ref_name]
            for sname, comp in rdata["comparisons"][fam].items():
                arm = arms[sname]
                _, pv = fisher_exact(
                    [
                        [ref["block_errors"], ref["shots"] - ref["block_errors"]],
                        [arm["block_errors"], arm["shots"] - arm["block_errors"]],
                    ],
                    alternative="two-sided",
                )
                assert abs(comp["fisher_p_two_sided"] - pv) < 1e-11, (
                    f"Fisher p mismatch on {rkey} {fam} {sname}"
                )
                fam_records[fam].append(comp)
                global_records.append(comp)

    assert total_shots_recomp == mc["total_shots_decoded"] == 1_350_000
    for fam, recs in fam_records.items():
        adj = holm_bonferroni([r["fisher_p_two_sided"] for r in recs])
        for r, a_p in zip(recs, adj):
            assert abs(r["holm_p_family"] - a_p) < 1e-11
            assert r["significant_holm_0_05"] == (a_p < 0.05)

    g_adj = holm_bonferroni([r["fisher_p_two_sided"] for r in global_records])
    for r, g_p in zip(global_records, g_adj):
        assert abs(r["holm_p_global"] - g_p) < 1e-11
        assert r["significant_holm_global_0_05"] == (g_p < 0.05)


# ---------------------------------------------------------------------------
# Pillar 3: Brutal Audit of SymmetryRetraction.lean & 4-Stage Retraction Loop
# ---------------------------------------------------------------------------


def test_symmetry_retraction_lean_live_build_axioms_z3_vacq_linter(lean_dir: Path) -> None:
    """Verify `lake build` exits 0 with 0 warnings across all 8 modules (73 theorems),
    and audit `SymmetryRetraction.lean` live through `#print axioms`, Two-Phase Z3,
    4/4 opaque `VacQ`, and junk linter."""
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
    assert "warning:" not in combined.lower(), f"lake build emitted warnings:\n{combined}"

    seamforge_lean_dir = lean_dir / "SeamForge"
    lean_files = sorted(seamforge_lean_dir.glob("*.lean"))
    assert len(lean_files) == 8, f"Expected 8 Lean modules in v0.3, found {[f.name for f in lean_files]}"

    sym_file = seamforge_lean_dir / "SymmetryRetraction.lean"
    assert sym_file.is_file()
    raw_src = sym_file.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw_src)
    assert not re.search(r"\b(sorry|admit|native_decide|implemented_by)\b", clean)
    assert not re.search(r"^\s*axiom\s+", clean, re.MULTILINE)
    assert "obstructs := fun _ hnot => hnot" not in clean

    # Layer 3: Static junk linter
    lint_res = lint_lean_file(sym_file)
    assert lint_res.passed, f"Junk linter failed on SymmetryRetraction.lean: {lint_res.violations}"

    # Layer 1: Live `lake env lean` + `#print axioms`
    comp_res = verify_lean_file(sym_file, lean_dir, run_lean=True, timeout_s=120.0)
    assert comp_res.passed and comp_res.exit_code == 0, f"Comparator failed: {comp_res.errors}"
    assert len(comp_res.forbidden_axioms) == 0
    assert len(comp_res.axioms_by_theorem) == 12
    for thm, ax in comp_res.axioms_by_theorem.items():
        assert set(ax).issubset(PERMITTED_AXIOMS), f"Forbidden axioms in {thm}: {ax}"

    # Layer 2a: Two-Phase Z3 (`SAT -> UNSAT`) on 2nd-order compressible obstruction
    Em, sig, nu, ay, pg, ch, Ksq = z3.Reals("Em sig nu ay pg ch Ksq")
    mu_eff = (Em / (2 * (1 + nu))) * (1 + 2 * ay * pg * ch)
    inv_2nd = (mu_eff / sig) * (mu_eff / sig + 1) * pg * ch
    z3_res = check_z3_two_phase(
        {"Em": Em, "sig": sig, "nu": nu, "ay": ay, "pg": pg, "ch": ch, "Ksq": Ksq},
        [
            Em > 0, sig > 0, nu >= 0, nu <= z3.Q(1, 2), ay >= 0,
            pg > 0, ch >= 0, Ksq > 0,
            inv_2nd <= 1 / Ksq,
        ],
        mu_eff * (Ksq * pg * ch) * (mu_eff + sig) <= sig * sig,
        timeout_ms=5000,
    )
    assert z3_res.passed and z3_res.phase1_status == "sat" and z3_res.phase2_status == "unsat"

    # Layer 2b: Live opaque `VacQ` on core SymmetryRetraction theorems
    for thm in (
        "compressible_yeoh_obstruction",
        "compressible_yeoh_safe_regime",
        "second_order_monotonic_non_harm_incompressible",
        "symmetry_breaking_first_order_false_pass_exists",
    ):
        vr = check_lean_vacq(raw_src, thm, lean_dir, timeout_s=60.0, run_exfalso_probe=True)
        assert vr.passed and not vr.vacuous, f"VacQ failed on {thm}: {vr.details}"


def test_symmetry_retraction_live_compressible_fem_and_sealed_4stage_loop(repo_root: Path) -> None:
    """Live spot-check of `CompressibleNeoHookeanOracle` Tier-C qualification + full audit of
    the 4-stage Symmetry-Breaking Retraction Loop and 0.0% Monotonic Non-Harm."""
    # 1. Live Tier-C Compressible Q4 FEM spot-checks (1 Stage-1 false-pass breach + 1 truly safe)
    comp_oracle = CompressibleNeoHookeanOracle()
    ood_by_id = {s.spec_id: s for s in comp_oracle.ood_catalog()}

    fail_spec = ood_by_id["comp_ood_cork_rubber_nu10"]
    fail_res = comp_oracle.evaluate(fail_spec, qualify=True)
    assert fail_res.qualified is True and fail_res.evidence_tier == "C"
    assert fail_res.mesh_convergence_error < 0.20
    assert fail_res.observables["max_J3"] > 1.05  # genuine volumetric compressibility (J != 1)
    assert fail_res.witness["Pi_nh_chord_1st"] <= float(V02_INCOMPRESSIBLE_TAU)  # 1st-order Lean PASS
    assert fail_res.passed is False  # Compressible FEM FAIL -> genuine Stage-1 symmetry break!
    assert fail_res.witness["Pi_nh_chord_2nd"] > float(V02_INCOMPRESSIBLE_TAU)   # 2nd-order catches it!

    safe_spec = ood_by_id["comp_ood_acoustic_rub_nu40"]
    safe_res = comp_oracle.evaluate(safe_spec, qualify=True)
    assert safe_res.qualified is True and safe_res.evidence_tier == "C"
    assert safe_res.mesh_convergence_error < 0.20
    assert safe_res.passed is True
    assert safe_res.witness["Pi_nh_chord_2nd"] <= float(V02_INCOMPRESSIBLE_TAU)

    # 2. Audit full 4-stage loop in `v03_symbolic_and_retraction_sealed.json`
    sym_path = repo_root / "benchmarks" / "results" / "v03_symbolic_and_retraction_sealed.json"
    doc = json.loads(sym_path.read_text(encoding="utf-8"))
    sr = doc["payload"]["symmetry_breaking_retraction"]

    # Tier-C qualification across 14/14 OOD + 15/15 Train
    fem_q = sr["compressible_fem_qualification"]
    assert fem_q["all_ood_tier_c_qualified"] is True
    assert fem_q["ood_specs_count"] == 14
    assert fem_q["max_ood_mesh_convergence_error"] < 0.20
    assert all(r["qualified"] for r in sr["compressible_ood_runs"])
    assert all(r["qualified"] for r in sr["compressible_train_runs"])

    # Stage 1: Genuine 1st-order symmetry break
    s1 = sr["stage1_first_order_break"]
    assert s1["similarity_broken_confirmed"] is True
    assert s1["false_passes"] == 7 and s1["accepted"] == 14
    assert s1["false_pass_rate"] == 0.5

    # Stage 2: Append-only SalvageLedger retraction
    s2 = sr["stage2_append_only_retraction"]
    assert s2["hash_chain_valid"] is True
    assert s2["retraction_event_kind"] == "RETRACTED_SIMILARITY_BROKEN"
    assert s2["retraction_events_logged"] >= 1
    assert len(s2["trigger_counterexample_seqs"]) == 7

    # Stage 3: 2nd-order upgrade + SymPy nullspace match + Firewall/VacQ PASS
    s3 = sr["stage3_second_order_upgrade"]
    assert s3["tau2_ge_tau1_non_harm_guaranteed"] is True
    assert s3["static_lean_module_audit"]["passed"] is True
    assert s3["static_lean_module_audit"]["theorem_count"] == 12
    assert s3["static_lean_module_audit"]["vacq_all_passed"] is True
    ad = s3["automated_nullspace_discovery"]
    ns_live = compute_dimensional_nullspace(build_compressible_si_variables())
    assert ad["nullspace"]["matrix_rank"] == ns_live.matrix_rank
    assert ad["nullspace"]["nullity"] == ns_live.nullity
    assert ad["total_candidates_evaluated"] >= 20
    assert ad["firewall"]["passed"] is True and ad["firewall"]["vacq_rejected"] is True

    # Stage 4: Zero-shot recovery + 0.0% Monotonic Non-Harm regression
    s4 = sr["stage4_recovery_and_non_harm"]
    assert s4["compressible_ood_2nd_order_theorem"]["false_pass_rate"] == 0.0
    assert s4["compressible_ood_2nd_order_theorem"]["feasible_recall"] == 1.0
    assert s4["compressible_ood_auto_discovered_law"]["false_pass_rate"] == 0.0
    assert s4["compressible_ood_auto_discovered_law"]["feasible_recall"] == 1.0
    assert s4["v02_incompressible_ood_2nd_order_theorem"]["false_pass_rate"] == 0.0
    assert s4["v02_incompressible_ood_2nd_order_theorem"]["feasible_recall"] == 1.0
    assert s4["v02_incompressible_ood_2nd_order_theorem"]["non_harm_gate"]["regression_rate"] == 0.0
    assert s4["v02_incompressible_ood_auto_discovered_law"]["false_pass_rate"] == 0.0
    assert s4["v02_incompressible_ood_auto_discovered_law"]["feasible_recall"] == 1.0
    assert s4["v02_incompressible_ood_auto_discovered_law"]["non_harm_gate"]["regression_rate"] == 0.0
    assert s4["zero_regression_verified"] is True


# ---------------------------------------------------------------------------
# Pillar 4: Master Manifest & Complete 42/42 Offline Receipt Verification
# ---------------------------------------------------------------------------


def test_v03_master_manifest_and_all_42_sealed_receipts_verify_offline(repo_root: Path) -> None:
    """Confirm `arena_master_manifest_sealed.json` cleanly indexes all 7 primary sealed artifacts
    (including both new v0.3.0 receipts) and ALL 42 sealed files/ledgers verify 100% VALID offline."""
    results_dir = repo_root / "benchmarks" / "results"
    master_path = results_dir / "arena_master_manifest_sealed.json"
    master = json.loads(master_path.read_text(encoding="utf-8"))
    payload = master["payload"]
    pinned_pubkey = master["receipt"]["public_key_hex"]

    assert payload["version"] == "0.3.0"
    assert payload["schema"] == "seamforge.arena_master_manifest.v3"

    expected_primary = [
        "formalgen_seam_closure_sealed.json",
        "z3_unknown_ablation_sealed.json",
        "firewall_24_mutation_sealed.json",
        "coarse_mesh_quarantine_sealed.json",
        "arena_6arm_ood_sealed.json",
        "qldpc_v03_showdown_sealed.json",
        "v03_symbolic_and_retraction_sealed.json",
    ]
    for fname in expected_primary:
        fpath = results_dir / fname
        assert fpath.is_file(), f"Missing primary sealed artifact {fname}"
        assert payload["artifact_sha256"][fname] == sha256_hex(fpath.read_bytes()), (
            f"SHA-256 mismatch in master manifest for {fname}"
        )
        doc = json.loads(fpath.read_text(encoding="utf-8"))
        assert payload["artifact_merkle_roots"][fname] == doc["receipt"]["merkle_root_hex"], (
            f"Merkle root mismatch in master manifest for {fname}"
        )

    v03 = payload["v03_hardening_scores"]
    assert v03["lean_v03_module_count"] == 8
    assert v03["lean_v03_static_theorems"] == 73
    assert v03["qldpc_total_mc_shots"] == 1_350_000
    assert v03["symbolic_discovery_ood_fp"] == 0.0
    assert v03["retraction_all_ood_tier_c_qualified"] is True
    assert v03["retraction_stage4_fp_rate"] == 0.0
    assert v03["retraction_incompressible_non_harm_regression"] == 0.0

    # Verify ALL sealed JSONs, append-only JSONL ledgers, and pre-commit manifests offline!
    targets = (
        sorted(results_dir.glob("*_sealed.json"))
        + sorted(results_dir.rglob("salvage_ledger.jsonl"))
        + sorted(results_dir.rglob("precommit_*.json"))
    )
    assert len(targets) == 42, f"Expected 42 sealed v0.3 artifacts/ledgers, found {len(targets)}"
    for path in targets:
        rep = verify_file(path, expected_public_key_hex=pinned_pubkey)
        assert rep.valid, f"Offline receipt check FAILED on {path}: {rep.errors}"
