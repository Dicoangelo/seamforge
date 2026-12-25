"""SeamForge v0.5.0 High-Power Biased-Noise & Coherent-Twirl qLDPC Showdown.

Runs live native C++17 `PinForge-CavityOSD` (`PFv13-Fast`) + `Stim 1.16.0` Monte Carlo
sweeps under strictly identical synchronized measure-and-reset CSS X-memory circuits
comparing:
  - `PINFORGE_DEFAULT`      (d_circ = 3 / 7 / 6 on bb_72 / bb_108 / gross_144)
  - `IBM_BRAVYI_NATURE2024` (d_circ = 6 / 8 / 10)
  - `SEAMFORGE_V03_OPT`     (d_circ = 6 / 10 / 11)

Noise regimes evaluated on the Z-error-limited X-memory sector (`L_X`, X-check DEM):
  1. `biased_eta1`         : Isotropic depolarizing baseline (`eta = p_Z / p_X = 1`)
  2. `biased_eta10`        : Moderate Z-biased Pauli noise (`eta = 10`)
  3. `biased_eta100`       : Strong Z-biased Pauli noise (`eta = 100`)
  4. `coherent_theta0.02`  : Pauli-twirled coherent Z over-rotation (`theta = 0.02 rad`, `p_coh = sin^2(0.01)`)
  5. `coherent_theta0.04`  : Pauli-twirled coherent Z over-rotation (`theta = 0.04 rad`, `p_coh = sin^2(0.02)`)

Computes exact Wilson 95% confidence intervals, two-sided Fisher exact p-values, and
step-down Holm-Bonferroni FWER-adjusted p-values (honestly reporting wins, ties, and
losses), seals the full dataset with RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle root,
and verifies offline via `verify_file`.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import math
from pathlib import Path
import platform
import sys
import time
from typing import Any

import numpy as np
from scipy.stats import fisher_exact
import stim

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

PINFORGE_ROOT = Path("/Users/dicoangelo/projects/apps/pinforge")
if str(PINFORGE_ROOT) not in sys.path:
    sys.path.insert(0, str(PINFORGE_ROOT))

from seamforge.benchmarks.run_qldpc_v03_showdown import (  # noqa: E402
    BRAVYI_NATURE2024_SCHEDULE,
    PINFORGE_FAST_CFG,
    PINNED_KEYPAIR_SEED,
    SEAMFORGE_V03_OPT_SCHEDULE,
    holm_bonferroni,
    per_round_rate,
    wilson_ci_95,
)
from seamforge.physics.qldpc_hooks import (  # noqa: E402
    BB_CODE_SPECS,
    DEFAULT_DEPTH7_SCHEDULE,
    build_bb_code,
    verify_depth7_schedule,
)
from seamforge.receipts.merkle_ed25519 import (  # noqa: E402
    Ed25519KeyPair,
    seal_file,
    verify_file,
)
from seamforge.tools import _build_stim_noise_params  # noqa: E402

try:
    from pinforge.native import (
        cpp_available,
        native_info,
        relay_bp_ensemble_osd_v13_batch,
    )
except ImportError:
    cpp_available = lambda: False  # noqa: E731
    native_info = lambda: {"available": False}  # noqa: E731
    relay_bp_ensemble_osd_v13_batch = None

PINNED_KEY_ID_V05 = "seamforge-qldpc-v0.5.0-biased"
DEFAULT_OUTPUT_PATH = REPO_ROOT / "benchmarks" / "results" / "qldpc_v05_biased_sealed.json"

V05_SCHEDULES: list[tuple[str, tuple[tuple[int, int, int], ...], str]] = [
    (
        "PINFORGE_DEFAULT",
        DEFAULT_DEPTH7_SCHEDULE,
        "PinForge v0.2 default depth-7 schedule (d_circ = 3/7/6, Pi_hook_TO > 0)",
    ),
    (
        "IBM_BRAVYI_NATURE2024",
        BRAVYI_NATURE2024_SCHEDULE,
        "Exact IBM Bravyi et al. Nature 2024 depth-7 schedule (d_circ = 6/8/10, Pi_hook_TO = 0)",
    ),
    (
        "SEAMFORGE_V03_OPT",
        SEAMFORGE_V03_OPT_SCHEDULE,
        "SeamForge v0.3 zero-mid-circuit-idle optimal schedule (d_circ = 6/10/11, Pi_hook_TO = 0)",
    ),
]

V05_NOISE_REGIMES: list[dict[str, Any]] = [
    {
        "tag": "biased_eta1",
        "noise_model": "biased",
        "bias_eta": 1.0,
        "coherent_theta": 0.0,
        "label": "Isotropic Depolarizing Baseline (eta = 1)",
    },
    {
        "tag": "biased_eta10",
        "noise_model": "biased",
        "bias_eta": 10.0,
        "coherent_theta": 0.0,
        "label": "Z-Biased Pauli Noise (eta = 10)",
    },
    {
        "tag": "biased_eta100",
        "noise_model": "biased",
        "bias_eta": 100.0,
        "coherent_theta": 0.0,
        "label": "Strong Z-Biased Pauli Noise (eta = 100)",
    },
    {
        "tag": "coherent_theta0.02",
        "noise_model": "coherent-twirl",
        "bias_eta": 1.0,
        "coherent_theta": 0.02,
        "label": "Pauli-Twirled Coherent Z Over-Rotation (theta = 0.02 rad)",
    },
    {
        "tag": "coherent_theta0.04",
        "noise_model": "coherent-twirl",
        "bias_eta": 1.0,
        "coherent_theta": 0.04,
        "label": "Pauli-Twirled Coherent Z Over-Rotation (theta = 0.04 rad)",
    },
]


def _log(msg: str) -> None:
    ts = datetime.now(timezone.utc).strftime("%H:%M:%S")
    print(f"[{ts} UTC] {msg}", flush=True)


def build_bb_sync_x_memory_circuit(
    code_name: str,
    p: float,
    *,
    rounds: int,
    schedule: tuple[tuple[int, int, int], ...],
    noise_model: str = "biased",
    bias_eta: float = 1.0,
    coherent_theta: float = 0.0,
) -> tuple[stim.Circuit, dict[str, Any] | None]:
    """Build synchronized measure-and-reset depth-7 BB CSS X-memory Stim circuit.

    Evaluates the Z-error-sensitive logical observable `L_X` (detected by X-checks `H_X`)
    under exact Z-biased (`eta = p_Z / p_X`) or Pauli-twirled coherent Z over-rotation
    (`p_coh_Z = sin^2(theta / 2)`) circuit-level noise using the identical synchronized
    layout across every schedule (zero layout confound).
    """
    sv = verify_depth7_schedule(schedule)
    if not sv["valid"]:
        raise ValueError(f"Invalid depth-7 schedule: {sv['reason']}")

    code = build_bb_code(code_name)
    lm = code.l_dim * code.m_dim
    l_q = list(range(lm))
    r_q = list(range(lm, 2 * lm))
    x_anc = list(range(2 * lm, 3 * lm))
    z_anc = list(range(3 * lm, 4 * lm))
    data_q = l_q + r_q
    all_q = list(range(4 * lm))

    noisy = (float(p) > 0.0) or (float(coherent_theta) > 0.0)
    noise_params: dict[str, Any] | None = None
    if noisy:
        noise_params = _build_stim_noise_params(
            noise_model,
            physical_error_rate=float(p),
            bias_eta=float(bias_eta),
            coherent_theta=float(coherent_theta),
        )
        p1 = noise_params["p1_gate"]
        p2 = noise_params["p2_gate"]
        p_rx = float(noise_params["p_reset_x"])
        p_rz = float(noise_params["p_reset_z"])
        p_mx = float(noise_params["p_meas_x"])
        p_mz = float(noise_params["p_meas_z"])
        p1_str = f"{p1[0]:.10g},{p1[1]:.10g},{p1[2]:.10g}"
        p2_str = ",".join(f"{v:.10g}" for v in p2)
    else:
        p_rx = p_rz = p_mx = p_mz = 0.0
        p1_str = p2_str = ""

    t_xa, t_xb, t_zb, t_za = schedule
    layer_ops: dict[int, list[tuple[str, int]]] = {step: [] for step in range(1, 8)}
    for idx, step in enumerate(t_xa):
        layer_ops[int(step)].append(("XA", idx))
    for idx, step in enumerate(t_xb):
        layer_ops[int(step)].append(("XB", idx))
    for idx, step in enumerate(t_zb):
        layer_ops[int(step)].append(("ZB", idx))
    for idx, step in enumerate(t_za):
        layer_ops[int(step)].append(("ZA", idx))

    s_data = " ".join(map(str, data_q))
    s_x = " ".join(map(str, x_anc))
    s_z = " ".join(map(str, z_anc))

    layer_strs: list[tuple[str, str]] = []
    for step in range(1, 8):
        pairs: list[int] = []
        busy: set[int] = set()
        for kind, idx in layer_ops[step]:
            for i in range(lm):
                if kind == "XA":
                    ctrl, tgt = x_anc[i], l_q[code.a_map[idx][i]]
                elif kind == "XB":
                    ctrl, tgt = x_anc[i], r_q[code.b_map[idx][i]]
                elif kind == "ZB":
                    ctrl, tgt = l_q[code.bt_map[idx][i]], z_anc[i]
                else:
                    ctrl, tgt = r_q[code.at_map[idx][i]], z_anc[i]
                pairs.append(ctrl)
                pairs.append(tgt)
                busy.add(ctrl)
                busy.add(tgt)
        if len(pairs) != len(busy):
            raise RuntimeError(f"Qubit collision in CNOT layer {step}")
        idle = [q for q in all_q if q not in busy]
        layer_strs.append((" ".join(map(str, pairs)), " ".join(map(str, idle))))

    lines: list[str] = [f"RX {s_data}"]
    if noisy and p_rz > 0.0:
        lines.append(f"Z_ERROR({p_rz:.10g}) {s_data}")
    lines.append("TICK")

    for t in range(int(rounds)):
        lines.append(f"RX {s_x}")
        lines.append(f"R {s_z}")
        if noisy:
            if p_rz > 0.0:
                lines.append(f"Z_ERROR({p_rz:.10g}) {s_x}")
            if p_rx > 0.0:
                lines.append(f"X_ERROR({p_rx:.10g}) {s_z}")
            lines.append(f"PAULI_CHANNEL_1({p1_str}) {s_data}")

        for s_pairs, s_idle in layer_strs:
            lines.append("TICK")
            lines.append(f"CX {s_pairs}")
            if noisy:
                lines.append(f"PAULI_CHANNEL_2({p2_str}) {s_pairs}")
                if s_idle:
                    lines.append(f"PAULI_CHANNEL_1({p1_str}) {s_idle}")

        lines.append("TICK")
        if noisy:
            if p_mz > 0.0:
                lines.append(f"Z_ERROR({p_mz:.10g}) {s_x}")
            if p_mx > 0.0:
                lines.append(f"X_ERROR({p_mx:.10g}) {s_z}")
            lines.append(f"PAULI_CHANNEL_1({p1_str}) {s_data}")
        lines.append(f"MX {s_x}")
        lines.append(f"M {s_z}")

        for i in range(lm):
            rec_x = -(2 * lm - i)
            if t == 0:
                lines.append(f"DETECTOR rec[{rec_x}]")
            else:
                lines.append(f"DETECTOR rec[{rec_x}] rec[{rec_x - 2 * lm}]")
        if t > 0:
            for i in range(lm):
                rec_z = -(lm - i)
                lines.append(f"DETECTOR rec[{rec_z}] rec[{rec_z - 2 * lm}]")
        lines.append("TICK")

    if noisy and p_mz > 0.0:
        lines.append(f"Z_ERROR({p_mz:.10g}) {s_data}")
    lines.append(f"MX {s_data}")

    for i in range(lm):
        supp = [int(q) for q in np.nonzero(code.H_X[i])[0]]
        tgts = " ".join(f"rec[{-(2 * lm - q)}]" for q in supp)
        lines.append(f"DETECTOR {tgts} rec[{-(2 * lm + (2 * lm - i))}]")

    for li in range(code.k):
        supp = [int(q) for q in np.nonzero(code.L_X[li])[0]]
        tgts = " ".join(f"rec[{-(2 * lm - q)}]" for q in supp)
        lines.append(f"OBSERVABLE_INCLUDE({li}) {tgts}")

    return stim.Circuit("\n".join(lines)), noise_params


def compile_x_sector_dem(
    circ: stim.Circuit,
    lm: int,
    rounds: int,
) -> dict[str, Any]:
    """Compile exact CSS X-check sector DEM into CSR + bitpacked uint64 arrays."""
    dem_full = circ.detector_error_model(
        decompose_errors=False, approximate_disjoint_errors=True
    ).flattened()
    x_dets = list(range(lm))
    pos = lm
    for _ in range(1, rounds):
        x_dets.extend(range(pos, pos + lm))
        pos += 2 * lm
    x_dets.extend(range(pos, pos + lm))
    det_map = {d: i for i, d in enumerate(x_dets)}
    n_det = len(x_dets)

    merged: dict[tuple[frozenset[int], int], float] = {}
    for inst in dem_full:
        if inst.type != "error":
            continue
        prob = float(inst.args_copy()[0])
        if prob <= 0.0:
            continue
        dets: set[int] = set()
        obs_m = 0
        for tgt in inst.targets_copy():
            if tgt.is_relative_detector_id():
                vid = det_map.get(int(tgt.val))
                if vid is not None:
                    if vid in dets:
                        dets.remove(vid)
                    else:
                        dets.add(vid)
            elif tgt.is_logical_observable_id():
                obs_m ^= 1 << int(tgt.val)
        if not dets:
            continue
        ekey = (frozenset(dets), obs_m)
        prev = merged.get(ekey)
        merged[ekey] = prob if prev is None else prev * (1.0 - prob) + prob * (1.0 - prev)

    keys = list(merged.keys())
    n_err = len(keys)
    probs = np.clip(np.array([merged[k] for k in keys], dtype=np.float64), 1e-12, 0.5 - 1e-12)
    prior_llr = np.log((1.0 - probs) / probs).astype(np.float32)
    obs_mask = np.array([k[1] for k in keys], dtype=np.uint64)

    c_counts = np.zeros(n_det, dtype=np.int32)
    v_cptr = np.zeros(n_err + 1, dtype=np.int32)
    tot_edges = 0
    for ei, (dfs, _) in enumerate(keys):
        tot_edges += len(dfs)
        v_cptr[ei + 1] = tot_edges
        for d in dfs:
            c_counts[d] += 1

    c_ptr = np.zeros(n_det + 1, dtype=np.int32)
    np.cumsum(c_counts, out=c_ptr[1:])
    c_cur = c_ptr[:-1].copy()

    c_idx = np.empty(tot_edges, dtype=np.int32)
    edge_v = np.empty(tot_edges, dtype=np.int32)
    v_checks = np.empty(tot_edges, dtype=np.int32)
    n_words = max(1, (n_det + 63) // 64)
    H_cols_bp = np.zeros((n_err, n_words), dtype=np.uint64)

    k_edge = 0
    for ei, (dfs, _) in enumerate(keys):
        for d in sorted(dfs):
            edge_v[k_edge] = ei
            v_checks[k_edge] = d
            p_i = int(c_cur[d])
            c_idx[p_i] = k_edge
            c_cur[d] = p_i + 1
            H_cols_bp[ei, d >> 6] |= np.uint64(1) << np.uint64(d & 63)
            k_edge += 1

    return {
        "n_det": n_det,
        "n_err": n_err,
        "prior_llr": prior_llr,
        "obs_mask": obs_mask,
        "c_ptr": c_ptr,
        "c_idx": c_idx,
        "edge_v": edge_v,
        "v_cptr": v_cptr,
        "v_checks": v_checks,
        "H_cols_bp": H_cols_bp,
        "base_order": np.arange(n_det, dtype=np.int32),
        "x_det_indices": np.array(x_dets, dtype=np.int32),
    }


def _compare_pair(ref: dict[str, Any], arm: dict[str, Any]) -> dict[str, Any]:
    k_r, n_r = int(ref["block_errors"]), int(ref["shots"])
    k_a, n_a = int(arm["block_errors"]), int(arm["shots"])
    p_r = float(ref["p_L"])
    p_a = float(arm["p_L"])
    _, p_val = fisher_exact([[k_r, n_r - k_r], [k_a, n_a - k_a]], alternative="two-sided")

    fold = round(p_r / p_a, 4) if (p_a > 0.0 and p_r > 0.0) else None
    ci_r = ref["wilson_95_ci"]
    ci_a = arm["wilson_95_ci"]
    disjoint = bool((ci_a[1] < ci_r[0]) or (ci_r[1] < ci_a[0]))
    if k_a < k_r:
        direction = "arm_better"
    elif k_a > k_r:
        direction = "ref_better"
    else:
        direction = "exact_tie"
    lb_fold = round(ci_r[0] / ci_a[1], 4) if ci_a[1] > 0.0 else None

    return {
        "ref_errors": k_r,
        "arm_errors": k_a,
        "shots": n_a,
        "fold_reduction_ref_over_arm": fold,
        "conservative_fold_lb_95ci": lb_fold,
        "direction": direction,
        "disjoint_95_ci": disjoint,
        "fisher_p_two_sided": float(p_val),
    }


def eval_x_memory_arm(
    code_name: str,
    rounds: int,
    p: float,
    noise_spec: dict[str, Any],
    schedule: tuple[tuple[int, int, int], ...],
    shots: int,
    *,
    n_threads: int = 8,
    seed: int = 20260501,
) -> dict[str, Any]:
    """Sample live Stim X-memory circuit and decode via 8-thread C++17 PinForge-CavityOSD."""
    if relay_bp_ensemble_osd_v13_batch is None or not cpp_available():
        raise RuntimeError("Native C++17 PinForge-CavityOSD library is unavailable!")

    code = build_bb_code(code_name)
    lm = code.l_dim * code.m_dim
    circ, nparams = build_bb_sync_x_memory_circuit(
        code_name,
        p,
        rounds=rounds,
        schedule=schedule,
        noise_model=str(noise_spec["noise_model"]),
        bias_eta=float(noise_spec["bias_eta"]),
        coherent_theta=float(noise_spec["coherent_theta"]),
    )
    dem = compile_x_sector_dem(circ, lm, rounds)

    t_samp = time.perf_counter()
    sampler = circ.compile_detector_sampler(seed=int(seed))
    dets_full, obs = sampler.sample(int(shots), separate_observables=True)
    dets_x = np.ascontiguousarray(dets_full[:, dem["x_det_indices"]], dtype=np.uint8)
    true_mask = np.zeros(int(shots), dtype=np.uint64)
    for qi in range(obs.shape[1]):
        true_mask |= obs[:, qi].astype(np.uint64) << np.uint64(qi)
    dt_samp = time.perf_counter() - t_samp

    t_dec = time.perf_counter()
    pred_mask, _, stats = relay_bp_ensemble_osd_v13_batch(
        dets_x,
        dem["n_det"],
        dem["n_err"],
        dem["prior_llr"],
        dem["obs_mask"],
        dem["c_ptr"],
        dem["c_idx"],
        dem["edge_v"],
        dem["v_cptr"],
        dem["v_checks"],
        H_cols_bp=dem["H_cols_bp"],
        max_rank=dem["n_det"],
        base_order=dem["base_order"],
        seed=int(seed) + 29,
        n_threads=int(n_threads),
        **PINFORGE_FAST_CFG,
    )
    dt_dec = time.perf_counter() - t_dec

    errs = int(np.sum(pred_mask != true_mask))
    p_L = float(errs) / float(shots)
    ci_lo, ci_hi = wilson_ci_95(errs, int(shots))
    p_L_rd = per_round_rate(p_L, rounds)
    rd_lo = per_round_rate(ci_lo, rounds)
    rd_hi = per_round_rate(ci_hi, rounds)

    return {
        "block_errors": errs,
        "shots": int(shots),
        "p_L": round(p_L, 8),
        "wilson_95_ci": [round(ci_lo, 8), round(ci_hi, 8)],
        "p_L_per_round": round(p_L_rd, 8),
        "p_L_per_round_95_ci": [round(rd_lo, 8), round(rd_hi, 8)],
        "n_det_x": int(dem["n_det"]),
        "n_err_x": int(dem["n_err"]),
        "sample_s": round(dt_samp, 3),
        "decode_s": round(dt_dec, 3),
        "us_per_shot": round(dt_dec * 1e6 / float(shots), 2),
        "eta_effective": nparams["eta_effective"] if nparams else None,
        "p_coherent_z": round(float(nparams["p_coherent_z"]), 10) if nparams else 0.0,
        "decoder_stats": {str(k): int(v) for k, v in stats.items()} if isinstance(stats, dict) else {},
    }


def run_biased_coherent_showdown(
    *,
    n_threads: int = 8,
    quick: bool = False,
) -> dict[str, Any]:
    """Execute full biased-noise (eta=1,10,100) + coherent-twirl (theta=0.02,0.04) sweep."""
    if not cpp_available():
        raise RuntimeError("Native C++17 PinForge-CavityOSD library is unavailable!")

    t_all = time.perf_counter()

    # Code matrix: (code_name, rounds, base_p, shots_per_arm)
    # Full mode: 5 noise regimes x 3 schedules x (20k + 10k + 10k) = 600,000 total live shots!
    if quick:
        code_configs = [
            ("bb_72", 6, 0.002, 1000),
            ("bb_108", 6, 0.003, 500),
            ("gross_144", 6, 0.003, 500),
        ]
    else:
        code_configs = [
            ("bb_72", 6, 0.002, 20000),
            ("bb_108", 6, 0.003, 10000),
            ("gross_144", 6, 0.003, 10000),
        ]

    # Step 1: Deterministic noiseless verification on every (code, schedule)
    noiseless_checks: dict[str, dict[str, Any]] = {}
    for code_name, rounds, _, _ in code_configs:
        noiseless_checks[code_name] = {}
        for sname, sc, _ in V05_SCHEDULES:
            c0, _ = build_bb_sync_x_memory_circuit(
                code_name, 0.0, rounds=rounds, schedule=sc, noise_model="biased", bias_eta=1.0
            )
            _ = c0.detector_error_model()
            d0, o0 = c0.compile_detector_sampler(seed=2026).sample(64, separate_observables=True)
            df, of = int(d0.sum()), int(o0.sum())
            if df != 0 or of != 0:
                raise RuntimeError(
                    f"Noiseless X-memory verification failed on {code_name}/{sname}: det={df}, obs={of}"
                )
            noiseless_checks[code_name][sname] = {
                "num_qubits": int(c0.num_qubits),
                "num_detectors": int(c0.num_detectors),
                "num_observables": int(c0.num_observables),
                "noiseless_det_flips": df,
                "noiseless_obs_flips": of,
            }
    _log("Verified noiseless determinism (0 det flips, 0 obs flips) across all 9 (code, schedule) circuits.")

    # Step 2: Run Monte Carlo sweeps
    regimes_out: dict[str, Any] = {}
    fam_records: dict[str, list[tuple[str, str, dict[str, Any]]]] = {
        "vs_PINFORGE_DEFAULT": [],
        "vs_IBM_BRAVYI_NATURE2024": [],
    }
    total_shots_decoded = 0
    total_regimes = len(code_configs) * len(V05_NOISE_REGIMES)
    r_counter = 0

    for code_name, rounds, p_val, shots in code_configs:
        for nspec in V05_NOISE_REGIMES:
            r_counter += 1
            rkey = f"{code_name}_R{rounds}_p{p_val:.3f}_{nspec['tag']}"
            _log(
                f"--- Regime {r_counter}/{total_regimes}: {rkey} "
                f"(shots={shots:,}/arm, n_threads={n_threads}) ---"
            )
            arms_out: dict[str, Any] = {}
            for s_idx, (sname, sc, _) in enumerate(V05_SCHEDULES):
                seed = 20260501 + r_counter * 1009 + s_idx * 41
                res = eval_x_memory_arm(
                    code_name,
                    rounds,
                    p_val,
                    nspec,
                    sc,
                    shots,
                    n_threads=n_threads,
                    seed=seed,
                )
                arms_out[sname] = res
                total_shots_decoded += shots
                ci = res["wilson_95_ci"]
                _log(
                    f"  {sname:22s}: errs={res['block_errors']:5d}/{shots:5d} "
                    f"p_L={res['p_L']:.6f} [{ci[0]:.6f}, {ci[1]:.6f}] "
                    f"({res['decode_s']:5.2f}s, {res['us_per_shot']:6.1f} us/shot)"
                )

            comps: dict[str, dict[str, Any]] = {
                "vs_PINFORGE_DEFAULT": {},
                "vs_IBM_BRAVYI_NATURE2024": {},
            }
            ref_def = arms_out["PINFORGE_DEFAULT"]
            ref_ibm = arms_out["IBM_BRAVYI_NATURE2024"]
            for sname, _, _ in V05_SCHEDULES:
                if sname != "PINFORGE_DEFAULT":
                    c_def = _compare_pair(ref_def, arms_out[sname])
                    comps["vs_PINFORGE_DEFAULT"][sname] = c_def
                    fam_records["vs_PINFORGE_DEFAULT"].append((rkey, sname, c_def))
                if sname != "IBM_BRAVYI_NATURE2024":
                    c_ibm = _compare_pair(ref_ibm, arms_out[sname])
                    comps["vs_IBM_BRAVYI_NATURE2024"][sname] = c_ibm
                    fam_records["vs_IBM_BRAVYI_NATURE2024"].append((rkey, sname, c_ibm))

            regimes_out[rkey] = {
                "code": code_name,
                "code_label": str(BB_CODE_SPECS[code_name]["label"]),
                "memory_basis": "X",
                "rounds": int(rounds),
                "p": float(p_val),
                "noise_tag": str(nspec["tag"]),
                "noise_model": str(nspec["noise_model"]),
                "bias_eta": float(nspec["bias_eta"]),
                "coherent_theta": float(nspec["coherent_theta"]),
                "p_coherent_z": round(math.sin(0.5 * float(nspec["coherent_theta"])) ** 2, 10),
                "shots": int(shots),
                "arms": arms_out,
                "comparisons": comps,
            }

    # Step 3: Exact Holm-Bonferroni FWER correction (per family & global)
    all_global_recs: list[dict[str, Any]] = []
    for rec_list in fam_records.values():
        raw_ps = [rec["fisher_p_two_sided"] for _, _, rec in rec_list]
        adj_ps = holm_bonferroni(raw_ps)
        for (_, _, rec), adj_p in zip(rec_list, adj_ps):
            rec["holm_p_family"] = float(adj_p)
            rec["significant_holm_0_05"] = bool(adj_p < 0.05)
            if adj_p < 0.05:
                rec["holm_verdict"] = "win" if rec["direction"] == "arm_better" else "loss"
            else:
                rec["holm_verdict"] = "statistical_tie"
            all_global_recs.append(rec)

    global_adj = holm_bonferroni([r["fisher_p_two_sided"] for r in all_global_recs])
    for rec, gp in zip(all_global_recs, global_adj):
        rec["holm_p_global"] = float(gp)
        rec["significant_holm_global_0_05"] = bool(gp < 0.05)

    # Step 4: Honest summary tallies (wins / ties / losses + Z-bias & coherent amplification)
    def _tally(fam: str, arm_name: str) -> dict[str, int]:
        counts = {"win": 0, "statistical_tie": 0, "loss": 0}
        for _, sname, rec in fam_records[fam]:
            if sname == arm_name:
                counts[rec["holm_verdict"]] += 1
        return counts

    amplification_ratios: dict[str, dict[str, Any]] = {}
    for code_name, rounds, p_val, _ in code_configs:
        base_key = f"{code_name}_R{rounds}_p{p_val:.3f}_biased_eta1"
        eta100_key = f"{code_name}_R{rounds}_p{p_val:.3f}_biased_eta100"
        coh04_key = f"{code_name}_R{rounds}_p{p_val:.3f}_coherent_theta0.04"
        amplification_ratios[code_name] = {}
        for sname, _, _ in V05_SCHEDULES:
            p_base = float(regimes_out[base_key]["arms"][sname]["p_L"])
            p_e100 = float(regimes_out[eta100_key]["arms"][sname]["p_L"])
            p_c04 = float(regimes_out[coh04_key]["arms"][sname]["p_L"])
            amplification_ratios[code_name][sname] = {
                "p_L_eta1": p_base,
                "p_L_eta100": p_e100,
                "p_L_theta0.04": p_c04,
                "z_bias_eta100_over_eta1": round(p_e100 / p_base, 3) if p_base > 0 else None,
                "coherent_theta0.04_over_eta1": round(p_c04 / p_base, 3) if p_base > 0 else None,
            }

    return {
        "schema": "seamforge.qldpc_v05_biased_showdown.v1",
        "version": "0.5.0",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "environment": {
            "platform": f"{platform.system()} {platform.release()} ({platform.machine()})",
            "python": platform.python_version(),
            "stim": stim.__version__,
            "numpy": np.__version__,
            "quick_mode": bool(quick),
        },
        "decoder": {
            "name": "PinForge-CavityOSD C++17 (relay_bp_ensemble_osd_v13_batch)",
            "preset": "fast",
            "config": PINFORGE_FAST_CFG,
            "n_threads": int(n_threads),
            "native_info": {str(k): str(v) for k, v in native_info().items()},
        },
        "memory_basis_rationale": (
            "Evaluates the synchronized depth-7 CSS X-memory sector (L_X, X-check DEM), "
            "which is directly exposed to Z-type faults and therefore represents the limiting "
            "logical memory basis under Z-biased noise (eta = p_Z/p_X in {1, 10, 100}) and "
            "Pauli-twirled coherent Z over-rotation (exp(-i*theta/2*Z), theta in {0.02, 0.04} rad)."
        ),
        "schedules": {
            sname: {"description": desc, "raw_1indexed": [list(b) for b in sc]}
            for sname, sc, desc in V05_SCHEDULES
        },
        "noise_regimes": V05_NOISE_REGIMES,
        "noiseless_determinism_checks": noiseless_checks,
        "total_shots_decoded": int(total_shots_decoded),
        "total_regimes": len(regimes_out),
        "total_arms_evaluated": len(regimes_out) * len(V05_SCHEDULES),
        "total_mc_wall_s": round(time.perf_counter() - t_all, 2),
        "regimes": regimes_out,
        "honest_summary": {
            "v03_opt_vs_pinforge_default_holm_0_05": _tally("vs_PINFORGE_DEFAULT", "SEAMFORGE_V03_OPT"),
            "ibm_bravyi_vs_pinforge_default_holm_0_05": _tally(
                "vs_PINFORGE_DEFAULT", "IBM_BRAVYI_NATURE2024"
            ),
            "v03_opt_vs_ibm_bravyi_holm_0_05": _tally(
                "vs_IBM_BRAVYI_NATURE2024", "SEAMFORGE_V03_OPT"
            ),
            "amplification_ratios": amplification_ratios,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="SeamForge v0.5.0 High-Power Biased-Noise & Coherent-Twirl qLDPC Showdown"
    )
    parser.add_argument("--output", default=str(DEFAULT_OUTPUT_PATH))
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--quick", action="store_true", help="Fast smoke run (500-1000 shots)")
    args = parser.parse_args()

    payload = run_biased_coherent_showdown(n_threads=args.threads, quick=args.quick)

    kp = Ed25519KeyPair.generate(seed=PINNED_KEYPAIR_SEED, key_id=PINNED_KEY_ID_V05)
    out_path = Path(args.output).resolve()
    sealed = seal_file(
        payload,
        out_path,
        key_pair=kp,
        artifact_type="qldpc_v05_biased_showdown",
    )
    rep = verify_file(out_path, expected_public_key_hex=kp.public_hex)
    if not rep.valid:
        raise RuntimeError(f"Offline receipt verification failed: {rep.errors}")

    rcpt = sealed["receipt"]
    _log(f"=== SEALED & VERIFIED: {out_path} ===")
    _log(f"  Total Shots : {payload['total_shots_decoded']:,}")
    _log(f"  Public Key  : {rcpt['public_key_hex']}")
    _log(f"  Merkle Root : {rcpt['merkle_root_hex']}")
    _log(f"  Payload SHA : {rcpt['payload_sha256']}")
    _log(f"  Leaf Count  : {rcpt['leaf_count']}")
    _log(f"  Summary     : {payload['honest_summary']['v03_opt_vs_pinforge_default_holm_0_05']} (V03 vs DEF), "
         f"{payload['honest_summary']['v03_opt_vs_ibm_bravyi_holm_0_05']} (V03 vs IBM)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
