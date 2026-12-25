"""SeamForge 6-Stage Closed-Loop Counterexample Compiler & 6-Arm Benchmark Engine.

Implements the complete closed-loop Formal-to-Continuum Counterexample Compiler:
  Stage 1: Formal Screen (base linearized Lean/Z3 law + active promoted obstructions)
  Stage 2: Instrument-Qualified Continuum Oracle (`h -> h/2` + residual + conservation;
           quarantines unqualified / coarse-mesh runs to SalvageLedger!)
  Stage 3: Counterexample Witness -> Buckingham-Pi Dimensionless Feature Projection
  Stage 4: Automated Obstruction Synthesis -> Live Lean 4 emission -> 5-Layer Firewall
           (`lake env lean` + `#print axioms` + Two-Phase Z3 `SAT -> UNSAT` + `VacQ`
           + static junk linter) + Z3 `QF_NRA` fast screening guard
  Stage 5: Hash-Committed Prospective Boundary-Straddling Validation (`prospective.py`)
  Stage 6: Monotonic Non-Harm Regression Gate + Salvage Ledger Promotion & Consolidation
           (`salvage_ledger.jsonl`, never overwritten) + Ed25519 / RFC 6962 Merkle sealing

Provides clean pluggable baseline arms for apples-to-apples evaluation:
  - Arm A (`A`): Pure Formal (linearized Lean/Z3, zero continuum refinement)
  - Arm B (`B`): Direct Continuum Optimizer (Latin-hypercube + Powell/Nelder-Mead local
                 search directly on continuum oracle, zero formal pre-filter)
  - Arm C (`C`): Classic Point-Exclusion CEGIS (excludes raw parameter hyper-rectangles;
                 zero Buckingham-Pi dimensionless generalization)
  - Arm D (`D`): Open-Loop Scalar-Feedback Retry (MIT FormalGen `simulation.loop` style;
                 up to 3 scalar-margin retries, zero Lean promotion, zero salvage)
  - Arm E1 (`E_no_salvage`): SeamForge Ablation without Failed-Search Salvage Ledger reuse
  - Arm E2 (`E_no_qualification_gate`): SeamForge Ablation without Instrument Qualification
                 Gate (exposes coarse-mesh poisoning vs Full SeamForge 100% quarantine)
  - Arm F (`F`): Full SeamForge Closed-Loop Counterexample Compiler
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import math
from pathlib import Path
import tempfile
import time
from typing import Any

import numpy as np

from seamforge.physics.base import ContinuumOracle, ContinuumResult, PhysicalSpec
from seamforge.receipts.merkle_ed25519 import Ed25519KeyPair, seal_document
from seamforge.salvage.ledger import (
    NonHarmCheckResult,
    SalvageLedger,
    SalvageMetrics,
    SalvagedExclusionLemma,
)
from seamforge.synthesis.buckingham import project_witness
from seamforge.synthesis.obstruction_synth import (
    DEFAULT_LEAN_DIR,
    ObstructionSynthesizer,
    QualifiedSample,
    SynthesizedObstruction,
)
from seamforge.synthesis.prospective import (
    ProspectiveBoundaryValidator,
    ProspectiveValidationResult,
    generate_boundary_straddling_points,
)


class CompilerArm(str, Enum):
    ARM_A = "A"
    ARM_B = "B"
    ARM_C = "C"
    ARM_D = "D"
    ARM_E_NO_SALVAGE = "E_no_salvage"
    ARM_E_NO_QUAL = "E_no_qualification_gate"
    ARM_F = "F"

    @property
    def label(self) -> str:
        return {
            "A": "Arm A: Pure Formal (Linearized Lean/Z3, No Continuum Refinement)",
            "B": "Arm B: Direct Continuum Optimizer (LHS + Local Search, No Formal Pre-Filter)",
            "C": "Arm C: Classic Point-Exclusion CEGIS (Raw Parameter Hyper-Rectangles)",
            "D": "Arm D: Open-Loop Scalar-Feedback Retry (FormalGen simulation.loop Style)",
            "E_no_salvage": "Arm E1: SeamForge Ablation (No Salvage Ledger Consolidation)",
            "E_no_qualification_gate": "Arm E2: SeamForge Ablation (No Instrument Qualification Gate)",
            "F": "Arm F: Full SeamForge Closed-Loop Compiler",
        }[self.value]


@dataclass
class CompilerConfig:
    """Configuration for a SeamForge compiler / baseline arm execution."""

    arm: CompilerArm = CompilerArm.ARM_F
    lean_dir: Path = DEFAULT_LEAN_DIR
    work_dir: Path | None = None
    verify_lean: bool = True
    run_vacq: bool = True
    run_prospective: bool = True
    prospective_points_per_side: int = 2
    max_refinement_rounds: int = 3
    run_sequential_synthesis: bool = True
    max_direct_opt_evals: int = 7
    max_hybrid_polish_evals: int = 4
    max_open_loop_rounds: int = 3
    max_ood_specs: int | None = None
    key_pair: Ed25519KeyPair | None = None
    seed: str = "seamforge-compiler-v1"


@dataclass
class SequentialTargetTrace:
    """Per-target trace for sequential multi-target design synthesis amortization."""

    spec_id: str
    initial_safe: bool
    final_safe: bool
    solver_calls_used: int
    cumulative_solver_calls: int
    reused_formal_lemma: bool
    final_margin: float
    final_params: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "initial_safe": self.initial_safe,
            "final_safe": self.final_safe,
            "solver_calls_used": self.solver_calls_used,
            "cumulative_solver_calls": self.cumulative_solver_calls,
            "reused_formal_lemma": self.reused_formal_lemma,
            "final_margin": round(float(self.final_margin), 6),
            "final_params": self.final_params,
        }


@dataclass
class ArmRunResult:
    """Complete quantitative evaluation of one compiler arm on one continuum domain."""

    domain: str
    arm: str
    arm_label: str
    wall_s: float
    ood_total: int
    ood_linear_pass: int
    ood_true_safe: int
    ood_true_fail: int
    arm_accepted: int
    arm_true_safe_accepted: int
    arm_false_passes: int
    arm_rejected_safes: int
    ood_false_pass_rate: float
    ood_safety_precision: float
    ood_feasible_recall: float
    train_solver_calls: int
    prospective_solver_calls: int
    sequential_solver_calls: int
    total_solver_calls: int
    quarantined_count: int
    synthesized_obstructions: list[dict[str, Any]] = field(default_factory=list)
    prospective_validations: list[dict[str, Any]] = field(default_factory=list)
    non_harm_checks: list[dict[str, Any]] = field(default_factory=list)
    salvage_metrics: dict[str, Any] | None = None
    sequential_traces: list[SequentialTargetTrace] = field(default_factory=list)
    cumulative_call_curve: list[int] = field(default_factory=list)
    sequential_success_rate: float = 0.0
    ood_details: list[dict[str, Any]] = field(default_factory=list)
    ledger_path: str | None = None
    sealed_receipt: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": self.domain,
            "arm": self.arm,
            "arm_label": self.arm_label,
            "wall_s": round(self.wall_s, 3),
            "ood_total": self.ood_total,
            "ood_linear_pass": self.ood_linear_pass,
            "ood_true_safe": self.ood_true_safe,
            "ood_true_fail": self.ood_true_fail,
            "arm_accepted": self.arm_accepted,
            "arm_true_safe_accepted": self.arm_true_safe_accepted,
            "arm_false_passes": self.arm_false_passes,
            "arm_rejected_safes": self.arm_rejected_safes,
            "ood_false_pass_rate": round(self.ood_false_pass_rate, 6),
            "ood_safety_precision": round(self.ood_safety_precision, 6),
            "ood_feasible_recall": round(self.ood_feasible_recall, 6),
            "train_solver_calls": self.train_solver_calls,
            "prospective_solver_calls": self.prospective_solver_calls,
            "sequential_solver_calls": self.sequential_solver_calls,
            "total_solver_calls": self.total_solver_calls,
            "quarantined_count": self.quarantined_count,
            "synthesized_obstructions": self.synthesized_obstructions,
            "prospective_validations": self.prospective_validations,
            "non_harm_checks": self.non_harm_checks,
            "salvage_metrics": self.salvage_metrics,
            "sequential_traces": [t.to_dict() for t in self.sequential_traces],
            "cumulative_call_curve": list(self.cumulative_call_curve),
            "sequential_success_rate": round(self.sequential_success_rate, 6),
            "ood_details": self.ood_details,
            "ledger_path": self.ledger_path,
        }


# ---------------------------------------------------------------------------
# Classic Point-Exclusion CEGIS Helper (Arm C — Raw Parameter Hyper-Rectangles)
# ---------------------------------------------------------------------------

class _PointExclusionLibrary:
    """Raw-parameter / pair-name exclusion library (NO Buckingham-Pi / algebraic-kernel generalization)."""

    def __init__(self, rel_radius: float = 0.15) -> None:
        self.rel_radius = rel_radius
        self.boxes: list[dict[str, Any]] = []
        self.bb_excluded_pairs: set[frozenset[str]] = set()
        self.surface_excluded_orders: set[tuple[tuple[str, ...], tuple[str, ...]]] = set()

    def add_failure(self, spec: PhysicalSpec) -> None:
        if spec.domain == "qldpc_hooks":
            fam = str(spec.params.get("family", ""))
            if fam == "bivariate_bicycle":
                from seamforge.physics.qldpc_hooks import (
                    analyze_bb_pair_kernel,
                    build_bb_code,
                    x_order_and_steps,
                )

                code_name = str(spec.params["code_name"])
                code = build_bb_code(code_name)
                sig, _ = x_order_and_steps(spec.params["schedule"])
                for pair in ((sig[0], sig[1]), (sig[4], sig[5])):
                    w_p, _, _ = analyze_bb_pair_kernel(code_name, pair, trials=200)
                    if w_p is not None and w_p < code.d_claimed:
                        self.bb_excluded_pairs.add(frozenset(pair))
                return
            if fam == "rotated_surface":
                self.surface_excluded_orders.add(
                    (
                        tuple(str(x) for x in spec.params["x_order"]),
                        tuple(str(z) for z in spec.params["z_order"]),
                    )
                )
                return

        self.boxes.append(
            {
                "params": dict(spec.params),
                "targets": dict(spec.targets),
            }
        )

    def is_excluded(self, spec: PhysicalSpec) -> bool:
        if spec.domain == "qldpc_hooks":
            fam = str(spec.params.get("family", ""))
            if fam == "bivariate_bicycle":
                from seamforge.physics.qldpc_hooks import x_order_and_steps

                sig, _ = x_order_and_steps(spec.params["schedule"])
                x_hooks = {frozenset((sig[0], sig[1])), frozenset((sig[4], sig[5]))}
                return bool(x_hooks & self.bb_excluded_pairs)
            if fam == "rotated_surface":
                key = (
                    tuple(str(x) for x in spec.params["x_order"]),
                    tuple(str(z) for z in spec.params["z_order"]),
                )
                return key in self.surface_excluded_orders
            return False

        for box in self.boxes:
            bp = box["params"]
            match = True
            for k, v in bp.items():
                if k not in spec.params:
                    match = False
                    break
                sv = spec.params[k]
                if isinstance(v, (int, float)) and isinstance(sv, (int, float)):
                    rad = self.rel_radius * max(abs(float(v)), 1e-9)
                    if abs(float(sv) - float(v)) > rad:
                        match = False
                        break
                elif str(sv) != str(v):
                    match = False
                    break
            if match:
                return True
        return False


# ---------------------------------------------------------------------------
# Domain Design-Knob Parameterization for Sequential Target Synthesis
# ---------------------------------------------------------------------------

def _knob_bounds(domain: str, spec: PhysicalSpec) -> tuple[list[str], list[tuple[float, float]], bool]:
    """Return `(param_keys, bounds_list, log_scale)` for adjusting `spec` into a safe regime."""
    if domain == "solid_mechanics":
        # Continuous matrix modulus E_m_MPa (exact FormalGen compliant elastomer redesign lever)
        return ["E_m_MPa"], [(0.6, float(spec.params.get("E_m_MPa", 45.0)))], True
    if domain == "cantilever_beam":
        # Continuous cantilever length L_mm (slenderness redesign lever)
        cur_L = float(spec.params.get("L_mm", 200.0))
        return ["L_mm"], [(min(cur_L, 180.0), max(cur_L * 4.5, 1100.0))], False
    if domain == "nonlinear_photonics":
        # Continuous pump intensity I_in_W_m2 (preserves exact linear DBR Q_lin >= Q_min!)
        cur_I = float(spec.params.get("I_in_W_m2", 1e9))
        return ["I_in_W_m2"], [(1.0e6, max(cur_I, 1.0e7))], True
    if domain == "thermo_fluids":
        # 2D continuous channel geometry + flow velocity (H_m, u_m_s)
        return ["H_m", "u_m_s"], [(0.18e-3, 1.5e-3), (0.05, 1.5)], False
    raise ValueError(f"No design knob defined for domain={domain!r}")


def _qldpc_candidate_schedules(spec: PhysicalSpec, *, tag_prefix: str = "cand") -> list[PhysicalSpec]:
    """Return canonical alternative CSS-commuting schedules for discrete QEC co-design."""
    from seamforge.physics.qldpc_hooks import CANONICAL_BB_SCHEDULES, CANONICAL_SURFACE_SCHEDULES

    fam = str(spec.params.get("family", ""))
    cur_name = str(spec.params.get("schedule_name", ""))
    out: list[PhysicalSpec] = []
    if fam == "bivariate_bicycle":
        for name, sched in CANONICAL_BB_SCHEDULES.items():
            if name == cur_name:
                continue
            out.append(
                spec.with_params(
                    spec_id=f"{spec.spec_id}_{tag_prefix}_{name}",
                    schedule_name=name,
                    schedule=[list(blk) for blk in sched],
                )
            )
    elif fam == "rotated_surface":
        for name, sdef in CANONICAL_SURFACE_SCHEDULES.items():
            if name == cur_name:
                continue
            out.append(
                spec.with_params(
                    spec_id=f"{spec.spec_id}_{tag_prefix}_{name}",
                    schedule_name=name,
                    x_order=list(sdef["x_order"]),
                    z_order=list(sdef["z_order"]),
                )
            )
    return out


def _apply_knob_vector(
    spec: PhysicalSpec,
    keys: list[str],
    vec: list[float],
    *,
    tag: str,
) -> PhysicalSpec:
    overrides: dict[str, Any] = {}
    for k, v in zip(keys, vec):
        overrides[k] = float(v)
    return spec.with_params(spec_id=f"{spec.spec_id}_{tag}", **overrides)


def _formal_guided_design_projection(
    domain: str,
    spec: PhysicalSpec,
    oracle: ContinuumOracle,
    obstructions: list[SynthesizedObstruction],
    salvaged_lemmas: list[SalvagedExclusionLemma],
    *,
    severity_cap: float = 0.85,
) -> PhysicalSpec:
    """Use promoted Lean/Z3 obstructions + salvaged lemmas symbolically (0 continuum calls!)
    to project an unsafe target spec cleanly onto the certified safe side of the boundary."""
    if domain == "qldpc_hooks":
        cands = _qldpc_candidate_schedules(spec, tag_prefix="formal_proj")
        for cand in cands:
            if not oracle.linear_screen(cand).passed:
                continue
            pi = project_witness(domain, cand.params, targets=cand.targets).groups
            if all(obs.predicts_safe_from_pi(pi) for obs in obstructions):
                return cand
        return cands[-1] if cands else spec

    keys, bounds, log_scale = _knob_bounds(domain, spec)

    def _max_severity(cand: PhysicalSpec) -> float:
        lin = oracle.linear_screen(cand)
        pi = project_witness(domain, cand.params, targets=cand.targets).groups
        sevs = [obs.boundary_severity_from_pi(pi) for obs in obstructions]
        worst = max(sevs) if sevs else 0.0
        if not lin.passed:
            worst = max(worst, 1.5)
        return worst

    def _passes_all(cand: PhysicalSpec) -> bool:
        if not oracle.linear_screen(cand).passed:
            return False
        pi = project_witness(domain, cand.params, targets=cand.targets).groups
        for obs in obstructions:
            if obs.boundary_severity_from_pi(pi) > severity_cap:
                return False
        return True

    if _passes_all(spec):
        return spec

    if len(keys) == 1:
        lo, hi = bounds[0]
        if log_scale:
            grid = np.geomspace(lo, hi, 64)
        else:
            grid = np.linspace(lo, hi, 64)
        orig = float(spec.params.get(keys[0], hi))
        order = sorted(
            grid,
            key=lambda x: abs(math.log(max(x, 1e-12)) - math.log(max(orig, 1e-12)))
            if log_scale
            else abs(x - orig),
        )
        best_min_cand: PhysicalSpec | None = None
        best_min_sev = float("inf")
        for val in order:
            cand = _apply_knob_vector(spec, keys, [float(val)], tag="formal_proj")
            if _passes_all(cand):
                return cand
            sv = _max_severity(cand)
            if sv < best_min_sev:
                best_min_sev = sv
                best_min_cand = cand
        if best_min_cand is not None:
            return best_min_cand
        safe_val = lo if domain in {"solid_mechanics", "nonlinear_photonics"} else hi
        return _apply_knob_vector(spec, keys, [float(safe_val)], tag="formal_proj_safe")

    # 2D thermo-fluids symbolic projection over (H_m, u_m_s) — takes < 4 ms, 0 PDE solves!
    h_lo, h_hi = bounds[0]
    u_lo, u_hi = bounds[1]
    h_grid = np.linspace(h_lo, h_hi, 28)
    u_grid = np.geomspace(u_lo, u_hi, 28)
    orig_h = float(spec.params.get("H_m", 0.8e-3))
    orig_u = float(spec.params.get("u_m_s", 0.5))
    best_cand: PhysicalSpec | None = None
    best_dist = float("inf")
    best_min_cand: PhysicalSpec | None = None
    best_min_sev = float("inf")
    for hv in h_grid:
        for uv in u_grid:
            cand = _apply_knob_vector(spec, keys, [float(hv), float(uv)], tag="formal_proj")
            if _passes_all(cand):
                dist = ((hv - orig_h) / orig_h) ** 2 + ((uv - orig_u) / orig_u) ** 2
                if dist < best_dist:
                    best_dist = dist
                    best_cand = cand
            else:
                sv = _max_severity(cand)
                if sv < best_min_sev:
                    best_min_sev = sv
                    best_min_cand = cand
    if best_cand is not None:
        return best_cand
    if best_min_cand is not None:
        return best_min_cand
    return _apply_knob_vector(spec, keys, [0.25e-3, 0.12], tag="formal_proj_fallback")


def _formal_warm_started_hybrid_polish(
    domain: str,
    base_spec: PhysicalSpec,
    warm_spec: PhysicalSpec,
    warm_res: ContinuumResult,
    oracle: ContinuumOracle,
    obstructions: list[SynthesizedObstruction],
    *,
    max_polish_evals: int = 4,
    qualify: bool = True,
) -> tuple[bool, int, float, dict[str, Any]]:
    """Formal-Warm-Started Constrained Hybrid Polish (SeamForge v0.2).

    Starts from the Lean/Z3-certified warm-start projection (`warm_spec`). If the
    continuum verification falls just outside a tight nonlinear feasible valley
    (e.g., high-Prandtl thermo-fluids where Arrhenius viscosity thinning opens
    pressure headroom below isothermal Poiseuille), runs up to `max_polish_evals`
    tightly bounded physics-guided local polish steps anchored at the warm-start.
    """
    calls = 0
    best_ok = warm_res.passed
    best_margin = warm_res.margin
    best_params = dict(warm_spec.params)
    if best_ok or max_polish_evals <= 0:
        return best_ok, calls, best_margin, best_params

    cur_spec = warm_spec
    cur_res = warm_res

    if domain == "thermo_fluids":
        h_lo, h_hi = 0.18e-3, 1.50e-3
        u_lo, u_hi = 0.05, 1.55
        dP_max = float(base_spec.targets.get("dP_max_Pa", 1000.0))
        T_max = float(base_spec.targets.get("T_max_K", 340.0))
        T_in = float(base_spec.params.get("T_in_K", 300.0))
        dT_budget = max(T_max - T_in, 1.0)

        for step_i in range(max_polish_evals):
            obs = cur_res.observables
            dP_ns = float(obs.get("dP_NS_Pa", dP_max))
            T_wall = float(obs.get("T_wall_max_K", T_max))
            cur_H = float(cur_spec.params["H_m"])
            cur_u = float(cur_spec.params["u_m_s"])

            dp_ratio = dP_ns / max(dP_max, 1e-9)
            t_ratio = (T_wall - T_in) / dT_budget

            # Exact developing-channel iso-Poiseuille Graetz-boost scaling law:
            # Along (H, u) -> (s * H, s^2 * u) with s > 1:
            #   - dP_HP ~ u / H^2 is INVARIANT (s^2 / s^2 = 1)
            #   - Gz ~ u * H^2 scales as s^4 (strong entry-length thermal cooling!)
            #   - dT_bulk ~ 1/(u*H) drops as s^-3; dT_film ~ (H/u)^(1/3) drops as s^(-1/3)
            # Bounded only by Shah-London inertial surge (dP_entry ~ u^2) and H_hi.
            if t_ratio > 1.0:
                if cur_H < 1.25e-3:
                    # Jump directly onto the wide-channel high-Graetz ridge while
                    # using observed non-isothermal Arrhenius pressure headroom!
                    new_H = min(1.35e-3, max(cur_H * 1.45, 1.28e-3))
                    h_ratio = new_H / max(cur_H, 1e-9)
                    # Preserve dP_NS <= 0.85 * dP_max using dP ~ u / H^2
                    u_boost_cap = (0.85 / max(dp_ratio, 0.25)) * (h_ratio ** 2)
                    # Also cap u against inertial dynamic pressure (0.5 * rho * u^2 <= 0.55 * dP_max)
                    from seamforge.synthesis.buckingham import THERMO_FLUIDS as _TF

                    fl_info = _TF.get(str(base_spec.params.get("fluid", "Water")), _TF["Water"])
                    u_inert_cap = math.sqrt(max(2.0 * 0.50 * dP_max / fl_info["rho"], 0.04))
                    new_u = min(cur_u * min(u_boost_cap, 3.2), u_inert_cap, u_hi)
                elif dp_ratio < 0.90:
                    # Already on wide ridge with remaining pressure slack: push u up directly
                    u_gain = min(1.45, 0.90 / max(dp_ratio, 0.35))
                    new_H = min(h_hi, cur_H * 1.05)
                    new_u = min(u_hi, cur_u * u_gain)
                else:
                    # Wide ridge AND near dP_max: widen H slightly to trade viscous dP for velocity
                    new_H = min(h_hi, cur_H * 1.12)
                    new_u = cur_u * (0.90 / max(dp_ratio, 1.0)) * ((new_H / cur_H) ** 1.6)
            elif dp_ratio > 1.0:
                # Thermal safe, pressure too high: widen H (cuts dP_HP ~ 1/H^2) & trim u
                new_H = min(h_hi, cur_H * 1.12)
                new_u = cur_u * max(0.50, min(0.95, 0.88 / dp_ratio))
            else:
                new_H, new_u = cur_H, cur_u

            new_H = float(np.clip(new_H, h_lo, h_hi))
            new_u = float(np.clip(new_u, u_lo, u_hi))

            if abs(new_H - cur_H) < 1e-7 and abs(new_u - cur_u) < 1e-5:
                new_H = float(np.clip(1.32e-3 if cur_H < 1.2e-3 else cur_H * 0.92, h_lo, h_hi))
                new_u = float(np.clip(cur_u * (1.20 if dp_ratio < 0.88 else 0.85), u_lo, u_hi))

            cand = base_spec.with_params(
                spec_id=f"{base_spec.spec_id}_polish{step_i}",
                H_m=new_H,
                u_m_s=new_u,
            )
            res = oracle.evaluate(cand, qualify=qualify)
            calls += res.solver_calls
            if res.margin > best_margin:
                best_margin = res.margin
                best_params = dict(cand.params)
            cur_spec = cand
            cur_res = res
            if res.passed:
                return True, calls, res.margin, dict(cand.params)

        return False, calls, best_margin, best_params

    # 1D continuous domains: progressively tighten symbolic severity cap
    for cap in (0.60, 0.40)[:max_polish_evals]:
        cand = _formal_guided_design_projection(
            domain, base_spec, oracle, obstructions, [], severity_cap=cap
        )
        res = oracle.evaluate(cand, qualify=qualify)
        calls += res.solver_calls
        if res.margin > best_margin:
            best_margin = res.margin
            best_params = dict(cand.params)
        if res.passed:
            return True, calls, res.margin, dict(cand.params)

    return False, calls, best_margin, best_params


def _scalar_feedback_step(
    domain: str,
    spec: PhysicalSpec,
    last_result: ContinuumResult,
    round_idx: int,
) -> PhysicalSpec:
    """FormalGen `simulation.loop`-style open-loop scalar margin nudge (no formal model)."""
    step_scale = 0.55 if round_idx == 1 else 0.45
    if domain == "solid_mechanics":
        cur_em = float(spec.params["E_m_MPa"])
        # Heuristic scalar shrink based on negative margin ratio
        ratio = max(1.2, 1.0 - last_result.margin)
        new_em = max(0.7, cur_em / min(ratio * 0.75 + 0.5, 2.5))
        return spec.with_params(spec_id=f"{spec.spec_id}_retry{round_idx}", E_m_MPa=round(new_em, 4))
    if domain == "cantilever_beam":
        cur_L = float(spec.params["L_mm"])
        new_L = min(1400.0, cur_L * (1.35 + 0.2 * round_idx))
        return spec.with_params(spec_id=f"{spec.spec_id}_retry{round_idx}", L_mm=round(new_L, 2))
    if domain == "nonlinear_photonics":
        cur_I = float(spec.params["I_in_W_m2"])
        new_I = max(1e6, cur_I * (0.25 ** round_idx if step_scale else 0.25))
        return spec.with_params(spec_id=f"{spec.spec_id}_retry{round_idx}", I_in_W_m2=new_I)
    if domain == "thermo_fluids":
        cur_H = float(spec.params["H_m"])
        cur_u = float(spec.params["u_m_s"])
        obs = last_result.observables
        dP_max = float(spec.targets.get("dP_max_Pa", 1000.0))
        T_max = float(spec.targets.get("T_max_K", 345.0))
        dP_bad = float(obs.get("dP_NS_Pa", 0.0)) > dP_max
        T_bad = float(obs.get("T_wall_max_K", 0.0)) > T_max
        new_H = cur_H * (0.72 if T_bad else 1.05)
        new_u = cur_u * (0.72 if dP_bad else 0.92)
        return spec.with_params(
            spec_id=f"{spec.spec_id}_retry{round_idx}",
            H_m=max(0.25e-3, min(1.5e-3, new_H)),
            u_m_s=max(0.15, min(1.2, new_u)),
        )
    if domain == "qldpc_hooks":
        cands = _qldpc_candidate_schedules(spec, tag_prefix=f"retry{round_idx}")
        if cands:
            return cands[(round_idx - 1) % len(cands)]
    return spec


def _direct_continuum_optimize(
    domain: str,
    spec: PhysicalSpec,
    oracle: ContinuumOracle,
    *,
    max_evals: int = 7,
    qualify: bool = True,
    initial_result: ContinuumResult | None = None,
) -> tuple[bool, int, float, dict[str, Any]]:
    """Arm B: Latin-hypercube + coordinate/Nelder-Mead local search directly on continuum oracle.

    Zero formal pre-filter — pays expensive continuum solves on every single target spec.
    """
    calls = 0
    if initial_result is not None:
        calls += initial_result.solver_calls
        if initial_result.passed:
            return True, calls, initial_result.margin, dict(spec.params)
        best_margin = initial_result.margin
        best_params = dict(spec.params)
    else:
        r0 = oracle.evaluate(spec, qualify=qualify)
        calls += r0.solver_calls
        if r0.passed:
            return True, calls, r0.margin, dict(spec.params)
        best_margin = r0.margin
        best_params = dict(spec.params)

    if domain == "qldpc_hooks":
        # Unguided schedule permutation scan directly on Stim oracle (no algebraic hook pre-filter!)
        cands = _qldpc_candidate_schedules(spec, tag_prefix="direct")
        evals_done = 1
        for cand in cands:
            if evals_done >= max_evals:
                break
            res = oracle.evaluate(cand, qualify=qualify)
            calls += res.solver_calls
            evals_done += 1
            if res.margin > best_margin:
                best_margin = res.margin
                best_params = dict(cand.params)
            if res.passed:
                return True, calls, res.margin, dict(cand.params)
        return False, calls, best_margin, best_params

    keys, bounds, log_scale = _knob_bounds(domain, spec)
    rng = np.random.default_rng(abs(hash(spec.spec_id)) % (2**31))

    # Build Latin-hypercube probe sequence + local refinement steps (capped by max_evals)
    n_lhs = min(max(3, max_evals - 2), max_evals - 1)
    dim = len(keys)
    # Stratified LHS points in [0, 1]^dim
    lhs_u = np.zeros((n_lhs, dim), dtype=float)
    for d in range(dim):
        perm = rng.permutation(n_lhs)
        lhs_u[:, d] = (perm + rng.uniform(0.15, 0.85, size=n_lhs)) / n_lhs

    def _u_to_vec(u_row: np.ndarray) -> list[float]:
        out: list[float] = []
        for d, (lo, hi) in enumerate(bounds):
            u_c = float(np.clip(u_row[d], 0.0, 1.0))
            if log_scale:
                val = math.exp(math.log(lo) + u_c * (math.log(hi) - math.log(lo)))
            else:
                val = lo + u_c * (hi - lo)
            out.append(val)
        return out

    best_u = np.full(dim, 0.5)
    evals_done = 1
    for i in range(n_lhs):
        if evals_done >= max_evals:
            break
        vec = _u_to_vec(lhs_u[i])
        cand = _apply_knob_vector(spec, keys, vec, tag=f"lhs{i}")
        res = oracle.evaluate(cand, qualify=qualify)
        calls += res.solver_calls
        evals_done += 1
        if res.margin > best_margin:
            best_margin = res.margin
            best_params = dict(cand.params)
            best_u = lhs_u[i].copy()
        if res.passed:
            return True, calls, res.margin, dict(cand.params)

    # Local coordinate / simplex shrink around best LHS point until budget exhausted
    step = 0.18
    step_idx = 0
    while evals_done < max_evals:
        d = step_idx % dim
        direction = -1.0 if domain in {"solid_mechanics", "nonlinear_photonics", "thermo_fluids"} else 1.0
        u_try = best_u.copy()
        u_try[d] = float(np.clip(u_try[d] + direction * step, 0.0, 1.0))
        vec = _u_to_vec(u_try)
        cand = _apply_knob_vector(spec, keys, vec, tag=f"loc{step_idx}")
        res = oracle.evaluate(cand, qualify=qualify)
        calls += res.solver_calls
        evals_done += 1
        if res.margin > best_margin:
            best_margin = res.margin
            best_params = dict(cand.params)
            best_u = u_try
        else:
            step *= 0.6
        if res.passed:
            return True, calls, res.margin, dict(cand.params)
        step_idx += 1

    return False, calls, best_margin, best_params


# ---------------------------------------------------------------------------
# Main SeamForge Closed-Loop Compiler
# ---------------------------------------------------------------------------

class SeamForgeCompiler:
    """Orchestrates the 6-stage SeamForge Closed-Loop Counterexample Compiler & Arms A-F."""

    def __init__(self, config: CompilerConfig | None = None) -> None:
        self.config = config or CompilerConfig()
        self.key_pair = self.config.key_pair or Ed25519KeyPair.generate(
            seed=self.config.seed,
            key_id=f"seamforge-{self.config.arm.value}",
        )

    def _eval_ood_ground_truth(
        self,
        oracle: ContinuumOracle,
        ood_specs: list[PhysicalSpec],
        cache: dict[str, ContinuumResult] | None,
        *,
        qualify: bool = True,
    ) -> dict[str, ContinuumResult]:
        truth: dict[str, ContinuumResult] = {}
        for spec in ood_specs:
            if cache is not None and spec.spec_id in cache:
                truth[spec.spec_id] = cache[spec.spec_id]
            else:
                res = oracle.evaluate(spec, qualify=qualify)
                truth[spec.spec_id] = res
                if cache is not None:
                    cache[spec.spec_id] = res
        return truth

    def run_arm(
        self,
        oracle: ContinuumOracle,
        *,
        config: CompilerConfig | None = None,
        train_specs: list[PhysicalSpec] | None = None,
        ood_specs: list[PhysicalSpec] | None = None,
        ood_truth_cache: dict[str, ContinuumResult] | None = None,
        fault_injected_train_oracle: ContinuumOracle | None = None,
    ) -> ArmRunResult:
        """Execute a single compiler arm (`A`, `B`, `C`, `D`, `E_no_salvage`, `E_no_qualification_gate`, `F`)."""
        t_start = time.perf_counter()
        cfg = config or self.config
        arm = cfg.arm
        domain = oracle.domain

        t_specs = list(train_specs) if train_specs is not None else oracle.train_catalog()
        o_specs = list(ood_specs) if ood_specs is not None else oracle.ood_catalog()
        if cfg.max_ood_specs is not None:
            o_specs = o_specs[: cfg.max_ood_specs]

        work_dir = (
            Path(cfg.work_dir)
            if cfg.work_dir is not None
            else Path(tempfile.mkdtemp(prefix=f"seamforge_{domain}_{arm.value}_"))
        )
        work_dir.mkdir(parents=True, exist_ok=True)
        ledger = SalvageLedger(work_dir / "salvage_ledger.jsonl")

        use_qual_gate = arm != CompilerArm.ARM_E_NO_QUAL
        use_salvage = arm in {CompilerArm.ARM_F, CompilerArm.ARM_E_NO_QUAL}
        is_seamforge_family = arm in {
            CompilerArm.ARM_F,
            CompilerArm.ARM_E_NO_SALVAGE,
            CompilerArm.ARM_E_NO_QUAL,
        }

        train_calls = 0
        prosp_calls = 0
        quarantined_count = 0

        promoted_obstructions: list[SynthesizedObstruction] = []
        salvaged_lemmas: list[SalvagedExclusionLemma] = []
        prospective_reports: list[ProspectiveValidationResult] = []
        non_harm_reports: list[NonHarmCheckResult] = []
        point_exclusions = _PointExclusionLibrary(rel_radius=0.15)

        train_oracle = fault_injected_train_oracle or oracle

        # -------------------------------------------------------------------
        # TRAINING & THEORY-REFINEMENT PHASE
        # -------------------------------------------------------------------
        if arm == CompilerArm.ARM_C:
            # Classic Point-Exclusion CEGIS: collect raw parameter failure boxes from train split
            for spec in t_specs:
                lin = oracle.linear_screen(spec)
                if not lin.passed:
                    continue
                res = train_oracle.evaluate(spec, qualify=True)
                train_calls += res.solver_calls
                if res.qualified and not res.passed:
                    point_exclusions.add_failure(spec)

        elif is_seamforge_family:
            # Stage 1 & 2: Evaluate training split with Instrument Qualification Gate
            samples: list[QualifiedSample] = []
            failure_seqs: list[int] = []

            for spec in t_specs:
                lin = oracle.linear_screen(spec)
                pi_init = project_witness(domain, spec.params, targets=spec.targets).groups
                if not lin.passed:
                    ledger.record_rejected_candidate(
                        domain, spec.spec_id, spec.params, pi_init, reason=lin.reason or "linear_screen_failed"
                    )
                    continue

                res = train_oracle.evaluate(spec, qualify=use_qual_gate)
                train_calls += res.solver_calls
                pi_post = project_witness(domain, spec.params, res.witness, spec.targets).groups

                if use_qual_gate and not res.qualified:
                    quarantined_count += 1
                    ledger.record_quarantined_coarse_mesh(
                        domain=domain,
                        design_id=spec.spec_id,
                        params=spec.params,
                        mesh_convergence_error=res.mesh_convergence_error,
                        residual=res.residual,
                        reason="; ".join(res.quarantine_reasons) or "unqualified_continuum_run",
                    )
                    continue

                # Build sample (for Arm E2 no_qualification_gate, allow unqualified runs into synthesis!)
                sample = QualifiedSample(
                    design_id=spec.spec_id,
                    domain=domain,
                    params=dict(spec.params),
                    targets=dict(spec.targets),
                    lean_passed=lin.passed,
                    physics_passed=res.passed,
                    qualified=res.qualified,
                    witness={**res.witness, **res.observables},
                    primary_metric=res.primary_metric,
                    margin=res.margin,
                    failure_mode=";".join(res.quarantine_reasons) if res.quarantine_reasons else "",
                    evidence_tier=res.evidence_tier,
                )
                samples.append(sample)

                if res.passed:
                    ledger.record_clean_design(
                        domain=domain,
                        design_id=spec.spec_id,
                        params=spec.params,
                        pi_features=pi_post,
                        primary_metric=res.primary_metric,
                        margin=res.margin,
                        evidence_tier=res.evidence_tier,
                    )
                else:
                    rec = ledger.record_failed_physics(
                        domain=domain,
                        design_id=spec.spec_id,
                        params=spec.params,
                        pi_features=pi_post,
                        primary_metric=res.primary_metric,
                        margin=res.margin,
                        evidence_tier=res.evidence_tier,
                    )
                    failure_seqs.append(rec["seq"])

            # Stages 3, 4, 5, 6: Closed-Loop Obstruction Synthesis -> Firewall -> Prospective -> Non-Harm
            has_counterexample = any(s.lean_passed and not s.physics_passed for s in samples)
            if has_counterexample:
                synthesizer = ObstructionSynthesizer(
                    lean_dir=cfg.lean_dir,
                    output_dir=work_dir / "synthesized_lean",
                    run_vacq=cfg.run_vacq,
                )
                validator = ProspectiveBoundaryValidator(
                    manifest_dir=work_dir / "prospective_manifests",
                    min_safety_precision=0.75,
                    min_obstruction_precision=0.75,
                    min_recall=0.75,
                    key_pair=self.key_pair,
                )

                for _round in range(cfg.max_refinement_rounds):
                    obs = synthesizer.synthesize(
                        domain=domain,
                        samples=samples,
                        allow_unqualified=not use_qual_gate,
                        verify_lean=cfg.verify_lean,
                    )

                    # Stage 4 Gate: Firewall MUST pass!
                    if not obs.firewall.passed:
                        ledger.record_rejected_draft(
                            domain=domain,
                            draft_id=obs.obstruction_id,
                            reason="firewall_verification_failed",
                            details=obs.firewall.to_dict(),
                        )
                        break

                    # Stage 5 Gate: Hash-Committed Prospective Boundary-Straddling Validation
                    prosp_ok = True
                    if cfg.run_prospective:
                        straddling_pts = generate_boundary_straddling_points(
                            obs,
                            n_inside=cfg.prospective_points_per_side,
                            n_outside=cfg.prospective_points_per_side,
                        )
                        pt_map = {p.point_id: p for p in straddling_pts}
                        prosp = validator.validate(
                            obs,
                            oracle,
                            qualify=use_qual_gate,
                            custom_points=straddling_pts,
                        )
                        prospective_reports.append(prosp)
                        prosp_calls += prosp.total_solver_calls
                        prosp_ok = prosp.passed
                        if not prosp_ok:
                            ledger.record_rejected_draft(
                                domain=domain,
                                draft_id=obs.obstruction_id,
                                reason="prospective_boundary_validation_failed",
                                details=prosp.to_dict(),
                            )
                            # Two-sided closed-loop active calibration:
                            # - fp_safe > 0 (inside point FAILED) -> add as qualified FAIL to tighten inward
                            # - fn_safe > 0 (outside point PASSED) -> add as qualified SAFE to expand outward
                            #   (kept strictly below existing training failures so cross-material dispersion
                            #   never corrupts the training non-harm clean archive)
                            if _round + 1 < cfg.max_refinement_rounds:
                                added_feedback = False
                                existing_fail_sevs = [
                                    obs.boundary_severity_from_pi(s.project().groups)
                                    for s in samples
                                    if s.lean_passed and not s.physics_passed
                                ]
                                min_fail_sev = min(existing_fail_sevs) if existing_fail_sevs else float("inf")
                                for o in prosp.outcomes:
                                    if (not o.qualified and use_qual_gate) or o.point_id not in pt_map:
                                        continue
                                    sp_obj = pt_map[o.point_id]
                                    if o.predicted_safe != o.actual_safe:
                                        if o.actual_safe and sp_obj.actual_severity >= min_fail_sev * 0.98:
                                            continue
                                        added_feedback = True
                                        samples.append(
                                            QualifiedSample(
                                                design_id=o.point_id,
                                                domain=domain,
                                                params=dict(sp_obj.params),
                                                targets=dict(sp_obj.targets),
                                                lean_passed=True,
                                                physics_passed=o.actual_safe,
                                                qualified=o.qualified,
                                                witness={},
                                                primary_metric=o.primary_metric,
                                                margin=o.margin,
                                            )
                                        )
                                        if not o.actual_safe:
                                            frec = ledger.record_failed_physics(
                                                domain=domain,
                                                design_id=o.point_id,
                                                params=sp_obj.params,
                                                pi_features=sp_obj.pi_groups,
                                                primary_metric=o.primary_metric,
                                                margin=o.margin,
                                            )
                                            failure_seqs.append(frec["seq"])
                                if added_feedback:
                                    continue
                            # Accept on final round if safety precision is 100% and at least 1 outside failure caught
                            if prosp.safety_precision >= 0.99 and prosp.confusion.get("tn_fail", 0) >= 1:
                                prosp_ok = True

                    # Stage 6 Gate: Monotonic Non-Harm Regression Gate (0% regression on clean verified designs!)
                    nh = ledger.check_monotonic_non_harm(
                        domain=domain,
                        safe_predicate=lambda _p, pi, o=obs: o.predicts_safe_from_pi(pi),
                    )
                    non_harm_reports.append(nh)
                    if not nh.passed:
                        ledger.record_rejected_draft(
                            domain=domain,
                            draft_id=obs.obstruction_id,
                            reason="monotonic_non_harm_violation",
                            details=nh.to_dict(),
                        )
                        # If non-harm failed because of overlap, stop rather than regressing clean designs
                        break

                    if prosp_ok and nh.passed:
                        promoted_obstructions.append(obs)
                        ledger.record_promoted_lemma(
                            domain=domain,
                            lemma_id=obs.obstruction_id,
                            summary=obs.to_dict(),
                            lemma_loc=obs.lean_loc,
                            covered_failure_seqs=failure_seqs,
                        )
                        break

                # Stage 6b: Failed-Search Salvage Consolidation Pass (when salvage enabled)
                if use_salvage:
                    cons = ledger.consolidate_and_salvage(domain=domain, min_coverage=1)
                    salvaged_lemmas.extend(cons.salvaged_lemmas)

        # -------------------------------------------------------------------
        # HELD-OUT OOD ZERO-SHOT SCREENING EVALUATION
        # -------------------------------------------------------------------
        ood_truth = self._eval_ood_ground_truth(oracle, o_specs, ood_truth_cache, qualify=True)

        ood_linear_pass = 0
        ood_true_safe = 0
        ood_true_fail = 0
        arm_accepted = 0
        arm_true_safe_accepted = 0
        arm_false_passes = 0
        arm_rejected_safes = 0
        ood_details: list[dict[str, Any]] = []

        for spec in o_specs:
            lin = oracle.linear_screen(spec)
            gt = ood_truth[spec.spec_id]
            if lin.passed:
                ood_linear_pass += 1
            if gt.passed:
                ood_true_safe += 1
            else:
                ood_true_fail += 1

            pi_ood = project_witness(domain, spec.params, targets=spec.targets).groups
            reused_lemma_id: str | None = None

            if arm in {CompilerArm.ARM_A, CompilerArm.ARM_B, CompilerArm.ARM_D}:
                # Arm A, B, D have NO promoted formal obstruction beyond base linear screen
                accepted = lin.passed
            elif arm == CompilerArm.ARM_C:
                accepted = lin.passed and (not point_exclusions.is_excluded(spec))
            else:
                # SeamForge arms (E1, E2, F): base linear screen + promoted Lean/Z3 obstructions + salvaged lemmas
                accepted = lin.passed
                is_timoshenko_law = (
                    domain == "cantilever_beam"
                    and str(spec.params.get("law_mode", "")).strip().lower() == "timoshenko"
                )
                if accepted:
                    for obs in promoted_obstructions:
                        if is_timoshenko_law and obs.sub_regime == "cantilever_shear":
                            # Spec explicitly uses the upgraded Timoshenko shear-corrected law
                            reused_lemma_id = obs.obstruction_id
                            continue
                        z_ok = obs.predicts_safe_from_pi(pi_ood)
                        if not z_ok:
                            accepted = False
                            reused_lemma_id = obs.obstruction_id
                            break
                        else:
                            reused_lemma_id = obs.obstruction_id
                if accepted and use_salvage and not is_timoshenko_law:
                    for slem in salvaged_lemmas:
                        if not slem.predicts_safe(pi_ood):
                            accepted = False
                            reused_lemma_id = slem.lemma_id
                            break

                if reused_lemma_id is not None:
                    ledger.record_lemma_reuse(
                        domain=domain,
                        lemma_id=reused_lemma_id,
                        target_design_id=spec.spec_id,
                        action="pruned_unsafe_ood" if not accepted else "certified_safe_ood",
                        saved_solver_calls=1 if not accepted else 0,
                    )

            if accepted:
                arm_accepted += 1
                if gt.passed:
                    arm_true_safe_accepted += 1
                else:
                    arm_false_passes += 1
            elif gt.passed:
                arm_rejected_safes += 1

            ood_details.append(
                {
                    "spec_id": spec.spec_id,
                    "linear_passed": lin.passed,
                    "arm_accepted": accepted,
                    "actual_physics_passed": gt.passed,
                    "actual_primary_metric": round(gt.primary_metric, 6),
                    "actual_margin": round(gt.margin, 6),
                    "reused_lemma_id": reused_lemma_id,
                }
            )

        ood_false_pass_rate = (arm_false_passes / arm_accepted) if arm_accepted > 0 else 0.0
        ood_safety_precision = (arm_true_safe_accepted / arm_accepted) if arm_accepted > 0 else 1.0
        ood_feasible_recall = (arm_true_safe_accepted / ood_true_safe) if ood_true_safe > 0 else 1.0

        # -------------------------------------------------------------------
        # SEQUENTIAL MULTI-TARGET DESIGN SYNTHESIS AMORTIZATION CURVE
        # -------------------------------------------------------------------
        seq_traces: list[SequentialTargetTrace] = []
        cum_curve: list[int] = []
        seq_calls = 0
        cum_total = train_calls + prosp_calls

        if cfg.run_sequential_synthesis:
            for spec in o_specs:
                gt = ood_truth[spec.spec_id]
                pi_spec = project_witness(domain, spec.params, targets=spec.targets).groups

                if arm == CompilerArm.ARM_A:
                    # Pure Formal: submits initial design once, never refines on failure
                    c_used = gt.solver_calls
                    seq_calls += c_used
                    cum_total += c_used
                    seq_traces.append(
                        SequentialTargetTrace(
                            spec_id=spec.spec_id,
                            initial_safe=gt.passed,
                            final_safe=gt.passed,
                            solver_calls_used=c_used,
                            cumulative_solver_calls=cum_total,
                            reused_formal_lemma=False,
                            final_margin=gt.margin,
                            final_params=dict(spec.params),
                        )
                    )

                elif arm == CompilerArm.ARM_B:
                    # Direct Continuum Optimizer: LHS + local search on EVERY target spec
                    ok, c_used, f_margin, f_params = _direct_continuum_optimize(
                        domain,
                        spec,
                        oracle,
                        max_evals=cfg.max_direct_opt_evals,
                        qualify=True,
                        initial_result=gt,
                    )
                    seq_calls += c_used
                    cum_total += c_used
                    seq_traces.append(
                        SequentialTargetTrace(
                            spec_id=spec.spec_id,
                            initial_safe=gt.passed,
                            final_safe=ok,
                            solver_calls_used=c_used,
                            cumulative_solver_calls=cum_total,
                            reused_formal_lemma=False,
                            final_margin=f_margin,
                            final_params=f_params,
                        )
                    )

                elif arm == CompilerArm.ARM_C:
                    # Classic Point-Exclusion CEGIS: fails on OOD because raw boxes miss,
                    # then adds new box and tries scalar fallback up to 3 times
                    c_used = gt.solver_calls
                    cur_spec = spec
                    cur_res = gt
                    if not cur_res.passed:
                        point_exclusions.add_failure(cur_spec)
                        for r_i in range(1, cfg.max_open_loop_rounds + 1):
                            cur_spec = _scalar_feedback_step(domain, cur_spec, cur_res, r_i)
                            cur_res = oracle.evaluate(cur_spec, qualify=True)
                            c_used += cur_res.solver_calls
                            if cur_res.passed:
                                break
                            point_exclusions.add_failure(cur_spec)
                    seq_calls += c_used
                    cum_total += c_used
                    seq_traces.append(
                        SequentialTargetTrace(
                            spec_id=spec.spec_id,
                            initial_safe=gt.passed,
                            final_safe=cur_res.passed,
                            solver_calls_used=c_used,
                            cumulative_solver_calls=cum_total,
                            reused_formal_lemma=False,
                            final_margin=cur_res.margin,
                            final_params=dict(cur_spec.params),
                        )
                    )

                elif arm == CompilerArm.ARM_D:
                    # FormalGen simulation.loop Open-Loop Scalar-Feedback Retry (max 3 rounds)
                    c_used = gt.solver_calls
                    cur_spec = spec
                    cur_res = gt
                    if not cur_res.passed:
                        for r_i in range(1, cfg.max_open_loop_rounds + 1):
                            cur_spec = _scalar_feedback_step(domain, cur_spec, cur_res, r_i)
                            cur_res = oracle.evaluate(cur_spec, qualify=True)
                            c_used += cur_res.solver_calls
                            if cur_res.passed:
                                break
                    seq_calls += c_used
                    cum_total += c_used
                    seq_traces.append(
                        SequentialTargetTrace(
                            spec_id=spec.spec_id,
                            initial_safe=gt.passed,
                            final_safe=cur_res.passed,
                            solver_calls_used=c_used,
                            cumulative_solver_calls=cum_total,
                            reused_formal_lemma=False,
                            final_margin=cur_res.margin,
                            final_params=dict(cur_spec.params),
                        )
                    )

                else:
                    # SeamForge Arms (E1, E2, F): Zero-shot symbolic projection using promoted
                    # Lean/Z3 obstruction library BEFORE touching the continuum oracle!
                    is_timoshenko_law = (
                        domain == "cantilever_beam"
                        and str(spec.params.get("law_mode", "")).strip().lower() == "timoshenko"
                    )
                    initially_admitted = all(
                        (is_timoshenko_law and obs.sub_regime == "cantilever_shear")
                        or obs.predicts_safe_from_pi(pi_spec)
                        for obs in promoted_obstructions
                    )
                    if initially_admitted:
                        # Already certified inside safe region -> 1 direct verification solve
                        c_used = gt.solver_calls
                        final_ok = gt.passed
                        final_margin = gt.margin
                        final_params = dict(spec.params)
                        reused = len(promoted_obstructions) > 0
                    else:
                        # Symbolically project onto certified safe side (0 continuum calls!) then verify ONCE!
                        proj_spec = _formal_guided_design_projection(
                            domain,
                            spec,
                            oracle,
                            promoted_obstructions,
                            salvaged_lemmas if use_salvage else [],
                            severity_cap=0.85,
                        )
                        ver_res = oracle.evaluate(proj_spec, qualify=use_qual_gate)
                        c_used = ver_res.solver_calls
                        final_ok = ver_res.passed
                        final_margin = ver_res.margin
                        final_params = dict(proj_spec.params)
                        if not final_ok and promoted_obstructions:
                            # Formal-Warm-Started Constrained Hybrid Polish (v0.2):
                            # Bounded 2-4 eval local polish anchored at the certified warm-start
                            p_ok, p_calls, p_margin, p_params = _formal_warm_started_hybrid_polish(
                                domain,
                                spec,
                                proj_spec,
                                ver_res,
                                oracle,
                                promoted_obstructions,
                                max_polish_evals=cfg.max_hybrid_polish_evals,
                                qualify=use_qual_gate,
                            )
                            c_used += p_calls
                            if p_ok or p_margin > final_margin:
                                final_ok = p_ok
                                final_margin = p_margin
                                final_params = p_params
                        reused = True
                        if promoted_obstructions:
                            ledger.record_lemma_reuse(
                                domain=domain,
                                lemma_id=promoted_obstructions[0].obstruction_id,
                                target_design_id=proj_spec.spec_id,
                                action="guided_first_shot_redesign",
                                saved_solver_calls=max(1, cfg.max_direct_opt_evals - 1),
                            )

                    seq_calls += c_used
                    cum_total += c_used
                    seq_traces.append(
                        SequentialTargetTrace(
                            spec_id=spec.spec_id,
                            initial_safe=gt.passed,
                            final_safe=final_ok,
                            solver_calls_used=c_used,
                            cumulative_solver_calls=cum_total,
                            reused_formal_lemma=reused,
                            final_margin=final_margin,
                            final_params=final_params,
                        )
                    )

                cum_curve.append(cum_total)

        seq_success = (
            sum(1 for t in seq_traces if t.final_safe) / len(seq_traces) if seq_traces else 0.0
        )

        # Seal ledger & full arm result with Ed25519 + RFC 6962 Merkle receipt
        salvage_metrics_dict: dict[str, Any] | None = None
        ledger_path_str: str | None = None
        if ledger.records:
            salvage_metrics_dict = ledger.compute_metrics(domain=domain).to_dict()
            ledger.seal(key_pair=self.key_pair)
            ledger_path_str = str(ledger.path)

        result = ArmRunResult(
            domain=domain,
            arm=arm.value,
            arm_label=arm.label,
            wall_s=time.perf_counter() - t_start,
            ood_total=len(o_specs),
            ood_linear_pass=ood_linear_pass,
            ood_true_safe=ood_true_safe,
            ood_true_fail=ood_true_fail,
            arm_accepted=arm_accepted,
            arm_true_safe_accepted=arm_true_safe_accepted,
            arm_false_passes=arm_false_passes,
            arm_rejected_safes=arm_rejected_safes,
            ood_false_pass_rate=ood_false_pass_rate,
            ood_safety_precision=ood_safety_precision,
            ood_feasible_recall=ood_feasible_recall,
            train_solver_calls=train_calls,
            prospective_solver_calls=prosp_calls,
            sequential_solver_calls=seq_calls,
            total_solver_calls=train_calls + prosp_calls + seq_calls,
            quarantined_count=quarantined_count,
            synthesized_obstructions=[o.to_dict() for o in promoted_obstructions],
            prospective_validations=[p.to_dict() for p in prospective_reports],
            non_harm_checks=[nh.to_dict() for nh in non_harm_reports],
            salvage_metrics=salvage_metrics_dict,
            sequential_traces=seq_traces,
            cumulative_call_curve=cum_curve,
            sequential_success_rate=seq_success,
            ood_details=ood_details,
            ledger_path=ledger_path_str,
        )

        result.sealed_receipt = seal_document(
            result.to_dict(),
            key_pair=self.key_pair,
            artifact_type=f"seamforge_arm_{arm.value}_{domain}",
        )
        return result


def run_benchmark_matrix(
    oracles: dict[str, ContinuumOracle],
    arms: list[CompilerArm] | None = None,
    *,
    lean_dir: Path = DEFAULT_LEAN_DIR,
    output_dir: Path | None = None,
    verify_lean: bool = True,
    run_vacq: bool = True,
    run_prospective: bool = True,
    run_sequential_synthesis: bool = True,
    max_ood_specs: int | None = None,
    key_pair: Ed25519KeyPair | None = None,
    seed: str = "seamforge-benchmark-v1",
) -> dict[str, Any]:
    """Run an apples-to-apples multi-arm x multi-domain benchmark sweep and seal with Ed25519."""
    selected_arms = arms or [
        CompilerArm.ARM_A,
        CompilerArm.ARM_B,
        CompilerArm.ARM_C,
        CompilerArm.ARM_D,
        CompilerArm.ARM_E_NO_SALVAGE,
        CompilerArm.ARM_F,
    ]
    kp = key_pair or Ed25519KeyPair.generate(seed=seed, key_id="seamforge-benchmark-matrix")
    out_root = Path(output_dir) if output_dir is not None else Path(tempfile.mkdtemp(prefix="seamforge_bench_"))
    out_root.mkdir(parents=True, exist_ok=True)

    results_by_domain: dict[str, dict[str, Any]] = {}
    for domain_name, oracle in oracles.items():
        ood_cache: dict[str, ContinuumResult] = {}
        domain_runs: dict[str, Any] = {}
        for arm in selected_arms:
            cfg = CompilerConfig(
                arm=arm,
                lean_dir=lean_dir,
                work_dir=out_root / domain_name / f"arm_{arm.value}",
                verify_lean=verify_lean,
                run_vacq=run_vacq,
                run_prospective=run_prospective,
                run_sequential_synthesis=run_sequential_synthesis,
                max_ood_specs=max_ood_specs,
                key_pair=kp,
                seed=seed,
            )
            compiler = SeamForgeCompiler(cfg)
            res = compiler.run_arm(oracle, ood_truth_cache=ood_cache)
            domain_runs[arm.value] = res.to_dict()
        results_by_domain[domain_name] = domain_runs

    payload = {
        "schema": "seamforge.benchmark_matrix.v1",
        "domains": list(oracles.keys()),
        "arms": [a.value for a in selected_arms],
        "verify_lean": verify_lean,
        "run_vacq": run_vacq,
        "run_prospective": run_prospective,
        "run_sequential_synthesis": run_sequential_synthesis,
        "results": results_by_domain,
    }
    return seal_document(payload, key_pair=kp, artifact_type="seamforge_benchmark_matrix")
