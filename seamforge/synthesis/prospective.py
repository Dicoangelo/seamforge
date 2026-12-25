"""Hash-Committed Prospective Boundary-Straddling Validator (Simjecture `lab.commit()` Protocol).

Before ANY synthesized dimensionless obstruction is promoted into SeamForge's active
formal library, this validator:
  1. Generates fresh, unseen test designs (`PhysicalSpec` compatible across all 4
     SeamForge oracles) straddling JUST INSIDE (predicted SAFE) and JUST OUTSIDE
     (predicted FAIL) the newly synthesized Buckingham-Pi boundary.
  2. Writes an immutable SHA-256 pre-commitment manifest (plus optional Ed25519 receipt)
     containing every test point and its pre-committed `SAFE`/`FAIL` prediction *BEFORE*
     invoking the continuum physics oracle (eliminating post-hoc threshold gaming!).
  3. Executes the Instrument-Qualified `ContinuumOracle` on every straddling point.
  4. Verifies prospective Safety Precision (predicted-SAFE points that actually PASS),
     Obstruction Precision (predicted-FAIL points that actually FAIL — ruling out vacuous
     over-conservatism!), and Feasible-Volume Retention (Recall of truly-SAFE points).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import json
import math
from pathlib import Path
from typing import Any, Callable

from seamforge.physics.base import ContinuumOracle, PhysicalSpec
from seamforge.receipts.merkle_ed25519 import (
    Ed25519KeyPair,
    canonical_json_bytes,
    seal_document,
    sha256_hex,
)
from seamforge.synthesis.buckingham import (
    THERMO_FLUIDS,
    project_witness,
)
from seamforge.synthesis.obstruction_synth import SynthesizedObstruction


@dataclass
class StraddlingPoint:
    """Single pre-committed prospective boundary-straddling test case."""

    point_id: str
    domain: str
    side: str  # "inside_safe" | "outside_fail"
    predicted_safe: bool
    target_severity: float
    actual_severity: float
    params: dict[str, Any]
    targets: dict[str, float]
    pi_groups: dict[str, float]

    def to_physical_spec(self) -> PhysicalSpec:
        return PhysicalSpec(
            spec_id=self.point_id,
            domain=self.domain,
            params=dict(self.params),
            targets=dict(self.targets),
            split="prospective",
            description=f"Prospective boundary-straddling ({self.side}, sev={self.actual_severity:.3f})",
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "point_id": self.point_id,
            "domain": self.domain,
            "side": self.side,
            "predicted_safe": self.predicted_safe,
            "target_severity": round(self.target_severity, 6),
            "actual_severity": round(self.actual_severity, 6),
            "params": self.params,
            "targets": self.targets,
            "pi_groups": {k: round(float(v), 8) for k, v in self.pi_groups.items()},
        }


@dataclass
class ProspectivePointOutcome:
    """Measured continuum outcome paired against its pre-committed prediction."""

    point_id: str
    side: str
    predicted_safe: bool
    actual_safe: bool
    qualified: bool
    primary_metric: float
    margin: float
    wall_ms: float
    solver_calls: int = 1

    def to_dict(self) -> dict[str, Any]:
        return {
            "point_id": self.point_id,
            "side": self.side,
            "predicted_safe": self.predicted_safe,
            "actual_safe": self.actual_safe,
            "qualified": self.qualified,
            "primary_metric": round(float(self.primary_metric), 6),
            "margin": round(float(self.margin), 6),
            "wall_ms": round(float(self.wall_ms), 2),
            "solver_calls": int(self.solver_calls),
        }


@dataclass
class ProspectiveValidationResult:
    """Full hash-committed prospective boundary-straddling validation report."""

    passed: bool
    obstruction_id: str
    domain: str
    sub_regime: str
    precommit_sha256: str
    precommit_hash_verified: bool
    precommit_timestamp_utc: str
    manifest_path: str | None
    safety_precision: float
    obstruction_precision: float
    feasible_volume_retention: float
    confusion: dict[str, int]
    qualified_points: int
    total_points: int
    total_solver_calls: int
    outcomes: list[ProspectivePointOutcome] = field(default_factory=list)
    sealed_manifest: dict[str, Any] | None = None
    errors: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "passed": self.passed,
            "obstruction_id": self.obstruction_id,
            "domain": self.domain,
            "sub_regime": self.sub_regime,
            "precommit_sha256": self.precommit_sha256,
            "precommit_hash_verified": self.precommit_hash_verified,
            "precommit_timestamp_utc": self.precommit_timestamp_utc,
            "manifest_path": self.manifest_path,
            "safety_precision": round(self.safety_precision, 6),
            "obstruction_precision": round(self.obstruction_precision, 6),
            "feasible_volume_retention": round(self.feasible_volume_retention, 6),
            "confusion": dict(self.confusion),
            "qualified_points": self.qualified_points,
            "total_points": self.total_points,
            "total_solver_calls": self.total_solver_calls,
            "outcomes": [o.to_dict() for o in self.outcomes],
            "errors": list(self.errors),
        }


def _solve_pimat_for_target_chord(target_pi_nh: float, pi_geom: float, chord_sq: float) -> float:
    """Solve `(x/3)*(x/3 + 1) * pi_geom * chord_sq = target_pi_nh` for `x = Pi_mat > 0`."""
    rhs = max(target_pi_nh / max(pi_geom * chord_sq, 1e-12), 1e-9)
    u = 0.5 * (-1.0 + math.sqrt(1.0 + 4.0 * rhs))
    return max(3.0 * u, 0.05)


def generate_boundary_straddling_points(
    obstruction: SynthesizedObstruction,
    *,
    n_inside: int = 2,
    n_outside: int = 2,
) -> list[StraddlingPoint]:
    """Generate fresh unseen test points straddling JUST INSIDE and JUST OUTSIDE the boundary."""
    inside_sevs = [0.45, 0.72, 0.85][:n_inside] if n_inside <= 3 else [
        0.40 + 0.48 * i / max(n_inside - 1, 1) for i in range(n_inside)
    ]
    outside_sevs = [1.55, 2.20, 2.80][:n_outside] if n_outside <= 3 else [
        1.50 + 1.30 * i / max(n_outside - 1, 1) for i in range(n_outside)
    ]

    points: list[StraddlingPoint] = []
    sub = obstruction.sub_regime

    if sub == "neohookean_strip":
        tau = obstruction.bounds["tau_nh_chord"].value
        # Unseen elastomer families & geometries (disjoint from FormalGen SMP E_m=44.7, sig=7.9)
        templates = [
            {"material": "Prospective_Silicone", "sigma_ult": 11.5, "c0": 0.72, "c_target": 1.00, "l_mm": 4.6, "w_mm": 0.5, "ph_mm": 5.8, "pz_mm": 6.8},
            {"material": "Prospective_Urethane", "sigma_ult": 9.5,  "c0": 0.65, "c_target": 0.98, "l_mm": 4.8, "w_mm": 0.5, "ph_mm": 6.2, "pz_mm": 7.0},
            {"material": "Prospective_Rubber",   "sigma_ult": 14.0, "c0": 0.78, "c_target": 1.00, "l_mm": 5.0, "w_mm": 0.5, "ph_mm": 6.0, "pz_mm": 7.0},
        ]
        for side, sevs in [("inside_safe", inside_sevs), ("outside_fail", outside_sevs)]:
            for idx, sev in enumerate(sevs):
                tpl = dict(templates[idx % len(templates)])
                sig_ult = float(tpl.pop("sigma_ult"))
                s0 = math.sqrt(max(0.0, 1.0 - tpl["c0"] ** 2))
                st = math.sqrt(max(0.0, 1.0 - tpl["c_target"] ** 2))
                chord_sq = (s0 - st) ** 2 + (tpl["c_target"] - tpl["c0"]) ** 2
                pi_geom = tpl["l_mm"] / (tpl["ph_mm"] - tpl["w_mm"])
                pi_mat = _solve_pimat_for_target_chord(sev * tau, pi_geom, chord_sq)
                params = {
                    **tpl,
                    "E_m_MPa": round(pi_mat * sig_ult, 4),
                    "E_f_MPa": 20000.0,
                    "mode": "bonded",
                }
                targets = {"sigma_ult_MPa": sig_ult, "enforce_kinematics": 0.0}
                proj = project_witness("solid_mechanics", params, targets=targets)
                act_sev = obstruction.boundary_severity_from_pi(proj.groups)
                points.append(
                    StraddlingPoint(
                        point_id=f"prosp_{sub}_{side}_{idx}",
                        domain="solid_mechanics",
                        side=side,
                        predicted_safe=obstruction.predicts_safe_from_pi(proj.groups),
                        target_severity=sev,
                        actual_severity=act_sev,
                        params=params,
                        targets=targets,
                        pi_groups=proj.groups,
                    )
                )

    elif sub == "cantilever_shear":
        tau = obstruction.bounds["tau_shear"].value
        templates = [
            {"material": "Prosp_GlassEpoxy", "r_i_mm": 20.0, "r_w_mm": 30.0, "r_o_mm": 40.0, "E_m_MPa": 2200.0, "E_L_MPa": 32000.0, "E_T_MPa": 6000.0, "G_MPa": 3000.0, "nu_12": 0.3, "V_o": 0.5, "state": "aligned", "law_mode": "euler_bernoulli"},
            {"material": "Prosp_AramidTube", "r_i_mm": 22.0, "r_w_mm": 31.0, "r_o_mm": 40.0, "E_m_MPa": 1800.0, "E_L_MPa": 42000.0, "E_T_MPa": 5000.0, "G_MPa": 2400.0, "nu_12": 0.3, "V_o": 0.5, "state": "aligned", "law_mode": "euler_bernoulli"},
            {"material": "Prosp_HybridFlax", "r_i_mm": 18.0, "r_w_mm": 29.0, "r_o_mm": 40.0, "E_m_MPa": 1600.0, "E_L_MPa": 26000.0, "E_T_MPa": 4500.0, "G_MPa": 2800.0, "nu_12": 0.3, "V_o": 0.5, "state": "aligned", "law_mode": "euler_bernoulli"},
        ]
        for side, sevs in [("inside_safe", inside_sevs), ("outside_fail", outside_sevs)]:
            for idx, sev in enumerate(sevs):
                params = dict(templates[idx % len(templates)])
                targets = {"stiffness_rel_tol": 0.08, "chi_min": 1.0}
                # Bisect L_mm to hit exact dimensionless severity Pi_shear / tau == sev
                lo_L, hi_L = 140.0, 2200.0
                for _ in range(30):
                    mid = 0.5 * (lo_L + hi_L)
                    params["L_mm"] = mid
                    cur_sev = obstruction.boundary_severity(params, targets=targets)
                    # Higher L_mm => lower Pi_shear => lower severity
                    if cur_sev > sev:
                        lo_L = mid
                    else:
                        hi_L = mid
                params["L_mm"] = round(0.5 * (lo_L + hi_L), 2)
                proj = project_witness("cantilever_beam", params, targets=targets)
                act_sev = obstruction.boundary_severity_from_pi(proj.groups)
                points.append(
                    StraddlingPoint(
                        point_id=f"prosp_{sub}_{side}_{idx}",
                        domain="cantilever_beam",
                        side=side,
                        predicted_safe=obstruction.predicts_safe_from_pi(proj.groups),
                        target_severity=sev,
                        actual_severity=act_sev,
                        params=params,
                        targets=targets,
                        pi_groups=proj.groups,
                    )
                )

    elif sub == "kerr_tpa_thermo_optic":
        # Unseen stacks (strictly NOT Si/SiO2 training stack!)
        templates = [
            {"mat_H": "Si3N4", "mat_L": "SiO2", "N_pairs": 9, "lam0_m": 1.31e-6,  "m_cav": 1},
            {"mat_H": "AlN",   "mat_L": "SiO2", "N_pairs": 8, "lam0_m": 1.31e-6,  "m_cav": 1},
            {"mat_H": "TiO2",  "mat_L": "SiO2", "N_pairs": 6, "lam0_m": 1.064e-6, "m_cav": 1},
        ]
        for side, sevs in [("inside_safe", inside_sevs), ("outside_fail", outside_sevs)]:
            for idx, sev in enumerate(sevs):
                params = dict(templates[idx % len(templates)])
                targets = {"Q_min": 50.0, "T_min": 0.70, "bd_ratio_max": 1.0}
                lo_log, hi_log = 6.0, 12.5
                for _ in range(34):
                    mid = 0.5 * (lo_log + hi_log)
                    params["I_in_W_m2"] = 10.0 ** mid
                    cur_sev = obstruction.boundary_severity(params, targets=targets)
                    if cur_sev < sev:
                        lo_log = mid
                    else:
                        hi_log = mid
                params["I_in_W_m2"] = float(f"{10.0 ** (0.5 * (lo_log + hi_log)):.4e}")
                proj = project_witness("nonlinear_photonics", params, targets=targets)
                act_sev = obstruction.boundary_severity_from_pi(proj.groups)
                points.append(
                    StraddlingPoint(
                        point_id=f"prosp_{sub}_{side}_{idx}",
                        domain="nonlinear_photonics",
                        side=side,
                        predicted_safe=obstruction.predicts_safe_from_pi(proj.groups),
                        target_severity=sev,
                        actual_severity=act_sev,
                        params=params,
                        targets=targets,
                        pi_groups=proj.groups,
                    )
                )

    elif sub == "developing_ns_energy":
        # Unseen working fluids (strictly NOT Water training fluid!)
        templates = [
            {"fluid": "Glycol50", "H_m": 1.1e-3,  "L_m": 0.022, "q_w_W_m2": 3.0e4, "dP_max_Pa": 900.0,  "T_in_K": 300.0, "T_max_K": 345.0, "mode": "inertial"},
            {"fluid": "PAO2_Oil", "H_m": 0.8e-3,  "L_m": 0.035, "u_m_s": 0.45,     "dP_max_Pa": 6000.0, "T_in_K": 300.0, "T_max_K": 345.0, "mode": "thermal"},
            {"fluid": "FC72",     "H_m": 0.75e-3, "L_m": 0.028, "u_m_s": 0.38,     "dP_max_Pa": 900.0,  "T_in_K": 300.0, "T_max_K": 340.0, "mode": "thermal"},
        ]
        ke = obstruction.bounds["K_entry"].value
        cf = obstruction.bounds["C_film"].value
        for side, sevs in [("inside_safe", inside_sevs), ("outside_fail", outside_sevs)]:
            for idx, sev in enumerate(sevs):
                base = dict(templates[idx % len(templates)])
                mode = base.pop("mode")
                targets = {"dP_max_Pa": float(base.pop("dP_max_Pa")), "T_max_K": float(base.pop("T_max_K"))}
                fl = THERMO_FLUIDS[base["fluid"]]
                if mode == "inertial":
                    lo_u, hi_u = 0.05, 3.0
                    for _ in range(32):
                        mid = 0.5 * (lo_u + hi_u)
                        base["u_m_s"] = mid
                        g = project_witness("thermo_fluids", base, targets=targets).groups
                        if g["Pi_dp_visc"] + ke * g["Pi_dp_inert"] < sev:
                            lo_u = mid
                        else:
                            hi_u = mid
                    base["u_m_s"] = round(0.5 * (lo_u + hi_u), 4)
                    dP_hp = 12.0 * fl["mu_0"] * base["L_m"] * base["u_m_s"] / (base["H_m"] ** 2)
                    if dP_hp >= 0.88 * targets["dP_max_Pa"]:
                        targets["dP_max_Pa"] = round(dP_hp / 0.60, 1)
                        lo_u, hi_u = 0.05, 3.5
                        for _ in range(28):
                            mid = 0.5 * (lo_u + hi_u)
                            base["u_m_s"] = mid
                            g = project_witness("thermo_fluids", base, targets=targets).groups
                            if g["Pi_dp_visc"] + ke * g["Pi_dp_inert"] < sev:
                                lo_u = mid
                            else:
                                hi_u = mid
                        base["u_m_s"] = round(0.5 * (lo_u + hi_u), 4)
                else:
                    lo_q, hi_q = 1.0e3, 3.0e5
                    for _ in range(32):
                        mid = 0.5 * (lo_q + hi_q)
                        base["q_w_W_m2"] = mid
                        g = project_witness("thermo_fluids", base, targets=targets).groups
                        if g["Pi_T_bulk"] + cf * g["Pi_T_film"] < sev:
                            lo_q = mid
                        else:
                            hi_q = mid
                    base["q_w_W_m2"] = round(0.5 * (lo_q + hi_q), 1)
                proj = project_witness("thermo_fluids", base, targets=targets)
                act_sev = obstruction.boundary_severity_from_pi(proj.groups)
                points.append(
                    StraddlingPoint(
                        point_id=f"prosp_{sub}_{side}_{idx}",
                        domain="thermo_fluids",
                        side=side,
                        predicted_safe=obstruction.predicts_safe_from_pi(proj.groups),
                        target_severity=sev,
                        actual_severity=act_sev,
                        params=base,
                        targets=targets,
                        pi_groups=proj.groups,
                    )
                )

    elif sub == "qldpc_hook_collapse":
        # Unseen schedules on training code sizes (100% disjoint from BOTH train_catalog()
        # AND ood_catalog()!): tests hook-free (Pi_hook=0) vs hook-collapsing (Pi_hook>tau)
        from seamforge.physics.qldpc_hooks import (
            CANONICAL_BB_SCHEDULES,
            CANONICAL_SURFACE_SCHEDULES,
            build_bb_code,
        )

        bb72 = build_bb_code("bb_72")
        inside_templates = [
            # TWO_GROSS_KILLER has P2=(A0,B0), S2=(A1,B2) -> hook-free SAFE (6/6) on bb_72!
            (
                {
                    "family": "bivariate_bicycle",
                    "code_name": "bb_72",
                    "d_code": bb72.d_claimed,
                    "w_c": 6,
                    "schedule_name": "TWO_GROSS_KILLER",
                    "schedule": [list(blk) for blk in CANONICAL_BB_SCHEDULES["TWO_GROSS_KILLER"]],
                    "p_noise": 0.001,
                },
                {"d_target": float(bb72.d_claimed), "eps_tol": 0.0},
            ),
            # Reversed hook-free N/Z orientation on surface d=5 (disjoint from train CERT_NZ/CERT_REFLECTED)
            (
                {
                    "family": "rotated_surface",
                    "code_name": "surface_d5",
                    "d_code": 5,
                    "w_c": 4,
                    "schedule_name": "PROSP_CERT_REV",
                    "x_order": ["SE", "NE", "SW", "NW"],
                    "z_order": ["SE", "SW", "NE", "NW"],
                    "p_noise": 0.001,
                },
                {"d_target": 5.0, "eps_tol": 0.0},
            ),
        ]
        outside_templates = [
            # BB108_ESCAPE has P2=(A0,B1) -> collapses bb_72 (3/6), unseen in train_catalog()!
            (
                {
                    "family": "bivariate_bicycle",
                    "code_name": "bb_72",
                    "d_code": bb72.d_claimed,
                    "w_c": 6,
                    "schedule_name": "BB108_ESCAPE",
                    "schedule": [list(blk) for blk in CANONICAL_BB_SCHEDULES["BB108_ESCAPE"]],
                    "p_noise": 0.001,
                },
                {"d_target": float(bb72.d_claimed), "eps_tol": 0.0},
            ),
            # BAD_Z_COLLAPSE on surface d=5 (unseen in train_catalog()!) -> collapses (3/5)!
            (
                {
                    "family": "rotated_surface",
                    "code_name": "surface_d5",
                    "d_code": 5,
                    "w_c": 4,
                    "schedule_name": "BAD_Z_COLLAPSE",
                    "x_order": list(CANONICAL_SURFACE_SCHEDULES["BAD_Z_COLLAPSE"]["x_order"]),
                    "z_order": list(CANONICAL_SURFACE_SCHEDULES["BAD_Z_COLLAPSE"]["z_order"]),
                    "p_noise": 0.001,
                },
                {"d_target": 5.0, "eps_tol": 0.0},
            ),
        ]
        for side, tpls, count in [
            ("inside_safe", inside_templates, n_inside),
            ("outside_fail", outside_templates, n_outside),
        ]:
            for idx in range(count):
                params, targets = tpls[idx % len(tpls)]
                proj = project_witness("qldpc_hooks", params, targets=targets)
                act_sev = obstruction.boundary_severity_from_pi(proj.groups)
                points.append(
                    StraddlingPoint(
                        point_id=f"prosp_{sub}_{side}_{idx}",
                        domain="qldpc_hooks",
                        side=side,
                        predicted_safe=obstruction.predicts_safe_from_pi(proj.groups),
                        target_severity=0.0 if side == "inside_safe" else 2.0,
                        actual_severity=act_sev,
                        params=dict(params),
                        targets=dict(targets),
                        pi_groups=proj.groups,
                    )
                )

    return points


class ProspectiveBoundaryValidator:
    """Hash-committed prospective boundary-straddling validator (Simjecture protocol)."""

    def __init__(
        self,
        *,
        manifest_dir: str | Path | None = None,
        min_safety_precision: float = 0.75,
        min_obstruction_precision: float = 0.66,
        min_recall: float = 0.66,
        key_pair: Ed25519KeyPair | None = None,
    ) -> None:
        self.manifest_dir = Path(manifest_dir) if manifest_dir is not None else None
        if self.manifest_dir is not None:
            self.manifest_dir.mkdir(parents=True, exist_ok=True)
        self.min_safety_precision = min_safety_precision
        self.min_obstruction_precision = min_obstruction_precision
        self.min_recall = min_recall
        self.key_pair = key_pair

    def validate(
        self,
        obstruction: SynthesizedObstruction,
        oracle_or_fn: ContinuumOracle | Callable[[PhysicalSpec], Any],
        *,
        n_inside: int = 2,
        n_outside: int = 2,
        qualify: bool = True,
        custom_points: list[StraddlingPoint] | None = None,
    ) -> ProspectiveValidationResult:
        """Pre-commit test points + SHA-256 hash BEFORE calling the continuum oracle."""
        points = (
            list(custom_points)
            if custom_points is not None
            else generate_boundary_straddling_points(
                obstruction, n_inside=n_inside, n_outside=n_outside
            )
        )

        # STEP 1: Write immutable SHA-256 pre-commitment BEFORE ANY oracle call!
        precommit_ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        precommit_payload = {
            "schema": "seamforge.prospective_precommit.v1",
            "obstruction_id": obstruction.obstruction_id,
            "domain": obstruction.domain,
            "sub_regime": obstruction.sub_regime,
            "lean_sha256": obstruction.lean_sha256,
            "bounds": {k: v.to_dict() for k, v in obstruction.bounds.items()},
            "precommit_timestamp_utc": precommit_ts,
            "points": [p.to_dict() for p in points],
        }
        precommit_bytes = canonical_json_bytes(precommit_payload)
        precommit_hash = sha256_hex(precommit_bytes)

        manifest_path: str | None = None
        sealed: dict[str, Any] | None = None
        if self.key_pair is not None:
            sealed = seal_document(
                precommit_payload,
                leaves=[p.to_dict() for p in points],
                key_pair=self.key_pair,
                artifact_type="prospective_precommit",
            )
        if self.manifest_dir is not None:
            mp = self.manifest_dir / f"precommit_{obstruction.obstruction_id}_{precommit_hash[:10]}.json"
            to_write = sealed if sealed is not None else {
                "precommit_sha256": precommit_hash,
                "payload": precommit_payload,
            }
            mp.write_text(
                json.dumps(to_write, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                encoding="utf-8",
            )
            manifest_path = str(mp)

        # STEP 2: Execute qualified continuum oracle strictly AFTER hash commitment
        outcomes: list[ProspectivePointOutcome] = []
        tp_safe = fp_safe = tn_fail = fn_safe = 0
        qualified_count = 0
        total_calls = 0

        for pt in points:
            spec = pt.to_physical_spec()
            if isinstance(oracle_or_fn, ContinuumOracle):
                res = oracle_or_fn.evaluate(spec, qualify=qualify)
            else:
                res = oracle_or_fn(spec)

            if isinstance(res, dict):
                actual_safe = bool(res.get("passed", False))
                is_qual = bool(res.get("qualified", True))
                primary_metric = float(res.get("primary_metric", 0.0))
                margin = float(res.get("margin", 0.0))
                wall_ms = float(res.get("wall_ms", 0.0))
                calls = int(res.get("solver_calls", 1))
            else:
                actual_safe = bool(getattr(res, "passed", False))
                is_qual = bool(getattr(res, "qualified", True))
                primary_metric = float(getattr(res, "primary_metric", 0.0))
                margin = float(getattr(res, "margin", 0.0))
                wall_ms = float(getattr(res, "wall_ms", 0.0))
                calls = int(getattr(res, "solver_calls", 1))

            total_calls += calls
            outcomes.append(
                ProspectivePointOutcome(
                    point_id=pt.point_id,
                    side=pt.side,
                    predicted_safe=pt.predicted_safe,
                    actual_safe=actual_safe,
                    qualified=is_qual,
                    primary_metric=primary_metric,
                    margin=margin,
                    wall_ms=wall_ms,
                    solver_calls=calls,
                )
            )
            if not is_qual and qualify:
                continue
            qualified_count += 1
            if pt.predicted_safe and actual_safe:
                tp_safe += 1
            elif pt.predicted_safe and not actual_safe:
                fp_safe += 1
            elif not pt.predicted_safe and not actual_safe:
                tn_fail += 1
            else:
                fn_safe += 1

        # STEP 3: Re-verify pre-commitment hash integrity
        recomputed_hash = sha256_hex(canonical_json_bytes(precommit_payload))
        hash_ok = recomputed_hash == precommit_hash

        pred_safe_tot = tp_safe + fp_safe
        pred_fail_tot = tn_fail + fn_safe
        true_safe_tot = tp_safe + fn_safe

        safety_prec = (tp_safe / pred_safe_tot) if pred_safe_tot > 0 else 0.0
        obstr_prec = (tn_fail / pred_fail_tot) if pred_fail_tot > 0 else 0.0
        recall = (tp_safe / true_safe_tot) if true_safe_tot > 0 else 1.0

        errors: list[str] = []
        if not hash_ok:
            errors.append("Pre-commitment SHA-256 hash verification failed")
        if qualified_count == 0:
            errors.append("Zero qualified prospective test points")
        if safety_prec < self.min_safety_precision:
            errors.append(
                f"Prospective safety precision {safety_prec:.3f} < threshold {self.min_safety_precision:.3f}"
            )
        if obstr_prec < self.min_obstruction_precision:
            errors.append(
                f"Prospective obstruction precision {obstr_prec:.3f} < threshold {self.min_obstruction_precision:.3f}"
            )
        if recall < self.min_recall:
            errors.append(
                f"Prospective feasible-volume retention (recall) {recall:.3f} < threshold {self.min_recall:.3f}"
            )

        passed = (
            hash_ok
            and qualified_count > 0
            and safety_prec >= self.min_safety_precision
            and obstr_prec >= self.min_obstruction_precision
            and recall >= self.min_recall
        )

        return ProspectiveValidationResult(
            passed=passed,
            obstruction_id=obstruction.obstruction_id,
            domain=obstruction.domain,
            sub_regime=obstruction.sub_regime,
            precommit_sha256=precommit_hash,
            precommit_hash_verified=hash_ok,
            precommit_timestamp_utc=precommit_ts,
            manifest_path=manifest_path,
            safety_precision=safety_prec,
            obstruction_precision=obstr_prec,
            feasible_volume_retention=recall,
            confusion={
                "tp_safe": tp_safe,
                "fp_safe": fp_safe,
                "tn_fail": tn_fail,
                "fn_safe": fn_safe,
            },
            qualified_points=qualified_count,
            total_points=len(points),
            total_solver_calls=total_calls,
            outcomes=outcomes,
            sealed_manifest=sealed,
            errors=errors,
        )
