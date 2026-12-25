"""Mandatory Instrument Qualification Gate & Synthetic Coarse-Mesh Negative Control.

Implements the dual-route verification discipline synthesized from:
  - Simjecture (arXiv:2611.03721): Instrument qualification (I -> I') before
    scientific claim falsification, ensuring extrapolated discretization intervals
    I_Q(x*) stay strictly separated from predicted safe targets.
  - Vlasov-Maxwell Audit (arXiv:2611.23319, Table S1): 4-tier evidence grading
    (Tiers A-D), preventing unqualified Tier-D numerical artifacts from poisoning
    Lean 4 obstruction libraries.

Includes ``CoarseMeshFaultInjector``, a live synthetic coarse-mesh / buggy-solver
negative control proving that under-resolved grids, unconverged Newton iterations,
broken conservation laws, and spurious coarse verdict flips are 100% quarantined
(``qualified=False``, ``evidence_tier="D"``) and blocked from Lean synthesis.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

from seamforge.physics.base import (
    ContinuumOracle,
    ContinuumResult,
    EvidenceTier,
    LinearScreenResult,
    PhysicalSpec,
    RawContinuumRun,
    _sanitize_float,
    _sanitize_mapping,
)


class QualificationQuarantineError(RuntimeError):
    """Raised when an unqualified Tier-D physics run attempts to trigger Lean synthesis."""


@dataclass(frozen=True)
class QualificationPolicy:
    """Thresholds governing Instrument Qualification (h -> h/2 + residual + conservation)."""

    mesh_tol: float = 0.05
    residual_tol: float = 1e-5
    conservation_tol: float = 0.02
    require_verdict_agreement: bool = True
    richardson_safety_factor: float = 1.5
    coarse_resolution: str = "standard"
    fine_resolution: str = "fine"


def can_synthesize_obstruction(result: ContinuumResult) -> tuple[bool, str]:
    """Check whether a ContinuumResult is legally authorized to trigger Lean synthesis.

    Returns ``(allowed, reason)``. Under-resolved, unconverged, conservation-violating,
    or Tier-D results are strictly rejected.
    """
    if not result.qualified:
        reasons = ", ".join(result.quarantine_reasons) or "unqualified"
        return False, f"QUARANTINED (qualified=False): {reasons}"
    if result.evidence_tier != EvidenceTier.C.value:
        return (
            False,
            f"QUARANTINED (evidence_tier={result.evidence_tier!r} != 'C'): "
            "only instrument-qualified Tier-C continuum runs may trigger Lean synthesis",
        )
    if result.quarantine_reasons:
        return False, f"QUARANTINED (reasons={result.quarantine_reasons})"
    if result.passed:
        return False, "No obstruction needed: physical spec passed qualified continuum oracle"
    if result.linear_passed is False:
        return False, "Already rejected by linear/formal pre-screen (not a Lean-PASS/Physics-FAIL seam)"
    return True, "AUTHORIZED: Tier-C instrument-qualified Lean-PASS / Physics-FAIL counterexample"


def require_qualified_for_synthesis(result: ContinuumResult) -> None:
    """Enforce hard quarantine gate before Lean obstruction synthesis."""
    allowed, reason = can_synthesize_obstruction(result)
    if not allowed:
        raise QualificationQuarantineError(reason)


def _compute_refinement_error(
    coarse: RawContinuumRun,
    fine: RawContinuumRun,
) -> tuple[float, dict[str, float]]:
    """Compute h -> h/2 relative convergence error on primary & secondary metrics."""
    per_metric: dict[str, float] = {}

    def rel_diff(v_c: float, v_f: float, floor: float = 1e-6) -> float:
        if not (math.isfinite(v_c) and math.isfinite(v_f)):
            return 1e6
        denom = max(abs(v_f), floor)
        return abs(v_f - v_c) / denom

    primary_err = rel_diff(coarse.primary_metric, fine.primary_metric, floor=1e-4)
    per_metric["primary_metric"] = primary_err

    c_qm = coarse.details.get("qualification_metrics")
    f_qm = fine.details.get("qualification_metrics")
    if isinstance(c_qm, dict) and isinstance(f_qm, dict):
        for key, f_val in f_qm.items():
            if key in c_qm:
                c_val = c_qm[key]
                # Use sensible floor so tiny quantities near zero don't create division artifacts
                floor = 0.5 if "angle" in key or "deg" in key else 1e-4
                per_metric[key] = rel_diff(float(c_val), float(f_val), floor=floor)

    max_err = max(per_metric.values()) if per_metric else primary_err
    return max_err, per_metric


class InstrumentQualificationGate:
    """Mandatory h -> h/2 mesh-convergence, residual, and conservation gate."""

    def __init__(self, policy: QualificationPolicy | None = None) -> None:
        self.policy = policy or QualificationPolicy()

    def qualify(
        self,
        oracle: ContinuumOracle,
        spec: PhysicalSpec,
        *,
        linear_result: LinearScreenResult | None = None,
        **kwargs: Any,
    ) -> ContinuumResult:
        """Execute coarse (h) and refined (h/2) continuum solves and grade Tiers C vs D."""
        p = self.policy
        raw_coarse = oracle.evaluate_raw(spec, resolution=p.coarse_resolution, **kwargs)
        raw_fine = oracle.evaluate_raw(spec, resolution=p.fine_resolution, **kwargs)

        reasons: list[str] = []

        # 1. Numerical finiteness sanity
        for tag, run in (("coarse", raw_coarse), ("fine", raw_fine)):
            if not (
                math.isfinite(run.primary_metric)
                and math.isfinite(run.margin)
                and math.isfinite(run.residual)
                and math.isfinite(run.conservation_error)
            ):
                reasons.append(f"non_finite_numeric_output_{tag}")

        # 2. Nonlinear Newton / PDE equilibrium residual check
        if not raw_coarse.converged:
            reasons.append(f"coarse_solver_not_converged(res={raw_coarse.residual:.3e})")
        if not raw_fine.converged:
            reasons.append(f"fine_solver_not_converged(res={raw_fine.residual:.3e})")
        worst_residual = max(raw_coarse.residual, raw_fine.residual)
        if not math.isfinite(worst_residual) or worst_residual > p.residual_tol:
            reasons.append(
                f"residual_exceeds_tol({worst_residual:.3e} > {p.residual_tol:.3e})"
            )

        # 3. Physical conservation / energy / flux / force-balance sanity
        worst_cons = max(raw_coarse.conservation_error, raw_fine.conservation_error)
        if not math.isfinite(worst_cons) or worst_cons > p.conservation_tol:
            reasons.append(
                f"conservation_error_exceeds_tol({worst_cons:.3e} > {p.conservation_tol:.3e})"
            )

        # 4. h -> h/2 mesh-refinement convergence check
        mesh_err, metric_errors = _compute_refinement_error(raw_coarse, raw_fine)
        if not math.isfinite(mesh_err) or mesh_err > p.mesh_tol:
            reasons.append(
                f"mesh_convergence_exceeds_tol({mesh_err:.4f} > {p.mesh_tol:.4f})"
            )

        # 5. Discretization verdict stability check (Simjecture I_Q separation)
        if p.require_verdict_agreement and (raw_coarse.passed != raw_fine.passed):
            reasons.append(
                f"verdict_flip_under_mesh_refinement(coarse={raw_coarse.passed}, fine={raw_fine.passed})"
            )

        delta_primary = (
            abs(raw_fine.primary_metric - raw_coarse.primary_metric)
            if (math.isfinite(raw_fine.primary_metric) and math.isfinite(raw_coarse.primary_metric))
            else 0.0
        )
        half_band = p.richardson_safety_factor * delta_primary
        richardson_interval = (
            _sanitize_float(raw_fine.primary_metric - half_band),
            _sanitize_float(raw_fine.primary_metric + half_band),
        )

        qualified = len(reasons) == 0
        tier = EvidenceTier.C.value if qualified else EvidenceTier.D.value

        return ContinuumResult(
            spec_id=spec.spec_id,
            domain=oracle.domain,
            passed=raw_fine.passed,
            primary_metric=_sanitize_float(raw_fine.primary_metric),
            margin=_sanitize_float(raw_fine.margin),
            witness=_sanitize_mapping(raw_fine.witness),
            residual=_sanitize_float(worst_residual, fallback=1e6),
            mesh_convergence_error=_sanitize_float(mesh_err, fallback=1e6),
            evidence_tier=tier,
            qualified=qualified,
            wall_ms=_sanitize_float(raw_coarse.wall_ms + raw_fine.wall_ms),
            solver_calls=2,
            linear_passed=linear_result.passed if linear_result is not None else None,
            conservation_error=_sanitize_float(worst_cons, fallback=1e6),
            quarantine_reasons=reasons,
            observables=_sanitize_mapping(raw_fine.observables),
            richardson_interval=richardson_interval,
            solver_name=raw_fine.solver_name,
            details={
                "policy": {
                    "mesh_tol": p.mesh_tol,
                    "residual_tol": p.residual_tol,
                    "conservation_tol": p.conservation_tol,
                    "coarse_resolution": p.coarse_resolution,
                    "fine_resolution": p.fine_resolution,
                },
                "metric_refinement_errors": _sanitize_mapping(metric_errors),
                "coarse_summary": {
                    "resolution": raw_coarse.resolution_tag,
                    "mesh_size": _sanitize_float(raw_coarse.mesh_size),
                    "dof_count": raw_coarse.dof_count,
                    "passed": raw_coarse.passed,
                    "primary_metric": _sanitize_float(raw_coarse.primary_metric),
                    "margin": _sanitize_float(raw_coarse.margin),
                    "residual": _sanitize_float(raw_coarse.residual),
                    "conservation_error": _sanitize_float(raw_coarse.conservation_error),
                    "wall_ms": _sanitize_float(raw_coarse.wall_ms),
                },
                "fine_summary": {
                    "resolution": raw_fine.resolution_tag,
                    "mesh_size": _sanitize_float(raw_fine.mesh_size),
                    "dof_count": raw_fine.dof_count,
                    "passed": raw_fine.passed,
                    "primary_metric": _sanitize_float(raw_fine.primary_metric),
                    "margin": _sanitize_float(raw_fine.margin),
                    "residual": _sanitize_float(raw_fine.residual),
                    "conservation_error": _sanitize_float(raw_fine.conservation_error),
                    "wall_ms": _sanitize_float(raw_fine.wall_ms),
                },
            },
        )


VALID_FAULT_MODES = (
    "coarse_mesh",
    "unconverged_newton",
    "conservation_violation",
    "spurious_coarse_failure",
)


class CoarseMeshFaultInjector(ContinuumOracle):
    """Synthetic Coarse-Mesh / Buggy-Solver Negative Control wrapper.

    Wraps any real ``ContinuumOracle`` and injects a genuine numerical artifact
    into the coarse evaluation pass so that ``InstrumentQualificationGate`` can
    be rigorously tested against library-poisoning attacks (mirroring the
    WarpX / FLASH under-resolution failure modes in arXiv:2611.23319 & 2611.03721).

    Fault modes:
        - ``"coarse_mesh"``: Executes the real solver on an intentionally coarse,
          under-resolved discretization (``resolution="coarse_fault"``) during
          the coarse pass while keeping the refined pass unmodified.
        - ``"unconverged_newton"``: Caps nonlinear Newton/Anderson iterations to
          1 on the coarse pass so equilibrium residual remains huge.
        - ``"conservation_violation"``: Injects a broken flux / force-balance bug
          into the coarse solver pass so ``conservation_error`` exceeds tolerance.
        - ``"spurious_coarse_failure"``: Simulates an under-resolved coarse solver
          falsely flagging a genuinely safe design as failed while the refined
          ``h/2`` pass succeeds (verdict flip quarantine).
    """

    def __init__(
        self,
        base_oracle: ContinuumOracle,
        fault_mode: str = "coarse_mesh",
    ) -> None:
        super().__init__()
        if fault_mode not in VALID_FAULT_MODES:
            raise ValueError(
                f"Unknown fault_mode {fault_mode!r}; expected one of {VALID_FAULT_MODES}"
            )
        self.base_oracle = base_oracle
        self.fault_mode = fault_mode
        self.domain = base_oracle.domain
        self.solver_name = f"{base_oracle.solver_name}[fault={fault_mode}]"

    def get_qualification_policy(self) -> QualificationPolicy:
        return self.base_oracle.get_qualification_policy()

    def linear_screen(self, spec: PhysicalSpec) -> LinearScreenResult:
        return self.base_oracle.linear_screen(spec)

    def buckingham_pi(
        self,
        spec: PhysicalSpec,
        raw: RawContinuumRun | None = None,
    ) -> dict[str, float]:
        return self.base_oracle.buckingham_pi(spec, raw)

    def train_catalog(self) -> list[PhysicalSpec]:
        return self.base_oracle.train_catalog()

    def ood_catalog(self) -> list[PhysicalSpec]:
        return self.base_oracle.ood_catalog()

    def evaluate_raw(
        self,
        spec: PhysicalSpec,
        resolution: str = "standard",
        **kwargs: Any,
    ) -> RawContinuumRun:
        self.total_solver_calls += 1
        # Inject fault into the coarse/standard pass; let fine h/2 reveal the artifact
        is_coarse_pass = resolution != "fine"

        if not is_coarse_pass:
            return self.base_oracle.evaluate_raw(spec, resolution=resolution, **kwargs)

        if self.fault_mode == "coarse_mesh":
            raw = self.base_oracle.evaluate_raw(
                spec, resolution="coarse_fault", **kwargs
            )
            raw.details["injected_fault"] = "coarse_mesh"
            return raw

        if self.fault_mode == "unconverged_newton":
            raw = self.base_oracle.evaluate_raw(
                spec, resolution="standard", max_iter=1, **kwargs
            )
            # Ensure even a linear/single-step solver reflects non-convergence under fault
            raw.converged = False
            raw.residual = max(raw.residual, 1.5e-1)
            raw.details["injected_fault"] = "unconverged_newton"
            return raw

        if self.fault_mode == "conservation_violation":
            raw = self.base_oracle.evaluate_raw(spec, resolution="standard", **kwargs)
            raw.conservation_error = max(raw.conservation_error, 0.25)
            raw.details["injected_fault"] = "conservation_violation"
            return raw

        # fault_mode == "spurious_coarse_failure"
        raw = self.base_oracle.evaluate_raw(spec, resolution="coarse_fault", **kwargs)
        raw.passed = False
        raw.margin = -abs(raw.margin) - 0.25
        raw.primary_metric = raw.primary_metric * 1.45 if raw.primary_metric != 0 else 1.0
        raw.details["injected_fault"] = "spurious_coarse_failure"
        return raw


def run_negative_control_suite(
    oracle_spec_pairs: list[tuple[ContinuumOracle, PhysicalSpec]],
    fault_modes: tuple[str, ...] = VALID_FAULT_MODES,
) -> dict[str, Any]:
    """Run synthetic coarse-mesh & buggy-solver negative controls across domains.

    Verifies that 100% of fault-injected runs are quarantined (``qualified=False``,
    ``evidence_tier="D"``) and rejected by ``can_synthesize_obstruction``.
    """
    records: list[dict[str, Any]] = []
    total = 0
    quarantined = 0
    blocked_from_synthesis = 0

    for oracle, spec in oracle_spec_pairs:
        for mode in fault_modes:
            total += 1
            faulty = CoarseMeshFaultInjector(oracle, fault_mode=mode)
            res = faulty.evaluate(spec, qualify=True)
            can_synth, synth_reason = can_synthesize_obstruction(res)
            is_quarantined = (not res.qualified) and (res.evidence_tier == EvidenceTier.D.value)
            if is_quarantined:
                quarantined += 1
            if not can_synth:
                blocked_from_synthesis += 1
            records.append(
                {
                    "domain": oracle.domain,
                    "spec_id": spec.spec_id,
                    "fault_mode": mode,
                    "qualified": res.qualified,
                    "evidence_tier": res.evidence_tier,
                    "mesh_convergence_error": res.mesh_convergence_error,
                    "residual": res.residual,
                    "conservation_error": res.conservation_error,
                    "quarantine_reasons": res.quarantine_reasons,
                    "synthesis_blocked": not can_synth,
                    "synthesis_gate_message": synth_reason,
                }
            )

    return {
        "total_fault_cases": total,
        "quarantined_cases": quarantined,
        "synthesis_blocked_cases": blocked_from_synthesis,
        "quarantine_rate": quarantined / max(total, 1),
        "poisoning_leaks": total - blocked_from_synthesis,
        "passed": (quarantined == total) and (blocked_from_synthesis == total),
        "records": records,
    }
