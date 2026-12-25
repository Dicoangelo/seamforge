"""Core interfaces and data contracts for SeamForge Continuum Physics Oracles.

All continuum physics suites (Solid Mechanics / MIT FormalGen Seam, Nonlinear
Photonics, Developing Thermo-Fluids) implement ``ContinuumOracle`` and emit
instrument-qualified ``ContinuumResult`` records tagged with 4-tier evidence
epistemology (Tiers A–D per arXiv:2611.23319 Table S1 & Simjecture 2611.03721).
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from enum import Enum
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from seamforge.physics.qualification import QualificationPolicy


class EvidenceTier(str, Enum):
    """4-tier evidence classification (adapted from arXiv:2611.23319 Table S1).

    - Tier A: Kernel-verified formal proof in Lean 4 (0 sorry, standard axioms only).
    - Tier B: Exact rational / Z3 SMT / closed-form analytical enclosure.
    - Tier C: Instrument-qualified converged nonlinear continuum PDE/FEM run
              passing h -> h/2 refinement, Newton/PDE residual, and conservation checks.
    - Tier D: Unqualified / under-resolved / non-converged numerical artifact or
              heuristic assumption. QUARANTINED — never permitted to trigger Lean
              obstruction synthesis.
    """

    A = "A"
    B = "B"
    C = "C"
    D = "D"


def _sanitize_float(value: float, fallback: float = 0.0) -> float:
    """Guarantee RFC-8259 JSON-safe finite floats without silent NaN/Inf leaks."""
    v = float(value)
    return v if math.isfinite(v) else fallback


def _sanitize_mapping(data: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in data.items():
        if isinstance(v, float):
            out[k] = _sanitize_float(v)
        elif isinstance(v, dict):
            out[k] = _sanitize_mapping(v)
        elif isinstance(v, (list, tuple)):
            out[k] = [
                _sanitize_float(x) if isinstance(x, float) else x for x in v
            ]
        else:
            out[k] = v
    return out


@dataclass(frozen=True)
class PhysicalSpec:
    """Frozen physical design specification and target contract.

    Attributes:
        spec_id: Stable unique identifier (e.g. ``"formalgen_smp_orig"``).
        domain: Suite identifier (``"solid_mechanics"``, ``"cantilever_beam"``,
            ``"nonlinear_photonics"``, or ``"thermo_fluids"``).
        params: Physical parameters in documented SI or engineering units.
        targets: Frozen physical pass/fail thresholds (never mutated by repair).
        split: Dataset split (``"train"``, ``"ood"``, ``"prospective"``,
            ``"redesign"``, or ``"control"``).
        description: Human-readable physical description.
        metadata: Optional auxiliary provenance (material family, fluid name, etc.).
    """

    spec_id: str
    domain: str
    params: dict[str, Any]
    targets: dict[str, float]
    split: str = "ood"
    description: str = ""
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "domain": self.domain,
            "split": self.split,
            "params": _sanitize_mapping(dict(self.params)),
            "targets": _sanitize_mapping(dict(self.targets)),
            "description": self.description,
            "metadata": _sanitize_mapping(dict(self.metadata)),
        }

    def canonical_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))

    def content_hash(self) -> str:
        return hashlib.sha256(self.canonical_json().encode("utf-8")).hexdigest()

    def with_params(
        self,
        *,
        spec_id: str | None = None,
        split: str | None = None,
        targets: dict[str, float] | None = None,
        **param_overrides: Any,
    ) -> PhysicalSpec:
        """Return a new PhysicalSpec copy with updated parameter/target entries."""
        new_params = copy.deepcopy(self.params)
        new_params.update(param_overrides)
        new_targets = copy.deepcopy(self.targets)
        if targets is not None:
            new_targets.update(targets)
        return PhysicalSpec(
            spec_id=spec_id or self.spec_id,
            domain=self.domain,
            params=new_params,
            targets=new_targets,
            split=split or self.split,
            description=self.description,
            metadata=copy.deepcopy(self.metadata),
        )

    @classmethod
    def from_dict(cls, payload: dict[str, Any]) -> PhysicalSpec:
        return cls(
            spec_id=str(payload["spec_id"]),
            domain=str(payload["domain"]),
            params=dict(payload["params"]),
            targets={k: float(v) for k, v in payload["targets"].items()},
            split=str(payload.get("split", "ood")),
            description=str(payload.get("description", "")),
            metadata=dict(payload.get("metadata", {})),
        )


@dataclass
class LinearScreenResult:
    """Classical analytical / Lean-layer admissibility screen outcome."""

    passed: bool
    predictions: dict[str, float]
    margins: dict[str, float]
    buckingham_pi: dict[str, float]
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "passed": bool(self.passed),
            "predictions": _sanitize_mapping(self.predictions),
            "margins": _sanitize_mapping(self.margins),
            "buckingham_pi": _sanitize_mapping(self.buckingham_pi),
            "reason": self.reason,
        }


@dataclass
class RawContinuumRun:
    """Single-resolution nonlinear continuum PDE/FEM evaluation record."""

    spec_id: str
    domain: str
    passed: bool
    primary_metric: float
    margin: float
    observables: dict[str, float]
    witness: dict[str, float]
    residual: float
    conservation_error: float
    converged: bool
    resolution_tag: str
    mesh_size: float
    dof_count: int
    wall_ms: float
    solver_name: str
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "domain": self.domain,
            "passed": bool(self.passed),
            "primary_metric": _sanitize_float(self.primary_metric),
            "margin": _sanitize_float(self.margin),
            "observables": _sanitize_mapping(self.observables),
            "witness": _sanitize_mapping(self.witness),
            "residual": _sanitize_float(self.residual),
            "conservation_error": _sanitize_float(self.conservation_error),
            "converged": bool(self.converged),
            "resolution_tag": self.resolution_tag,
            "mesh_size": _sanitize_float(self.mesh_size),
            "dof_count": int(self.dof_count),
            "wall_ms": _sanitize_float(self.wall_ms),
            "solver_name": self.solver_name,
            "details": _sanitize_mapping(self.details),
        }


@dataclass
class ContinuumResult:
    """Unified output of an instrument-qualified ContinuumOracle evaluation.

    Core contract fields:
        passed: True iff the physical spec satisfies all continuum safety/performance targets.
        primary_metric: Principal continuum physical observable (e.g. peak Cauchy stress MPa,
            cantilever stiffness ratio, nonlinear transmission T_nl, peak wall temp K).
        margin: Signed normalized physical safety margin (>0 safe, <0 violated).
        witness: Dict of dimensionless Buckingham-Pi observables & failure witnesses.
        residual: Worst nonlinear Newton/PDE equilibrium residual across qualification passes.
        mesh_convergence_error: Relative discretization change between h and h/2 grids.
        evidence_tier: "A", "B", "C" (qualified continuum), or "D" (quarantined artifact).
        qualified: True ONLY when all Instrument Qualification Gate checks pass (Tier C).
        wall_ms: Total measured wall-clock time in milliseconds.
        solver_calls: Number of continuum PDE/FEM solves executed for this result.
    """

    passed: bool
    primary_metric: float
    margin: float
    witness: dict[str, float]
    residual: float
    mesh_convergence_error: float
    evidence_tier: str
    qualified: bool
    wall_ms: float
    solver_calls: int
    spec_id: str = ""
    domain: str = ""
    linear_passed: bool | None = None
    conservation_error: float = 0.0
    quarantine_reasons: list[str] = field(default_factory=list)
    observables: dict[str, float] = field(default_factory=dict)
    richardson_interval: tuple[float, float] | None = None
    solver_name: str = ""
    details: dict[str, Any] = field(default_factory=dict)

    def is_qualified_counterexample(self) -> bool:
        """Return True iff this result is an authorized Lean-PASS / Physics-FAIL witness."""
        return bool(
            self.qualified
            and self.evidence_tier == EvidenceTier.C.value
            and len(self.quarantine_reasons) == 0
            and (self.linear_passed is not False)
            and (not self.passed)
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "domain": self.domain,
            "passed": bool(self.passed),
            "primary_metric": _sanitize_float(self.primary_metric),
            "margin": _sanitize_float(self.margin),
            "witness": _sanitize_mapping(self.witness),
            "residual": _sanitize_float(self.residual),
            "mesh_convergence_error": _sanitize_float(self.mesh_convergence_error),
            "evidence_tier": str(self.evidence_tier),
            "qualified": bool(self.qualified),
            "wall_ms": _sanitize_float(self.wall_ms),
            "solver_calls": int(self.solver_calls),
            "linear_passed": self.linear_passed,
            "conservation_error": _sanitize_float(self.conservation_error),
            "quarantine_reasons": list(self.quarantine_reasons),
            "observables": _sanitize_mapping(self.observables),
            "richardson_interval": (
                [_sanitize_float(self.richardson_interval[0]), _sanitize_float(self.richardson_interval[1])]
                if self.richardson_interval is not None
                else None
            ),
            "solver_name": self.solver_name,
            "details": _sanitize_mapping(self.details),
        }


class ContinuumOracle(ABC):
    """Abstract base class for all SeamForge nonlinear continuum physics oracles."""

    domain: str = "generic"
    solver_name: str = "generic_continuum_solver"

    def __init__(self) -> None:
        self.total_solver_calls: int = 0

    def reset_call_counter(self) -> None:
        self.total_solver_calls = 0

    def get_qualification_policy(self) -> QualificationPolicy:
        from seamforge.physics.qualification import QualificationPolicy

        return QualificationPolicy()

    @abstractmethod
    def linear_screen(self, spec: PhysicalSpec) -> LinearScreenResult:
        """Evaluate the classical linearized / Lean-layer analytical law."""

    @abstractmethod
    def evaluate_raw(
        self,
        spec: PhysicalSpec,
        resolution: str = "standard",
        **kwargs: Any,
    ) -> RawContinuumRun:
        """Run a single-resolution nonlinear continuum PDE/FEM evaluation."""

    @abstractmethod
    def buckingham_pi(
        self,
        spec: PhysicalSpec,
        raw: RawContinuumRun | None = None,
    ) -> dict[str, float]:
        """Project spec parameters and continuum observables into dimensionless Pi groups."""

    @abstractmethod
    def train_catalog(self) -> list[PhysicalSpec]:
        """Return the strictly isolated training specs (1 material/fluid/geometry family)."""

    @abstractmethod
    def ood_catalog(self) -> list[PhysicalSpec]:
        """Return strictly held-out OOD unseen specs for zero-shot transfer evaluation."""

    def evaluate(
        self,
        spec: PhysicalSpec,
        *,
        qualify: bool = True,
        policy: QualificationPolicy | None = None,
        **kwargs: Any,
    ) -> ContinuumResult:
        """Evaluate a PhysicalSpec with mandatory Instrument Qualification by default.

        Set ``qualify=False`` ONLY for explicit ``no_qualification_gate`` ablation studies;
        unqualified evaluations are always stamped ``evidence_tier="D"`` and ``qualified=False``.
        """
        from seamforge.physics.qualification import InstrumentQualificationGate

        lin = self.linear_screen(spec)
        if qualify:
            gate = InstrumentQualificationGate(policy or self.get_qualification_policy())
            return gate.qualify(self, spec, linear_result=lin, **kwargs)

        raw = self.evaluate_raw(spec, resolution="standard", **kwargs)
        return ContinuumResult(
            spec_id=spec.spec_id,
            domain=self.domain,
            passed=raw.passed,
            primary_metric=_sanitize_float(raw.primary_metric),
            margin=_sanitize_float(raw.margin),
            witness=_sanitize_mapping(raw.witness),
            residual=_sanitize_float(raw.residual),
            mesh_convergence_error=1.0,
            evidence_tier=EvidenceTier.D.value,
            qualified=False,
            wall_ms=_sanitize_float(raw.wall_ms),
            solver_calls=1,
            linear_passed=lin.passed,
            conservation_error=_sanitize_float(raw.conservation_error),
            quarantine_reasons=["qualification_gate_bypassed"],
            observables=_sanitize_mapping(raw.observables),
            richardson_interval=None,
            solver_name=raw.solver_name,
            details={"standard_run": raw.to_dict()},
        )
