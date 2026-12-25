"""SeamForge Instrument-Qualified Continuum Physics Oracles.

Exports the unified ``ContinuumOracle`` interface, mandatory
``InstrumentQualificationGate``, ``CoarseMeshFaultInjector`` negative control,
and all 3 cross-domain continuum physics suites (plus 3D CalculiX C3D20R).
"""

from seamforge.physics.base import (
    ContinuumOracle,
    ContinuumResult,
    EvidenceTier,
    LinearScreenResult,
    PhysicalSpec,
    RawContinuumRun,
)
from seamforge.physics.nonlinear_photonics import (
    PHOTONIC_MATERIALS,
    NonlinearPhotonicsOracle,
    compute_photonic_buckingham_pi,
    linear_dbr_cavity_analytics,
    solve_nonlinear_cavity,
)
from seamforge.physics.qldpc_hooks import (
    ALT_CERTIFIED_SCHEDULE,
    BB108_ESCAPE_SCHEDULE,
    BB72_KILLER_PAIRS,
    BB_CODE_SPECS,
    BLOCK_DEPTH7_SCHEDULE,
    CANONICAL_BB_SCHEDULES,
    CANONICAL_SURFACE_SCHEDULES,
    DEFAULT_DEPTH7_SCHEDULE,
    DOUBLE_KILLER_SCHEDULE,
    TWO_GROSS_KILLER_SCHEDULE,
    BivariateBicycleCode,
    QLDPCHookOracle,
    analyze_bb_pair_kernel,
    build_bb_code,
    build_bb_memory_circuit,
    build_rotated_surface_circuit,
    compute_qldpc_buckingham_pi,
    enumerate_bb_depth7_x_orders,
    pinforge_showdown_summary,
    surface_hook_k,
    verify_depth7_schedule,
    verify_stim_bb_hook_witness,
)
from seamforge.physics.qualification import (
    VALID_FAULT_MODES,
    CoarseMeshFaultInjector,
    InstrumentQualificationGate,
    QualificationPolicy,
    QualificationQuarantineError,
    can_synthesize_obstruction,
    require_qualified_for_synthesis,
    run_negative_control_suite,
)
from seamforge.physics.solid_mechanics import (
    FORMALGEN_BEAM_REFERENCE,
    FORMALGEN_STRIP_REFERENCE,
    CalculixCantileverOracle,
    NeoHookeanStripOracle,
    compute_cantilever_analytics,
    compute_strip_buckingham_pi,
    discover_ccx_binary,
    run_calculix_cantilever_pair,
    solve_neohookean_strip,
)
from seamforge.physics.thermo_fluids import (
    THERMO_FLUIDS,
    ThermoFluidsOracle,
    compute_thermofluid_buckingham_pi,
    linear_poiseuille_analytics,
    solve_developing_ns_energy,
)

ORACLE_REGISTRY: dict[str, type[ContinuumOracle]] = {
    "solid_mechanics": NeoHookeanStripOracle,
    "cantilever_beam": CalculixCantileverOracle,
    "nonlinear_photonics": NonlinearPhotonicsOracle,
    "thermo_fluids": ThermoFluidsOracle,
    "qldpc_hooks": QLDPCHookOracle,
}


def get_oracle(domain: str, **kwargs) -> ContinuumOracle:
    """Instantiate a ContinuumOracle by domain name."""
    if domain not in ORACLE_REGISTRY:
        raise KeyError(
            f"Unknown physics domain {domain!r}; available: {sorted(ORACLE_REGISTRY)}"
        )
    return ORACLE_REGISTRY[domain](**kwargs)


def get_all_oracles() -> dict[str, ContinuumOracle]:
    """Instantiate all 4 SeamForge continuum physics oracles (3 suites + 3D CalculiX)."""
    return {name: cls() for name, cls in ORACLE_REGISTRY.items()}


__all__ = [
    "ContinuumOracle",
    "ContinuumResult",
    "EvidenceTier",
    "LinearScreenResult",
    "PhysicalSpec",
    "RawContinuumRun",
    "QualificationPolicy",
    "QualificationQuarantineError",
    "InstrumentQualificationGate",
    "CoarseMeshFaultInjector",
    "VALID_FAULT_MODES",
    "can_synthesize_obstruction",
    "require_qualified_for_synthesis",
    "run_negative_control_suite",
    "NeoHookeanStripOracle",
    "CalculixCantileverOracle",
    "FORMALGEN_STRIP_REFERENCE",
    "FORMALGEN_BEAM_REFERENCE",
    "compute_strip_buckingham_pi",
    "compute_cantilever_analytics",
    "discover_ccx_binary",
    "solve_neohookean_strip",
    "run_calculix_cantilever_pair",
    "NonlinearPhotonicsOracle",
    "PHOTONIC_MATERIALS",
    "linear_dbr_cavity_analytics",
    "compute_photonic_buckingham_pi",
    "solve_nonlinear_cavity",
    "ThermoFluidsOracle",
    "THERMO_FLUIDS",
    "linear_poiseuille_analytics",
    "compute_thermofluid_buckingham_pi",
    "solve_developing_ns_energy",
    "QLDPCHookOracle",
    "BivariateBicycleCode",
    "BB_CODE_SPECS",
    "BB72_KILLER_PAIRS",
    "DEFAULT_DEPTH7_SCHEDULE",
    "DOUBLE_KILLER_SCHEDULE",
    "TWO_GROSS_KILLER_SCHEDULE",
    "BB108_ESCAPE_SCHEDULE",
    "BLOCK_DEPTH7_SCHEDULE",
    "ALT_CERTIFIED_SCHEDULE",
    "CANONICAL_BB_SCHEDULES",
    "CANONICAL_SURFACE_SCHEDULES",
    "build_bb_code",
    "build_bb_memory_circuit",
    "build_rotated_surface_circuit",
    "verify_depth7_schedule",
    "analyze_bb_pair_kernel",
    "enumerate_bb_depth7_x_orders",
    "surface_hook_k",
    "verify_stim_bb_hook_witness",
    "compute_qldpc_buckingham_pi",
    "pinforge_showdown_summary",
    "ORACLE_REGISTRY",
    "get_oracle",
    "get_all_oracles",
]
