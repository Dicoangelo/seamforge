"""SeamForge Closed-Loop Counterexample Synthesis, Prospective Validation & Compiler Engine."""

from .buckingham import (
    CERTIFIED_PI_GROUPS,
    DIMENSIONAL_VARIABLES,
    BuckinghamProjection,
    check_dimensional_homogeneity,
    project_nonlinear_photonics,
    project_qldpc_hooks,
    project_solid_mechanics,
    project_thermo_fluids,
    project_witness,
)
from .compiler import (
    ArmRunResult,
    CompilerArm,
    CompilerConfig,
    SeamForgeCompiler,
    SequentialTargetTrace,
    run_benchmark_matrix,
)
from .obstruction_synth import (
    DEFAULT_LEAN_DIR,
    FirewallVerificationResult,
    ObstructionSynthesizer,
    QualifiedSample,
    RationalBound,
    SynthesizedObstruction,
)
from .prospective import (
    ProspectiveBoundaryValidator,
    ProspectivePointOutcome,
    ProspectiveValidationResult,
    StraddlingPoint,
    generate_boundary_straddling_points,
)

__all__ = [
    "ArmRunResult",
    "BuckinghamProjection",
    "CERTIFIED_PI_GROUPS",
    "CompilerArm",
    "CompilerConfig",
    "DEFAULT_LEAN_DIR",
    "DIMENSIONAL_VARIABLES",
    "FirewallVerificationResult",
    "ObstructionSynthesizer",
    "ProspectiveBoundaryValidator",
    "ProspectivePointOutcome",
    "ProspectiveValidationResult",
    "QualifiedSample",
    "RationalBound",
    "SeamForgeCompiler",
    "SequentialTargetTrace",
    "StraddlingPoint",
    "SynthesizedObstruction",
    "check_dimensional_homogeneity",
    "generate_boundary_straddling_points",
    "project_nonlinear_photonics",
    "project_qldpc_hooks",
    "project_solid_mechanics",
    "project_thermo_fluids",
    "project_witness",
    "run_benchmark_matrix",
]
