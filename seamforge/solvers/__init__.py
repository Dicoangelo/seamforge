"""Native and built-in multi-grid PDE solvers integrated with SeamForge qualification."""

from seamforge.solvers.openfoam_native import (
    BACKEND_BUILTIN_FVM,
    BACKEND_NATIVE_OPENFOAM,
    SUPPORTED_CASES,
    detect_openfoam_binaries,
    format_run_cfd_report,
    resolve_solver_backend,
    run_multigrid_cfd,
)

__all__ = [
    "BACKEND_BUILTIN_FVM",
    "BACKEND_NATIVE_OPENFOAM",
    "SUPPORTED_CASES",
    "detect_openfoam_binaries",
    "format_run_cfd_report",
    "resolve_solver_backend",
    "run_multigrid_cfd",
]
