"""Shared pytest fixtures for SeamForge v0.2 independent verification suite."""

from __future__ import annotations

from pathlib import Path
import pytest

from seamforge.physics import (
    CalculixCantileverOracle,
    NeoHookeanStripOracle,
    NonlinearPhotonicsOracle,
    QLDPCHookOracle,
    ThermoFluidsOracle,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def lean_dir() -> Path:
    return LEAN_DIR


@pytest.fixture(scope="session")
def strip_oracle() -> NeoHookeanStripOracle:
    return NeoHookeanStripOracle()


@pytest.fixture(scope="session")
def cantilever_oracle() -> CalculixCantileverOracle:
    return CalculixCantileverOracle()


@pytest.fixture(scope="session")
def photonics_oracle() -> NonlinearPhotonicsOracle:
    return NonlinearPhotonicsOracle()


@pytest.fixture(scope="session")
def thermo_oracle() -> ThermoFluidsOracle:
    return ThermoFluidsOracle()


@pytest.fixture(scope="session")
def qldpc_oracle() -> QLDPCHookOracle:
    return QLDPCHookOracle()
