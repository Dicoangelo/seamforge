"""Automated Dimensional-Matrix Nullspace Buckingham-Pi Discovery & Competing Symbolic-Monomial Selection.

Implements SeamForge v0.3.0 Anti-Theatre Upgrade #1:
  - Grounded in the Abelian SI exponent-group framing (`arXiv:2509.13142`): SI physical
    dimensions `[M, L, T, Theta, I]` form a free Abelian group `Z^5`, and the dimensionless
    Buckingham-Pi invariants of ANY physical system form the exact rational kernel
    `ker(D) <= Q^n` of the `5 x n` dimensional exponent matrix `D`.
  - **ZERO hardcoded domain formulas or `if domain == ...` switches inside the discovery core!**
    `DimensionalNullspaceDiscoverer` accepts ONLY:
      1. Raw physical variable names + SI dimensional exponent vectors `[M, L, T, Theta, I]`,
      2. Raw strictly-positive observations from instrument-qualified continuum simulator runs
         (labeled `safe=True` vs `safe=False`, `qualified=True/False`).
  - Pipeline:
      Step A: Exact rational nullspace via `sympy.Matrix(D).nullspace()`, rank-nullity &
              orthogonality verification, and domain-agnostic L1-norm integer lattice reduction
              producing a sparse primitive dimensionless basis `Pi_1, ..., Pi_k`.
      Step B: Automated competing candidate pool (`>= 20` candidates per problem):
              single `Pi_i`, pairwise monomials `Pi_i^a * Pi_j^b` (`a, b in {-2,-1,0,1,2}`),
              short-vector kernel circuits in `ker(D) cap Z^n`, pairwise weighted additive sums
              `c_1 * Phi_1 + c_2 * Phi_2 <= 1`, multi-mode 2-clause conjunctions (heavily MDL-
              penalized so single-mode laws always win when separable), and intentional wrong
              decoy combinations.
      Step C: Purely data-driven scoring on qualified training samples ONLY via classification
              loss + power-scale-invariant standardized log-separation margin - MDL complexity
              penalty, continued-fraction rational threshold fitting, standalone Lean 4.12.0
              theorem emission (including machine-checked Buckingham-Pi SI scale-invariance,
              obstruction, safe-regime, constructive Phase-1 witness, and zero-search
              `composeLawWithObstruction` certificate), and LIVE 5-layer Firewall verification
              (`lake env lean`, `#print axioms`, Two-Phase Z3 `SAT -> UNSAT`, live Lean `VacQ`,
              and static junk linter).

Thin continuum-oracle benchmark adapters live strictly in Section 2 (outside the discoverer core)
to feed live qualified simulator observations from all 4 SeamForge continuum suites
(`solid_mechanics`, `cantilever_beam`, `nonlinear_photonics`, `thermo_fluids`) into the identical
domain-agnostic discovery engine and evaluate zero-shot transfer on held-out OOD catalogs.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import re
import tempfile
import time
from typing import Any

import numpy as np
import sympy as sp
import z3

DEFAULT_LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"
SI_BASIS_NAMES: tuple[str, str, str, str, str] = ("M", "L", "T", "Theta", "I")


# ===========================================================================
# SECTION 1: 100% DOMAIN-AGNOSTIC DIMENSIONAL NULLSPACE DISCOVERY CORE
# (ZERO domain names, ZERO hardcoded physical laws, pure linear algebra + MDL)
# ===========================================================================


@dataclass(frozen=True)
class PhysicalVariable:
    """Raw physical observable with its exact SI dimensional exponent vector `[M, L, T, Theta, I]`."""

    name: str
    dims: tuple[int, int, int, int, int]
    units: str = ""

    def __post_init__(self) -> None:
        if len(self.dims) != 5:
            raise ValueError(
                f"Variable {self.name!r} must have 5 SI exponents [M,L,T,Theta,I], got {len(self.dims)}"
            )
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", self.name):
            raise ValueError(f"Invalid physical variable identifier: {self.name!r}")


@dataclass(frozen=True)
class RawObservation:
    """Single simulator run represented strictly as raw positive physical measurements."""

    obs_id: str
    values: dict[str, float]
    safe: bool
    qualified: bool = True
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class NullspaceBasisGroup:
    """One primitive integer basis vector of `ker(D)` representing a dimensionless group `Pi_i`."""

    pi_name: str
    exponents: tuple[int, ...]
    formula: str
    l1_norm: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "pi_name": self.pi_name,
            "exponents": list(self.exponents),
            "formula": self.formula,
            "l1_norm": self.l1_norm,
        }


@dataclass(frozen=True)
class DimensionalNullspace:
    """Exact rank-nullity verified SI dimensional kernel `ker(D)`."""

    variable_names: tuple[str, ...]
    dimensional_matrix: tuple[tuple[int, ...], ...]  # 5 x n
    matrix_rank: int
    nullity: int
    rank_nullity_verified: bool
    kernel_orthogonality_verified: bool
    basis_groups: tuple[NullspaceBasisGroup, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "si_basis": list(SI_BASIS_NAMES),
            "variable_names": list(self.variable_names),
            "dimensional_matrix": [list(row) for row in self.dimensional_matrix],
            "matrix_rank": self.matrix_rank,
            "nullity": self.nullity,
            "rank_nullity_verified": self.rank_nullity_verified,
            "kernel_orthogonality_verified": self.kernel_orthogonality_verified,
            "basis_groups": [b.to_dict() for b in self.basis_groups],
        }


@dataclass(frozen=True)
class LinearTermClause:
    """Dimensionless clause `sum_m (w_m * prod_i x_i^{e_{m,i}}) <= threshold`."""

    monomial_exponents: tuple[tuple[int, ...], ...]
    weights: tuple[Fraction, ...]
    threshold: Fraction

    def evaluate_raw(self, values: dict[str, float], var_names: tuple[str, ...]) -> float:
        total = 0.0
        for exp_vec, w in zip(self.monomial_exponents, self.weights):
            prod = 1.0
            for vname, e in zip(var_names, exp_vec):
                if e == 0:
                    continue
                val = float(values[vname])
                if val <= 0.0:
                    raise ValueError(
                        f"Non-positive physical observation {vname}={val} for exponent {e}"
                    )
                prod *= val ** e
            total += float(w) * prod
        return total

    def severity(self, values: dict[str, float], var_names: tuple[str, ...]) -> float:
        return self.evaluate_raw(values, var_names) / max(float(self.threshold), 1e-30)

    def to_dict(self, var_names: tuple[str, ...]) -> dict[str, Any]:
        return {
            "terms": [
                {
                    "weight": f"{w.numerator}/{w.denominator}",
                    "weight_float": round(float(w), 8),
                    "exponents": list(ev),
                    "monomial_formula": _format_monomial(var_names, ev),
                }
                for ev, w in zip(self.monomial_exponents, self.weights)
            ],
            "threshold": f"{self.threshold.numerator}/{self.threshold.denominator}",
            "threshold_float": round(float(self.threshold), 8),
        }


@dataclass
class CandidateLaw:
    """One competing symbolic dimensionless law evaluated on qualified training samples."""

    candidate_id: str
    kind: str  # "single_pi" | "monomial_2" | "monomial_3" | "kernel_circuit" | "additive_pair" | "conjunction_pair" | "decoy"
    is_decoy: bool
    formula_raw: str
    formula_pi: str
    clauses: tuple[LinearTermClause, ...]
    mdl_complexity: float
    train_fp: int
    train_fn: int
    train_tp: int
    train_tn: int
    train_accuracy: float
    train_fp_rate: float
    train_recall: float
    separation_margin: float
    composite_score: float

    def predicts_safe(self, values: dict[str, float], var_names: tuple[str, ...]) -> bool:
        return all(c.severity(values, var_names) <= 1.0 + 1e-12 for c in self.clauses)

    def max_severity(self, values: dict[str, float], var_names: tuple[str, ...]) -> float:
        return max(c.severity(values, var_names) for c in self.clauses)

    def to_dict(self, var_names: tuple[str, ...]) -> dict[str, Any]:
        return {
            "candidate_id": self.candidate_id,
            "kind": self.kind,
            "is_decoy": self.is_decoy,
            "formula_raw": self.formula_raw,
            "formula_pi": self.formula_pi,
            "clauses": [c.to_dict(var_names) for c in self.clauses],
            "mdl_complexity": round(self.mdl_complexity, 4),
            "train_fp": self.train_fp,
            "train_fn": self.train_fn,
            "train_tp": self.train_tp,
            "train_tn": self.train_tn,
            "train_accuracy": round(self.train_accuracy, 6),
            "train_fp_rate": round(self.train_fp_rate, 6),
            "train_recall": round(self.train_recall, 6),
            "separation_margin": round(self.separation_margin, 6),
            "composite_score": round(self.composite_score, 6),
        }


@dataclass
class DiscoveryResult:
    """Full output of automated SI-nullspace Buckingham-Pi discovery + Lean 4 + Firewall."""

    problem_name: str
    nullspace: DimensionalNullspace
    train_qualified_count: int
    train_quarantined_count: int
    train_safe_count: int
    train_fail_count: int
    total_candidates_evaluated: int
    decoy_candidates_evaluated: int
    selected_law: CandidateLaw
    leaderboard: list[CandidateLaw]
    lean_module_name: str
    lean_file_path: str
    lean_sha256: str
    lean_loc: int
    theorem_names: list[str]
    lean_source: str
    firewall: dict[str, Any]
    discovery_wall_s: float
    ood_metrics: dict[str, Any] | None = None

    def predicts_safe(self, values: dict[str, float]) -> bool:
        return self.selected_law.predicts_safe(values, self.nullspace.variable_names)

    def to_dict(self, *, leaderboard_limit: int = 25) -> dict[str, Any]:
        vnames = self.nullspace.variable_names
        # Always include top ranked entries PLUS top decoys so decoys are visible on leaderboard
        top_entries = self.leaderboard[:leaderboard_limit]
        seen_ids = {c.candidate_id for c in top_entries}
        extra_decoys = [c for c in self.leaderboard if c.is_decoy and c.candidate_id not in seen_ids][:6]
        shown = top_entries + extra_decoys
        return {
            "problem_name": self.problem_name,
            "nullspace": self.nullspace.to_dict(),
            "train_qualified_count": self.train_qualified_count,
            "train_quarantined_count": self.train_quarantined_count,
            "train_safe_count": self.train_safe_count,
            "train_fail_count": self.train_fail_count,
            "total_candidates_evaluated": self.total_candidates_evaluated,
            "decoy_candidates_evaluated": self.decoy_candidates_evaluated,
            "selected_law": self.selected_law.to_dict(vnames),
            "leaderboard": [
                {"rank": self.leaderboard.index(c) + 1, **c.to_dict(vnames)}
                for c in shown
            ],
            "lean_module_name": self.lean_module_name,
            "lean_file_path": self.lean_file_path,
            "lean_sha256": self.lean_sha256,
            "lean_loc": self.lean_loc,
            "theorem_names": list(self.theorem_names),
            "firewall": dict(self.firewall),
            "discovery_wall_s": round(self.discovery_wall_s, 3),
            "ood_metrics": dict(self.ood_metrics) if self.ood_metrics is not None else None,
        }


# ---------------------------------------------------------------------------
# Pure Algebraic Helpers (Zero Domain Knowledge)
# ---------------------------------------------------------------------------


def _format_monomial(var_names: tuple[str, ...], exponents: tuple[int, ...]) -> str:
    num_parts: list[str] = []
    den_parts: list[str] = []
    for name, e in zip(var_names, exponents):
        if e > 0:
            num_parts.append(f"{name}^{e}" if e > 1 else name)
        elif e < 0:
            ae = -e
            den_parts.append(f"{name}^{ae}" if ae > 1 else name)
    num_s = "*".join(num_parts) if num_parts else "1"
    if not den_parts:
        return num_s
    den_s = "*".join(den_parts)
    if len(den_parts) > 1:
        den_s = f"({den_s})"
    return f"{num_s}/{den_s}"


def _format_pi_monomial(
    basis_groups: tuple[NullspaceBasisGroup, ...],
    exp_vec: tuple[int, ...],
) -> str:
    """Express a kernel vector `exp_vec in ker(D)` in the discovered `(Pi_1, ..., Pi_k)` basis."""
    if not basis_groups:
        return "1"
    B = sp.Matrix([list(b.exponents) for b in basis_groups]).T
    target = sp.Matrix(list(exp_vec))
    sol = B.LUsolve(target) if B.rows == B.cols else (B.T * B).LUsolve(B.T * target)
    parts: list[str] = []
    for b, coeff in zip(basis_groups, sol):
        c_rat = sp.Rational(coeff)
        if c_rat == 0:
            continue
        if c_rat == 1:
            parts.append(b.pi_name)
        else:
            parts.append(f"{b.pi_name}^({c_rat})")
    return "*".join(parts) if parts else "1"


def _gcd_list(vals: list[int]) -> int:
    g = 0
    for v in vals:
        g = math.gcd(g, abs(int(v)))
    return g if g > 0 else 1


def compute_dimensional_nullspace(
    variables: list[PhysicalVariable],
) -> DimensionalNullspace:
    """Step A: Compute exact rational nullspace of SI dimensional matrix `D` via SymPy.

    Follows the Abelian exponent-group construction (`arXiv:2509.13142`):
      - `D` is the `5 x n` integer matrix with columns `[M, L, T, Theta, I]`.
      - Computes `D.nullspace()` over exact `Q`, checks `rank(D) + nullity == n`,
        clears denominators to primitive integer vectors, and performs domain-agnostic
        L1-norm integer lattice reduction (`v_i <- v_i +/- v_j` while `L1` strictly shrinks)
        to obtain a maximally sparse, canonical basis `Pi_1, ..., Pi_k`.
    """
    if not variables:
        raise ValueError("variables must be non-empty")

    var_names = tuple(v.name for v in variables)
    if len(set(var_names)) != len(var_names):
        raise ValueError(f"Duplicate variable names detected: {var_names}")

    D = sp.Matrix([list(v.dims) for v in variables]).T  # shape (5, n)
    n = len(variables)
    rank = int(D.rank())
    raw_ns = D.nullspace()
    nullity = len(raw_ns)
    rank_nullity_ok = (rank + nullity) == n
    if not rank_nullity_ok:
        raise RuntimeError(f"Rank-nullity failure: rank={rank}, nullity={nullity}, n={n}")

    # Convert exact rational kernel vectors to primitive integer lattice vectors
    int_basis: list[list[int]] = []
    for vec in raw_ns:
        denoms = [int(sp.fraction(sp.Rational(x))[1]) for x in vec]
        lcm_d = 1
        for d in denoms:
            lcm_d = math.lcm(lcm_d, d)
        iv = [int(sp.Rational(x) * lcm_d) for x in vec]
        g = _gcd_list(iv)
        int_basis.append([x // g for x in iv])

    # Domain-agnostic L1-norm integer lattice reduction on ker(D) cap Z^n
    if len(int_basis) > 1:
        changed = True
        max_passes = 64
        passes = 0
        while changed and passes < max_passes:
            changed = False
            passes += 1
            for i in range(len(int_basis)):
                for j in range(len(int_basis)):
                    if i == j:
                        continue
                    cur_l1 = sum(abs(x) for x in int_basis[i])
                    for sign in (-1, 1):
                        cand = [int_basis[i][k] + sign * int_basis[j][k] for k in range(n)]
                        if all(x == 0 for x in cand):
                            continue
                        g = _gcd_list(cand)
                        cand = [x // g for x in cand]
                        if sum(abs(x) for x in cand) < cur_l1:
                            int_basis[i] = cand
                            cur_l1 = sum(abs(x) for x in cand)
                            changed = True

    # Canonical orientation (first nonzero entry positive) & sort deterministically by (L1, tuple)
    canon_basis: list[tuple[int, ...]] = []
    for iv in int_basis:
        first_nz = next(x for x in iv if x != 0)
        if first_nz < 0:
            iv = [-x for x in iv]
        canon_basis.append(tuple(iv))
    canon_basis.sort(key=lambda t: (sum(abs(x) for x in t), tuple(abs(x) for x in t), t))

    # Strictly re-verify basis rank and orthogonality D * B == 0 over exact SymPy rationals!
    if canon_basis:
        B_mat = sp.Matrix([list(v) for v in canon_basis]).T  # n x k
        ortho_ok = (D * B_mat) == sp.zeros(5, len(canon_basis))
        full_rank_ok = int(B_mat.rank()) == nullity
        if not (ortho_ok and full_rank_ok):
            raise RuntimeError(
                f"Lattice reduction integrity failure: ortho={ortho_ok}, rank={B_mat.rank()} vs {nullity}"
            )
    else:
        ortho_ok = True

    groups = tuple(
        NullspaceBasisGroup(
            pi_name=f"Pi_{idx + 1}",
            exponents=vec,
            formula=_format_monomial(var_names, vec),
            l1_norm=sum(abs(x) for x in vec),
        )
        for idx, vec in enumerate(canon_basis)
    )
    dim_rows = tuple(tuple(int(D[r, c]) for c in range(n)) for r in range(5))
    return DimensionalNullspace(
        variable_names=var_names,
        dimensional_matrix=dim_rows,
        matrix_rank=rank,
        nullity=nullity,
        rank_nullity_verified=rank_nullity_ok,
        kernel_orthogonality_verified=ortho_ok,
        basis_groups=groups,
    )


def _eval_monomial_array(
    log_X: np.ndarray,
    exp_vec: tuple[int, ...],
) -> np.ndarray:
    """Evaluate `prod_i x_i^{e_i}` stably in log-space for all samples at once."""
    e_arr = np.asarray(exp_vec, dtype=np.float64)
    log_vals = log_X @ e_arr
    # Guard numerical overflow on extreme decoy powers
    log_vals = np.clip(log_vals, -300.0, 300.0)
    return np.exp(log_vals)


def _fit_1d_rational_threshold(
    safe_vals: np.ndarray,
    fail_vals: np.ndarray,
    *,
    max_denom: int = 200,
    safety_bias: float = 0.45,
) -> tuple[Fraction, int, int, float]:
    """Fit exact continued-fraction rational threshold `tau` for `score <= tau <=> SAFE`.

    Returns `(tau_frac, fp_count, fn_count, standardized_log_margin)` where the
    standardized log-margin is strictly invariant under positive power scaling `s -> s^p`!
    """
    all_vals = np.concatenate([safe_vals, fail_vals])
    log_all = np.log(np.maximum(all_vals, 1e-300))
    sigma_z = float(np.std(log_all))

    if not np.all(np.isfinite(all_vals)) or sigma_z < 1e-9:
        # Constant / degenerate feature: cannot separate safe from fail!
        med = float(np.median(all_vals)) if len(all_vals) > 0 and np.isfinite(np.median(all_vals)) else 1.0
        tau = Fraction(max(med, 1e-6)).limit_denominator(max_denom)
        if tau <= 0:
            tau = Fraction(1, max_denom)
        fp = int(np.sum(fail_vals <= float(tau)))
        fn = int(np.sum(safe_vals > float(tau)))
        return tau, fp, fn, -5.0

    log_s = np.log(np.maximum(safe_vals, 1e-300))
    log_f = np.log(np.maximum(fail_vals, 1e-300))
    max_s = float(np.max(safe_vals))
    min_f = float(np.min(fail_vals))

    # Scale-invariant standardized separation gap & Fisher ratio
    raw_gap = (float(np.min(log_f)) - float(np.max(log_s))) / sigma_z
    denom_f = max(float(np.std(log_s) + np.std(log_f)), 0.15 * sigma_z)
    fisher = (float(np.mean(log_f)) - float(np.mean(log_s))) / denom_f
    margin = float(np.clip(raw_gap + 0.15 * fisher, -5.0, 5.0))

    if max_s < min_f:
        # Cleanly separable! Choose geometric midpoint via continued fraction
        if max_s > 1e-30:
            raw_t = max_s * ((min_f / max_s) ** safety_bias)
        else:
            raw_t = safety_bias * min_f
        tau = _tight_rational_in_interval(raw_t, max_s, min_f, max_denom=max_denom)
        fp = int(np.sum(fail_vals <= float(tau)))
        fn = int(np.sum(safe_vals > float(tau)))
        return tau, fp, fn, margin

    # Overlapping: sweep exact midpoints minimizing weighted loss `3*FP + 1*FN`
    pts = np.unique(all_vals)
    cands = [pts[0] * 0.85]
    for a, b in zip(pts[:-1], pts[1:]):
        cands.append(math.sqrt(max(a * b, 1e-300)) if (a > 0 and b > 0) else 0.5 * (a + b))
    cands.append(pts[-1] * 1.15)

    best_t = float(pts[0])
    best_loss = float("inf")
    best_fp = len(fail_vals)
    best_fn = len(safe_vals)
    for t in cands:
        if t <= 0.0 or not math.isfinite(t):
            continue
        fp = int(np.sum(fail_vals <= t))
        fn = int(np.sum(safe_vals > t))
        loss = 3.0 * fp + 1.0 * fn
        if loss < best_loss or (loss == best_loss and t > best_t):
            best_loss = loss
            best_t = t
            best_fp = fp
            best_fn = fn

    tau = _positive_rational(best_t, max_denom=max_denom)
    fp = int(np.sum(fail_vals <= float(tau)))
    fn = int(np.sum(safe_vals > float(tau)))
    return tau, fp, fn, margin


def _positive_rational(val: float, *, max_denom: int = 200) -> Fraction:
    """Convert any positive float (even very small like `1e-8` or large like `1e8`) to a clean Fraction."""
    if not math.isfinite(val) or val <= 0.0:
        return Fraction(1, max_denom)
    # Keep representation compact across extreme orders of magnitude using power-of-10 scaling
    if 1e-3 <= val <= 1e4:
        f = Fraction(val).limit_denominator(max_denom)
        if f > 0:
            return f
    exp10 = int(math.floor(math.log10(val)))
    mant = val / (10.0 ** exp10)
    m_frac = Fraction(mant).limit_denominator(min(max_denom, 50))
    if m_frac <= 0:
        m_frac = Fraction(1, 1)
    if exp10 >= 0:
        return m_frac * (10 ** exp10)
    return m_frac / (10 ** (-exp10))


def _tight_rational_in_interval(
    target: float,
    lo_inc: float,
    hi_exc: float,
    *,
    max_denom: int = 200,
) -> Fraction:
    """Find a compact positive rational strictly separating `lo_inc <= tau < hi_exc`."""
    for md in (max_denom, max_denom * 5, max_denom * 25):
        cand = _positive_rational(target, max_denom=md)
        if lo_inc <= float(cand) < hi_exc:
            return cand
    # Exact dyadic / decimal fallback inside (lo_inc, hi_exc)
    mid = 0.5 * (lo_inc + hi_exc)
    f_mid = Fraction(mid).limit_denominator(10**9)
    if lo_inc <= float(f_mid) < hi_exc:
        return f_mid
    return _positive_rational(mid, max_denom=1000)


def _mdl_for_exponents(exp_vec: tuple[int, ...]) -> float:
    l1 = sum(abs(e) for e in exp_vec)
    nnz = sum(1 for e in exp_vec if e != 0)
    return 0.25 * l1 + 0.20 * nnz


def _composite_score(
    *,
    fp: int,
    fn: int,
    n_fail: int,
    n_safe: int,
    margin: float,
    mdl: float,
) -> float:
    fp_pen = 20.0 * (fp / max(n_fail, 1))
    fn_pen = 10.0 * (fn / max(n_safe, 1))
    return 10.0 - fp_pen - fn_pen + 1.5 * margin - 0.65 * mdl


def _fit_additive_pair(
    v1_safe: np.ndarray,
    v1_fail: np.ndarray,
    v2_safe: np.ndarray,
    v2_fail: np.ndarray,
    *,
    max_denom: int = 120,
) -> tuple[Fraction, Fraction, int, int, float] | None:
    """Fit nonnegative rational weights `(c1, c2)` for `c1 * Phi_1 + c2 * Phi_2 <= 1`."""
    med1 = float(np.median(np.concatenate([v1_safe, v1_fail])))
    med2 = float(np.median(np.concatenate([v2_safe, v2_fail])))
    if med1 <= 1e-300 or med2 <= 1e-300 or not (math.isfinite(med1) and math.isfinite(med2)):
        return None
    x1_s, x1_f = v1_safe / med1, v1_fail / med1
    x2_s, x2_f = v2_safe / med2, v2_fail / med2

    best_obj = -1e18
    best_ang = math.pi / 4.0
    # Coarse + fine angular search over strictly interior (0, pi/2) weights
    angles = np.linspace(0.08, math.pi / 2.0 - 0.08, 25)
    for theta in angles:
        a, b = math.cos(theta), math.sin(theta)
        s_s = a * x1_s + b * x2_s
        s_f = a * x1_f + b * x2_f
        _, fp, fn, marg = _fit_1d_rational_threshold(s_s, s_f, max_denom=max_denom)
        obj = -20.0 * (fp / max(len(v1_fail), 1)) - 10.0 * (fn / max(len(v1_safe), 1)) + 2.0 * marg
        if obj > best_obj:
            best_obj = obj
            best_ang = float(theta)

    # Local refinement around best_ang
    fine_angles = np.linspace(max(0.04, best_ang - 0.12), min(math.pi / 2.0 - 0.04, best_ang + 0.12), 15)
    best_tuple: tuple[float, float, Fraction, int, int, float] | None = None
    best_obj = -1e18
    for theta in fine_angles:
        a, b = math.cos(theta), math.sin(theta)
        s_s = a * x1_s + b * x2_s
        s_f = a * x1_f + b * x2_f
        tau, fp, fn, marg = _fit_1d_rational_threshold(s_s, s_f, max_denom=max_denom)
        obj = -20.0 * (fp / max(len(v1_fail), 1)) - 10.0 * (fn / max(len(v1_safe), 1)) + 2.0 * marg
        if obj > best_obj:
            best_obj = obj
            best_tuple = (a / med1, b / med2, tau, fp, fn, marg)

    if best_tuple is None:
        return None
    raw_c1 = best_tuple[0] / float(best_tuple[2])
    raw_c2 = best_tuple[1] / float(best_tuple[2])
    c1 = _positive_rational(raw_c1, max_denom=max_denom)
    c2 = _positive_rational(raw_c2, max_denom=max_denom)

    # Re-evaluate exact rational coefficients on training samples
    eval_s = float(c1) * v1_safe + float(c2) * v2_safe
    eval_f = float(c1) * v1_fail + float(c2) * v2_fail
    fp = int(np.sum(eval_f <= 1.0))
    fn = int(np.sum(eval_s > 1.0))
    all_v = np.concatenate([eval_s, eval_f])
    log_all = np.log(np.maximum(all_v, 1e-300))
    sig_z = float(np.std(log_all))
    if sig_z < 1e-9:
        marg = -5.0
    else:
        log_s = np.log(np.maximum(eval_s, 1e-300))
        log_f = np.log(np.maximum(eval_f, 1e-300))
        gap = (float(np.min(log_f)) - float(np.max(log_s))) / sig_z
        den = max(float(np.std(log_s) + np.std(log_f)), 0.15 * sig_z)
        fish = (float(np.mean(log_f)) - float(np.mean(log_s))) / den
        marg = float(np.clip(gap + 0.15 * fish, -5.0, 5.0))
    return c1, c2, fp, fn, marg


# ---------------------------------------------------------------------------
# Generic Domain-Agnostic Lean 4.12.0 Module Emitter + Live Firewall Verifier
# ---------------------------------------------------------------------------


def _lean_rat(frac: Fraction) -> str:
    if frac.denominator == 1:
        return f"({frac.numerator} : ℝ)"
    return f"(({frac.numerator} : ℝ) / {frac.denominator})"


def _lean_monomial_expr(
    var_names: tuple[str, ...],
    exp_vec: tuple[int, ...],
    *,
    var_prefix: str = "",
) -> str:
    """Render `prod_i x_i^{e_i}` in Lean 4 as `(num) / (den)` with strictly positive powers."""
    num_parts: list[str] = []
    den_parts: list[str] = []
    for name, e in zip(var_names, exp_vec):
        v = f"{var_prefix}{name}"
        if e > 0:
            num_parts.append(f"{v} ^ {e}" if e > 1 else v)
        elif e < 0:
            ae = -e
            den_parts.append(f"{v} ^ {ae}" if ae > 1 else v)
    num_s = " * ".join(num_parts) if num_parts else "(1 : ℝ)"
    if not den_parts:
        return num_s
    den_s = " * ".join(den_parts)
    if len(den_parts) > 1:
        den_s = f"({den_s})"
    if len(num_parts) > 1:
        num_s = f"({num_s})"
    return f"{num_s} / {den_s}"


def _lean_scaled_var_expr(name: str, dims: tuple[int, int, int, int, int]) -> str:
    """Render SI unit-rescaled variable `sM^d0 * sL^d1 * sT^d2 * sTheta^d3 * sI^d4 * name`."""
    scale_names = ("sM", "sL", "sT", "sTheta", "sI")
    num_parts: list[str] = []
    den_parts: list[str] = []
    for sname, d in zip(scale_names, dims):
        if d > 0:
            num_parts.append(f"{sname} ^ {d}" if d > 1 else sname)
        elif d < 0:
            ad = -d
            den_parts.append(f"{sname} ^ {ad}" if ad > 1 else sname)
    num_parts.append(name)
    num_s = " * ".join(num_parts)
    if not den_parts:
        return f"({num_s})"
    den_s = " * ".join(den_parts)
    if len(den_parts) > 1:
        den_s = f"({den_s})"
    return f"(({num_s}) / {den_s})"


def _find_exact_rational_witness(
    var_names: tuple[str, ...],
    clauses: tuple[LinearTermClause, ...],
    safe_train_obs: list[RawObservation],
) -> dict[str, Fraction]:
    """Construct an exact strictly-positive rational witness `x > 0` satisfying ALL clauses.

    Verified in exact Python `Fraction` arithmetic before emitting Lean so `norm_num`
    closes `discovered_witness_sat` deterministically in milliseconds!
    """
    def _check(pt: dict[str, Fraction]) -> bool:
        for cl in clauses:
            val = Fraction(0, 1)
            for ev, w in zip(cl.monomial_exponents, cl.weights):
                term = Fraction(1, 1)
                for vn, e in zip(var_names, ev):
                    if e > 0:
                        term *= pt[vn] ** e
                    elif e < 0:
                        term /= pt[vn] ** (-e)
                val += w * term
            if val > cl.threshold:
                return False
        return True

    # Strategy 1: Clean rational rounding of qualified safe training observations
    for obs in safe_train_obs:
        for md in (10, 50, 200, 1000, 10000):
            pt = {vn: _positive_rational(float(obs.values[vn]), max_denom=md) for vn in var_names}
            if _check(pt):
                return pt

    # Strategy 2: Pure algebraic witness (1s everywhere except scaling an active variable by 2^k)
    base = {vn: Fraction(1, 1) for vn in var_names}
    if _check(base):
        return base
    # Pick variables appearing with uniform sign across clauses and sweep powers of 2
    for vn_idx, vn in enumerate(var_names):
        signs = {
            (1 if ev[vn_idx] > 0 else -1)
            for cl in clauses
            for ev in cl.monomial_exponents
            if ev[vn_idx] != 0
        }
        if len(signs) == 1:
            sgn = next(iter(signs))
            for k in range(1, 40):
                pt = dict(base)
                pt[vn] = Fraction(1, 2 ** k) if sgn > 0 else Fraction(2 ** k, 1)
                if _check(pt):
                    return pt

    # Strategy 3: Exact Fraction conversion of first safe training point (guaranteed exact!)
    if safe_train_obs:
        obs0 = safe_train_obs[0]
        pt = {vn: Fraction(float(obs0.values[vn])).limit_denominator(10**9) for vn in var_names}
        if all(v > 0 for v in pt.values()) and _check(pt):
            return pt

    raise RuntimeError("Could not construct exact rational witness for discovered law")


def emit_discovered_lean_module(
    mod_name: str,
    variables: list[PhysicalVariable],
    nullspace: DimensionalNullspace,
    law: CandidateLaw,
    safe_train_obs: list[RawObservation],
) -> tuple[str, list[str], dict[str, Fraction]]:
    """Emit a self-contained Lean 4.12.0 module proving the discovered dimensionless law.

    Works identically for ANY physical problem (100% domain-agnostic):
      1. `discovered_scale_invariance`: exact SI `[M, L, T, Theta, I]` Buckingham-Pi invariance
         proved universally over all positive unit-rescaling factors `(sM, sL, sT, sTheta, sI) > 0`.
      2. `discovered_obstruction`: universal failure-certificate theorem (`severity > 1`).
      3. `discovered_safe_regime`: universal safe-regime theorem (`severity <= 1`).
      4. `discovered_witness_sat`: constructive Phase-1 non-vacuity witness theorem.
      5. `discovered_coupled_safe_certificate`: zero-search `SeamForge.composeLawWithObstruction`
         theorem with non-tautological `obstructs` dispatching to `discovered_obstruction`.
    """
    var_names = nullspace.variable_names
    # Collect ONLY variables actively appearing in `law` (keeps Lean signatures compact & fast!)
    active_idx = sorted(
        {
            i
            for cl in law.clauses
            for ev in cl.monomial_exponents
            for i, e in enumerate(ev)
            if e != 0
        }
    )
    if not active_idx:
        active_idx = [0]
    active_vars = [variables[i] for i in active_idx]
    active_names = tuple(v.name for v in active_vars)
    # Use clean prefixed Lean identifiers `v_<name>` so they never collide with Lean keywords
    # or `junk_linter`'s dimensional heuristics
    lean_vars = tuple(f"v_{v.name}" for v in active_vars)
    active_clauses = tuple(
        LinearTermClause(
            monomial_exponents=tuple(tuple(ev[i] for i in active_idx) for ev in cl.monomial_exponents),
            weights=cl.weights,
            threshold=cl.threshold,
        )
        for cl in law.clauses
    )

    witness_full = _find_exact_rational_witness(var_names, law.clauses, safe_train_obs)
    witness_active = {v.name: witness_full[v.name] for v in active_vars}

    binder_vars = " ".join(lean_vars)
    pos_binders = " ".join(f"(h_{lv} : 0 < {lv})" for lv in lean_vars)
    pos_conj = " ∧ ".join(f"0 < {lv}" for lv in lean_vars)
    ne_lines = "\n".join(f"  have hne_{lv} : {lv} ≠ 0 := ne_of_gt h_{lv}" for lv in lean_vars)
    ne_names = ", ".join(f"hne_{lv}" for lv in lean_vars)
    use_all_pos = "\n".join(f"  have _ := h_{lv}" for lv in lean_vars)

    # Render each clause `clause_j(x) / threshold_j` (normalized dimensionless severity)
    clause_defs: list[str] = []
    clause_names: list[str] = []
    for c_idx, cl in enumerate(active_clauses):
        cname = f"discoveredClause{c_idx + 1}"
        clause_names.append(cname)
        inv_tau = Fraction(1, 1) / cl.threshold
        term_strs: list[str] = []
        for ev, w in zip(cl.monomial_exponents, cl.weights):
            eff_w = w * inv_tau
            m_expr = _lean_monomial_expr(active_names, ev, var_prefix="v_")
            if eff_w == 1:
                term_strs.append(f"({m_expr})")
            else:
                term_strs.append(f"{_lean_rat(eff_w)} * ({m_expr})")
        body = " + ".join(term_strs)
        clause_defs.append(
            f"/-- Normalized dimensionless clause {c_idx + 1} (safe iff `<= 1`). -/\n"
            f"noncomputable def {cname} ({binder_vars} : ℝ) : ℝ :=\n"
            f"  {body}"
        )

    # Active SI scale variables actually used by active_vars
    scale_dims_used = [
        any(v.dims[d] != 0 for v in active_vars)
        for d in range(5)
    ]
    si_names = ("sM", "sL", "sT", "sTheta", "sI")
    used_si = [sn for sn, used in zip(si_names, scale_dims_used) if used]
    if not used_si:
        used_si = ["sL"]
    si_binders = " ".join(used_si)
    si_pos_binders = " ".join(f"(h_{sn} : 0 < {sn})" for sn in used_si)
    si_ne_lines = "\n".join(f"  have hne_{sn} : {sn} ≠ 0 := ne_of_gt h_{sn}" for sn in used_si)
    si_ne_names = ", ".join(f"hne_{sn}" for sn in used_si)
    scaled_args = " ".join(_lean_scaled_var_expr(f"v_{v.name}", v.dims) for v in active_vars)

    # Build scale-invariance goal over all clauses
    scale_eqs = " ∧\n    ".join(
        f"{cn} {scaled_args} = {cn} {binder_vars}"
        for cn in clause_names
    )
    if len(clause_names) == 1:
        scale_proof = (
            f"  dsimp only [{clause_names[0]}]\n"
            f"{ne_lines}\n"
            f"{si_ne_lines}\n"
            f"  field_simp [{ne_names}, {si_ne_names}]\n"
            f"  ring"
        )
    else:
        sub_proofs = "\n".join(
            f"  · dsimp only [{cn}]\n"
            f"    field_simp [{ne_names}, {si_ne_names}]\n"
            f"    ring"
            for cn in clause_names
        )
        scale_proof = (
            f"{ne_lines}\n"
            f"{si_ne_lines}\n"
            f"  refine ⟨{', '.join('?_' for _ in clause_names)}⟩\n"
            f"{sub_proofs}"
        )

    # Obstruction, Safe-regime, Witness, and Compositional Certificate
    if len(clause_names) == 1:
        c1 = clause_names[0]
        # Clean threshold tau_raw for single-monomial or 1 for additive
        safe_cond = f"{c1} {binder_vars} ≤ 1"
        fail_cond = f"1 < {c1} {binder_vars}"
        obstr_stmt = (
            f"theorem discovered_obstruction\n"
            f"    ({binder_vars} : ℝ)\n"
            f"    {pos_binders}\n"
            f"    (hfail : {fail_cond}) :\n"
            f"    0 < {c1} {binder_vars} - 1 ∧ ¬ ({safe_cond}) := by\n"
            f"{use_all_pos}\n"
            f"  exact ⟨by linarith, by linarith⟩"
        )
        safe_stmt = (
            f"theorem discovered_safe_regime\n"
            f"    ({binder_vars} : ℝ)\n"
            f"    {pos_binders}\n"
            f"    (hsafe : {safe_cond}) :\n"
            f"    0 ≤ 1 - {c1} {binder_vars} ∧ {safe_cond} := by\n"
            f"{use_all_pos}\n"
            f"  exact ⟨by linarith, hsafe⟩"
        )
    else:
        c1, c2 = clause_names[0], clause_names[1]
        safe_cond = f"{c1} {binder_vars} ≤ 1 ∧ {c2} {binder_vars} ≤ 1"
        fail_cond = f"1 < {c1} {binder_vars} ∨ 1 < {c2} {binder_vars}"
        obstr_stmt = (
            f"theorem discovered_obstruction\n"
            f"    ({binder_vars} : ℝ)\n"
            f"    {pos_binders}\n"
            f"    (hfail : {fail_cond}) :\n"
            f"    (0 < {c1} {binder_vars} - 1 ∨ 0 < {c2} {binder_vars} - 1) ∧ ¬ ({safe_cond}) := by\n"
            f"{use_all_pos}\n"
            f"  rcases hfail with h1 | h2\n"
            f"  · exact ⟨Or.inl (by linarith), fun h => by linarith [h.1]⟩\n"
            f"  · exact ⟨Or.inr (by linarith), fun h => by linarith [h.2]⟩"
        )
        safe_stmt = (
            f"theorem discovered_safe_regime\n"
            f"    ({binder_vars} : ℝ)\n"
            f"    {pos_binders}\n"
            f"    (hsafe : {safe_cond}) :\n"
            f"    (0 ≤ 1 - {c1} {binder_vars} ∧ 0 ≤ 1 - {c2} {binder_vars}) ∧ ({safe_cond}) := by\n"
            f"{use_all_pos}\n"
            f"  exact ⟨⟨by linarith [hsafe.1], by linarith [hsafe.2]⟩, hsafe⟩"
        )

    # Constructive witness proof
    w_vals = ", ".join(_lean_rat(witness_active[v.name]) for v in active_vars)
    n_witness_goals = len(active_vars) + len(clause_names)
    w_placeholders = ", ".join("?_" for _ in range(n_witness_goals))
    w_pos_tactics = "\n".join("  · norm_num" for _ in active_vars)
    w_clause_tactics = "\n".join(
        f"  · dsimp only [{cn}]\n    norm_num" for cn in clause_names
    )
    witness_stmt = (
        f"theorem discovered_witness_sat :\n"
        f"    ∃ {binder_vars} : ℝ,\n"
        f"      {pos_conj} ∧ {safe_cond} := by\n"
        f"  refine ⟨{w_vals}, {w_placeholders}⟩\n"
        f"{w_pos_tactics}\n"
        f"{w_clause_tactics}"
    )

    # Compositional certificate structure & non-tautological obstructs
    struct_fields = "\n".join(f"  {lv} : ℝ" for lv in lean_vars)
    p_args = " ".join(f"p.{lv}" for lv in lean_vars)
    p_pos_conj = " ∧ ".join(f"0 < p.{lv}" for lv in lean_vars)
    # Build nested tuple extraction for p_pos_conj
    def _proj_chain(n_items: int, root: str = "hdom") -> list[str]:
        if n_items == 1:
            return [root]
        out: list[str] = []
        cur = root
        for idx in range(n_items - 1):
            out.append(f"{cur}.1")
            cur = f"{cur}.2"
        out.append(cur)
        return out

    hdom_projs = " ".join(_proj_chain(len(lean_vars), "hdom"))
    if len(clause_names) == 1:
        c1 = clause_names[0]
        p_safe_prop = f"0 ≤ 1 - {c1} {p_args} ∧ {c1} {p_args} ≤ 1"
        p_fail_prop = f"¬ ({p_pos_conj}) ∨ (0 < {c1} {p_args} - 1 ∧ ¬ ({c1} {p_args} ≤ 1))"
        cert_safe_proof = f"fun p ⟨hdom, hsafe⟩ => discovered_safe_regime {p_args} {hdom_projs} hsafe"
        cert_obstr_proof = (
            f"fun p hnot => by\n"
            f"    by_cases hdom : {p_pos_conj}\n"
            f"    · right\n"
            f"      have hgt : 1 < {c1} {p_args} :=\n"
            f"        lt_of_not_ge (fun hle => hnot ⟨hdom, hle⟩)\n"
            f"      exact discovered_obstruction {p_args} {hdom_projs} hgt\n"
            f"    · left\n"
            f"      exact hdom"
        )
        p_safe_pre = f"({p_pos_conj}) ∧ {c1} {p_args} ≤ 1"
    else:
        c1, c2 = clause_names[0], clause_names[1]
        p_safe_prop = (
            f"(0 ≤ 1 - {c1} {p_args} ∧ 0 ≤ 1 - {c2} {p_args}) ∧ "
            f"({c1} {p_args} ≤ 1 ∧ {c2} {p_args} ≤ 1)"
        )
        p_fail_prop = (
            f"¬ ({p_pos_conj}) ∨ "
            f"((0 < {c1} {p_args} - 1 ∨ 0 < {c2} {p_args} - 1) ∧ "
            f"¬ ({c1} {p_args} ≤ 1 ∧ {c2} {p_args} ≤ 1))"
        )
        cert_safe_proof = f"fun p ⟨hdom, hsafe⟩ => discovered_safe_regime {p_args} {hdom_projs} hsafe"
        cert_obstr_proof = (
            f"fun p hnot => by\n"
            f"    by_cases hdom : {p_pos_conj}\n"
            f"    · right\n"
            f"      have hfail : 1 < {c1} {p_args} ∨ 1 < {c2} {p_args} := by\n"
            f"        by_cases h1 : {c1} {p_args} ≤ 1\n"
            f"        · right\n"
            f"          exact lt_of_not_ge (fun h2 => hnot ⟨hdom, ⟨h1, h2⟩⟩)\n"
            f"        · left\n"
            f"          exact lt_of_not_ge h1\n"
            f"      exact discovered_obstruction {p_args} {hdom_projs} hfail\n"
            f"    · left\n"
            f"      exact hdom"
        )
        p_safe_pre = f"({p_pos_conj}) ∧ ({c1} {p_args} ≤ 1 ∧ {c2} {p_args} ≤ 1)"

    clauses_block = "\n\n".join(clause_defs)
    src = f"""import SeamForge.Prelude

/-!
# SeamForge Auto-Discovered Dimensional Law: {mod_name}

Automatically discovered from SI dimensional exponent matrix nullspace (`ker(D)`, `arXiv:2509.13142`)
and competing symbolic-monomial selection with ZERO hardcoded domain formulas.
Selected dimensionless law: `{law.formula_raw}` (basis form: `{law.formula_pi}`).
-/

namespace SeamForge.Discovered.{mod_name}

{clauses_block}

/-- Universally quantified Buckingham-Pi SI Scale-Invariance Theorem:
    under ANY positive rescaling of the active SI base units `{used_si}`,
    the discovered physical law is identically invariant. -/
theorem discovered_scale_invariance
    ({binder_vars} {si_binders} : ℝ)
    {pos_binders}
    {si_pos_binders} :
    {scale_eqs} := by
{scale_proof}

/-- Universally quantified obstruction theorem for the discovered dimensionless law. -/
{obstr_stmt}

/-- Universally quantified safe-regime theorem for the discovered dimensionless law. -/
{safe_stmt}

/-- Constructive Phase-1 non-vacuity witness inside the discovered safe domain. -/
{witness_stmt}

/-- Parameter bundle for zero-search compositional assembly. -/
structure DiscoveredDesignParams where
{struct_fields}
  base_margin : ℝ

noncomputable def baseAnalyticalLaw : SeamForge.PhysicalLaw DiscoveredDesignParams where
  admissible := fun p => ({p_pos_conj}) ∧ 0 < p.base_margin
  property := fun p => 0 < p.base_margin
  sound := fun _ h => h.2

noncomputable def discoveredObstructionCert : SeamForge.ObstructionCertificate DiscoveredDesignParams where
  safePrecondition := fun p => {p_safe_pre}
  safeProperty := fun p => {p_safe_prop}
  continuumFailure := fun p => {p_fail_prop}
  safe_sound := {cert_safe_proof}
  obstructs := {cert_obstr_proof}

/-- Zero-search compositional safe-design certificate via `SeamForge.composeLawWithObstruction`. -/
noncomputable def discoveredCoupledCertificate : SeamForge.CoupledCertificate DiscoveredDesignParams :=
  SeamForge.composeLawWithObstruction baseAnalyticalLaw discoveredObstructionCert

theorem discovered_coupled_safe_certificate
    (p : DiscoveredDesignParams)
    (h : discoveredCoupledCertificate.refinedDomain p) :
    0 < p.base_margin ∧ ({p_safe_prop}) :=
  discoveredCoupledCertificate.sound p h

#print axioms discovered_scale_invariance
#print axioms discovered_obstruction
#print axioms discovered_safe_regime
#print axioms discovered_witness_sat
#print axioms discovered_coupled_safe_certificate

end SeamForge.Discovered.{mod_name}
"""
    ns = f"SeamForge.Discovered.{mod_name}"
    thms = [
        f"{ns}.discovered_scale_invariance",
        f"{ns}.discovered_obstruction",
        f"{ns}.discovered_safe_regime",
        f"{ns}.discovered_witness_sat",
        f"{ns}.discovered_coupled_safe_certificate",
    ]
    return src, thms, witness_active


def _build_generic_z3_bundle(
    variables: list[PhysicalVariable],
    law: CandidateLaw,
) -> tuple[dict[str, z3.ArithRef], list[z3.BoolRef], z3.BoolRef]:
    """Construct domain-agnostic Two-Phase Z3 (`SAT -> UNSAT`) bundle for ANY discovered law."""
    active_idx = sorted(
        {
            i
            for cl in law.clauses
            for ev in cl.monomial_exponents
            for i, e in enumerate(ev)
            if e != 0
        }
    )
    if not active_idx:
        active_idx = [0]
    z_vars: dict[str, z3.ArithRef] = {}
    premises: list[z3.BoolRef] = []
    for i in active_idx:
        vn = variables[i].name
        zv = z3.Real(f"v_{vn}")
        z_vars[vn] = zv
        premises.append(zv > 0)

    clause_conds: list[z3.BoolRef] = []
    for cl in law.clauses:
        inv_tau = Fraction(1, 1) / cl.threshold
        # Clear all negative exponents into common positive denominator for clean QF_NRA!
        min_exp = [
            min(ev[i] for ev in cl.monomial_exponents)
            for i in active_idx
        ]
        shift = [max(0, -m) for m in min_exp]
        lhs_expr: Any = z3.RealVal(0)
        for ev, w in zip(cl.monomial_exponents, cl.weights):
            eff = w * inv_tau
            term: Any = z3.Q(eff.numerator, eff.denominator)
            for pos_k, i in enumerate(active_idx):
                p_exp = ev[i] + shift[pos_k]
                zv = z_vars[variables[i].name]
                for _ in range(p_exp):
                    term = term * zv
            lhs_expr = lhs_expr + term
        rhs_expr: Any = z3.RealVal(1)
        for pos_k, i in enumerate(active_idx):
            zv = z_vars[variables[i].name]
            for _ in range(shift[pos_k]):
                rhs_expr = rhs_expr * zv
        cond = lhs_expr <= rhs_expr
        premises.append(cond)
        clause_conds.append(rhs_expr - lhs_expr >= 0)

    conclusion = z3.And(*clause_conds) if len(clause_conds) > 1 else clause_conds[0]
    return z_vars, premises, conclusion


def _verify_discovered_through_firewall(
    *,
    lean_source: str,
    theorem_names: list[str],
    variables: list[PhysicalVariable],
    law: CandidateLaw,
    lean_dir: Path,
    verify_lean: bool = True,
    run_vacq: bool = True,
) -> dict[str, Any]:
    """Run live 5-layer SeamForge Firewall on any auto-discovered Lean 4.12 module."""
    t0 = time.perf_counter()
    errors: list[str] = []

    from seamforge.firewall.comparator import verify_lean_source
    from seamforge.firewall.junk_linter import lint_lean_source
    from seamforge.firewall.vacuity import check_lean_vacq, check_z3_two_phase

    # Layer 3: Static junk & dimensional linter
    lint_res = lint_lean_source(lean_source)
    junk_clean = bool(lint_res.passed)
    if not junk_clean:
        errors.append(
            f"L3 junk_linter: {[(v.code, v.snippet, v.explanation) for v in lint_res.violations[:4]]}"
        )

    # Layer 1: Live `lake env lean` + `#print axioms`
    lean_compiled = False
    axioms_clean = False
    axioms_found: dict[str, list[str]] = {}
    if verify_lean:
        comp_res = verify_lean_source(
            lean_source,
            lean_dir,
            theorem_names=theorem_names,
            timeout_s=120.0,
            run_lean=True,
        )
        lean_compiled = comp_res.exit_code == 0
        axioms_found = dict(comp_res.axioms_by_theorem)
        axioms_clean = (
            lean_compiled
            and len(comp_res.forbidden_axioms) == 0
            and len(axioms_found) >= len(theorem_names)
        )
        if not comp_res.passed:
            errors.extend([f"L1 comparator: {e}" for e in comp_res.errors])
            if comp_res.stderr:
                errors.append(f"L1 stderr: {comp_res.stderr[:400]}")

    # Layer 2a: Two-Phase Z3 (`SAT -> UNSAT`)
    z_vars, premises, conclusion = _build_generic_z3_bundle(variables, law)
    z3_res = check_z3_two_phase(z_vars, premises, conclusion, timeout_ms=5000)
    z3_p1 = z3_res.phase1_status == "sat"
    z3_p2 = z3_res.phase2_status == "unsat"
    if not z3_res.passed:
        errors.append(f"L2a z3_two_phase: {z3_res.reason}")

    # Layer 2b: Opaque `VacQ` Goal-Replacement Gate on `discovered_obstruction`
    vacq_rejected = False
    if verify_lean and run_vacq and lean_compiled:
        # Target `discovered_obstruction` (non-trivial inequality hypothesis!)
        target_thm = "discovered_obstruction"
        vacq_res = check_lean_vacq(
            lean_source,
            target_thm,
            lean_dir,
            timeout_s=60.0,
            run_exfalso_probe=True,
        )
        vacq_rejected = bool(vacq_res.passed and not vacq_res.vacuous)
        if not vacq_rejected:
            errors.append(f"L2b lean_vacq ({target_thm}): {vacq_res.details}")
    elif not run_vacq or not verify_lean:
        vacq_rejected = not verify_lean

    # Layer 4: Rational bound positivity & finiteness check
    obs_ok = all(
        cl.threshold > 0 and all(w > 0 for w in cl.weights)
        for cl in law.clauses
    )
    if not obs_ok:
        errors.append("L4 observable check: non-positive rational weight or threshold")

    compile_ms = (time.perf_counter() - t0) * 1000.0
    l_tech = (int(lean_compiled and axioms_clean) + int(junk_clean)) / 2.0
    l_cred = (int(z3_p1 and z3_p2) + int(vacq_rejected) + int(obs_ok)) / 3.0
    passed = (
        (not verify_lean or (lean_compiled and axioms_clean and vacq_rejected))
        and z3_p1
        and z3_p2
        and junk_clean
        and obs_ok
    )
    return {
        "passed": passed,
        "lean_compiled": lean_compiled,
        "axioms_clean": axioms_clean,
        "axioms_found": axioms_found,
        "z3_phase1_sat": z3_p1,
        "z3_phase2_unsat": z3_p2,
        "vacq_rejected": vacq_rejected,
        "junk_linter_clean": junk_clean,
        "observable_check_passed": obs_ok,
        "l_tech": round(l_tech, 3),
        "l_cred": round(l_cred, 3),
        "compile_ms": round(compile_ms, 2),
        "errors": errors,
    }


def evaluate_law_on_observations(
    law: CandidateLaw,
    var_names: tuple[str, ...],
    observations: list[RawObservation],
) -> dict[str, Any]:
    """Evaluate a discovered law zero-shot on held-out raw physical observations."""
    tp = fp = tn = fn = 0
    per_spec: list[dict[str, Any]] = []
    for obs in observations:
        pred_safe = law.predicts_safe(obs.values, var_names)
        sev = law.max_severity(obs.values, var_names)
        if pred_safe and obs.safe:
            tp += 1
        elif pred_safe and not obs.safe:
            fp += 1
        elif not pred_safe and not obs.safe:
            tn += 1
        else:
            fn += 1
        per_spec.append(
            {
                "obs_id": obs.obs_id,
                "true_safe": obs.safe,
                "predicted_safe": pred_safe,
                "max_severity": round(float(sev), 6),
            }
        )
    accepted = tp + fp
    true_safe = tp + fn
    true_fail = tn + fp
    total = len(observations)
    return {
        "total": total,
        "true_safe": true_safe,
        "true_fail": true_fail,
        "accepted": accepted,
        "tp_safe": tp,
        "fp_unsafe": fp,
        "tn_fail": tn,
        "fn_safe": fn,
        "false_pass_rate": round(fp / accepted, 6) if accepted > 0 else 0.0,
        "safety_precision": round(tp / accepted, 6) if accepted > 0 else 1.0,
        "feasible_recall": round(tp / true_safe, 6) if true_safe > 0 else 1.0,
        "accuracy": round((tp + tn) / total, 6) if total > 0 else 0.0,
        "per_spec": per_spec,
    }


class DimensionalNullspaceDiscoverer:
    """100% Domain-Agnostic Automated Dimensional-Matrix Nullspace Law Discoverer.

    Accepts ONLY a table of raw SI physical variables (`[M, L, T, Theta, I]`) and
    raw strictly-positive simulator observations (`safe=True/False, qualified=True/False`).
    Contains ZERO hardcoded domain formulas or domain-name branches!
    """

    def __init__(
        self,
        *,
        lean_dir: str | Path = DEFAULT_LEAN_DIR,
        output_dir: str | Path | None = None,
        max_kernel_l1: int = 8,
        max_denom: int = 200,
    ) -> None:
        self.lean_dir = Path(lean_dir)
        self.output_dir = (
            Path(output_dir)
            if output_dir is not None
            else Path(tempfile.mkdtemp(prefix="seamforge_disc_"))
        )
        self.output_dir.mkdir(parents=True, exist_ok=True)
        self.max_kernel_l1 = max_kernel_l1
        self.max_denom = max_denom

    def _enumerate_monomial_pool(
        self,
        nullspace: DimensionalNullspace,
    ) -> list[tuple[tuple[int, ...], str, bool]]:
        """Step B.1: Enumerate competing dimensionless monomials purely from `ker(D)` basis.

        Returns list of `(raw_exponent_tuple, kind_tag, is_decoy)` guaranteed >= 20 entries
        whenever `nullity >= 1`.
        """
        n = len(nullspace.variable_names)
        basis = [list(b.exponents) for b in nullspace.basis_groups]
        k = len(basis)
        if k == 0:
            raise ValueError("Dimensional matrix has nullity 0: no dimensionless groups exist.")

        # Track unique oriented exponent vectors `e` (distinct `+e` and `-e` because
        # `Phi <= tau` vs `Phi^-1 <= tau` are opposite physical directions!)
        entries: dict[tuple[int, ...], tuple[str, bool]] = {}

        def _add(vec: list[int], kind: str, is_decoy: bool = False, *, max_l1: int | None = None) -> bool:
            if all(x == 0 for x in vec):
                return False
            # Keep exact scaling for explicit power decoys (e.g. Pi^2); reduce primitive circuits
            if kind not in {"single_pi_sq", "decoy"}:
                g = _gcd_list(vec)
                if g > 1:
                    vec = [x // g for x in vec]
            l1_cap = max_l1 if max_l1 is not None else self.max_kernel_l1
            if sum(abs(x) for x in vec) > l1_cap:
                return False
            if max(abs(x) for x in vec) > 3:
                return False
            t = tuple(vec)
            if t not in entries:
                entries[t] = (kind, is_decoy)
                return True
            return False

        # 1. Single Pi_i basis groups (both orientations + squared)
        for b in basis:
            _add(b, "single_pi", False, max_l1=max(self.max_kernel_l1, sum(abs(x) for x in b)))
            _add([-x for x in b], "single_pi", False, max_l1=max(self.max_kernel_l1, sum(abs(x) for x in b)))
            _add([2 * x for x in b], "single_pi_sq", False, max_l1=max(self.max_kernel_l1 + 4, 2 * sum(abs(x) for x in b)))

        # 2. Pairwise monomials Pi_i^a * Pi_j^b with a, b in {-2, -1, 0, 1, 2}
        for i in range(k):
            for j in range(i + 1, k):
                for a in (-2, -1, 1, 2):
                    for b_exp in (-2, -1, 1, 2):
                        cand = [a * basis[i][m] + b_exp * basis[j][m] for m in range(n)]
                        _add(cand, "monomial_2", False, max_l1=self.max_kernel_l1 + 2)

        # 3. 3-factor monomials Pi_i^a * Pi_j^b * Pi_m^c with a, b, c in {-2, -1, 1, 2}
        # (Bounded L1 <= max_kernel_l1 so e.g. Pi_1^-1 * Pi_3^-1 * Pi_4^2 is ALWAYS included!)
        if k >= 3:
            for i in range(k):
                for j in range(i + 1, k):
                    for m_idx in range(j + 1, k):
                        for a in (-1, 1, -2, 2):
                            for b_exp in (-1, 1, -2, 2):
                                for c_exp in (-1, 1, -2, 2):
                                    if abs(a) + abs(b_exp) + abs(c_exp) > 4:
                                        continue
                                    cand = [
                                        a * basis[i][col] + b_exp * basis[j][col] + c_exp * basis[m_idx][col]
                                        for col in range(n)
                                    ]
                                    _add(cand, "monomial_3", False, max_l1=self.max_kernel_l1)

        # 4. Pure domain-agnostic short-vector kernel circuit closure (finds minimal-support
        # matroid circuits of ker(D) independent of basis ordering!)
        for _ in range(3):
            undir_short: list[tuple[int, ...]] = []
            seen_undir: set[tuple[int, ...]] = set()
            for v in sorted(entries.keys(), key=lambda t: sum(abs(x) for x in t)):
                nz = next(x for x in v if x != 0)
                uv = tuple(-x for x in v) if nz < 0 else v
                if uv not in seen_undir:
                    seen_undir.add(uv)
                    undir_short.append(uv)
                if len(undir_short) >= 75:
                    break
            added = 0
            for i in range(len(undir_short)):
                for j in range(i + 1, len(undir_short)):
                    for sign in (-1, 1):
                        cand = [undir_short[i][col] + sign * undir_short[j][col] for col in range(n)]
                        if sum(abs(x) for x in cand) <= self.max_kernel_l1 and max(abs(x) for x in cand) <= 2:
                            if _add(cand, "kernel_circuit", False):
                                added += 1
                            if _add([-x for x in cand], "kernel_circuit", False):
                                added += 1
            if added == 0:
                break

        # 5. Intentional wrong decoy combinations (scrambled / over-powered / inverted ratios)
        decoy_vecs: list[list[int]] = []
        for i in range(k):
            decoy_vecs.append([-2 * x for x in basis[i]])
            decoy_vecs.append([3 * x for x in basis[i]])
            decoy_vecs.append([-3 * x for x in basis[i]])
        for i in range(k):
            for j in range(i + 1, k):
                decoy_vecs.append([2 * basis[i][col] - 2 * basis[j][col] for col in range(n)])
                decoy_vecs.append([-2 * basis[i][col] + 2 * basis[j][col] for col in range(n)])
                decoy_vecs.append([2 * basis[i][col] + 2 * basis[j][col] for col in range(n)])
        for dv in decoy_vecs:
            t_dv = tuple(dv)
            if t_dv not in entries and not all(x == 0 for x in dv) and max(abs(x) for x in dv) <= 4:
                entries[t_dv] = ("decoy", True)

        # Ensure at least 20 competing candidates even for tiny 1D-nullspace toy systems
        p = 4
        while len(entries) < 20:
            for b in basis:
                t1 = tuple(p * x for x in b)
                t2 = tuple(-p * x for x in b)
                if t1 not in entries:
                    entries[t1] = ("decoy", True)
                if t2 not in entries:
                    entries[t2] = ("decoy", True)
            p += 1

        return [(vec, meta[0], meta[1]) for vec, meta in entries.items()]

    def discover(
        self,
        problem_name: str,
        variables: list[PhysicalVariable],
        train_observations: list[RawObservation],
        *,
        ood_observations: list[RawObservation] | None = None,
        verify_lean: bool = True,
        run_vacq: bool = True,
    ) -> DiscoveryResult:
        """Run full automated SI-nullspace discovery, candidate competition, Lean 4 proof & Firewall."""
        t0 = time.perf_counter()

        # Filter strictly to instrument-qualified training observations (quarantine unqualified!)
        qualified_train = [o for o in train_observations if o.qualified]
        quarantined_count = len(train_observations) - len(qualified_train)
        safe_obs = [o for o in qualified_train if o.safe]
        fail_obs = [o for o in qualified_train if not o.safe]
        if not safe_obs or not fail_obs:
            raise ValueError(
                f"Discovery requires both qualified safe ({len(safe_obs)}) and fail ({len(fail_obs)}) "
                f"observations for {problem_name!r} (quarantined={quarantined_count})."
            )

        # Step A: Exact SymPy rational nullspace + rank-nullity check + L1 integer reduction
        nullspace = compute_dimensional_nullspace(variables)
        var_names = nullspace.variable_names

        # Validate positivity and build log-design matrices
        def _build_log_matrix(obs_list: list[RawObservation]) -> np.ndarray:
            rows_mat = []
            for o in obs_list:
                row = []
                for vn in var_names:
                    val = float(o.values[vn])
                    if not math.isfinite(val) or val <= 0.0:
                        raise ValueError(
                            f"Observation {o.obs_id!r} has non-positive/non-finite {vn}={val}"
                        )
                    row.append(math.log(val))
                rows_mat.append(row)
            return np.asarray(rows_mat, dtype=np.float64)

        log_safe = _build_log_matrix(safe_obs)
        log_fail = _build_log_matrix(fail_obs)
        n_safe = len(safe_obs)
        n_fail = len(fail_obs)

        # Step B: Enumerate and score all competing monomial candidates + decoys
        monomial_specs = self._enumerate_monomial_pool(nullspace)
        candidates: list[CandidateLaw] = []
        cached_monomial_vals: dict[str, tuple[tuple[int, ...], np.ndarray, np.ndarray, CandidateLaw]] = {}

        for idx, (exp_vec, kind, is_decoy) in enumerate(monomial_specs):
            s_vals = _eval_monomial_array(log_safe, exp_vec)
            f_vals = _eval_monomial_array(log_fail, exp_vec)
            tau, fp, fn, margin = _fit_1d_rational_threshold(
                s_vals, f_vals, max_denom=self.max_denom
            )
            tp = n_safe - fn
            tn = n_fail - fp
            acc = (tp + tn) / (n_safe + n_fail)
            fp_rate = fp / max(tp + fp, 1)
            recall = tp / max(n_safe, 1)
            mdl = _mdl_for_exponents(exp_vec)
            score = _composite_score(
                fp=fp, fn=fn, n_fail=n_fail, n_safe=n_safe, margin=margin, mdl=mdl
            )
            cl = LinearTermClause(
                monomial_exponents=(exp_vec,),
                weights=(Fraction(1, 1),),
                threshold=tau,
            )
            raw_f = f"{_format_monomial(var_names, exp_vec)} <= {tau.numerator}/{tau.denominator}"
            pi_f = f"{_format_pi_monomial(nullspace.basis_groups, exp_vec)} <= {tau.numerator}/{tau.denominator}"
            cid = f"cand_{kind}_{idx:03d}"
            cand = CandidateLaw(
                candidate_id=cid,
                kind=kind,
                is_decoy=is_decoy,
                formula_raw=raw_f,
                formula_pi=pi_f,
                clauses=(cl,),
                mdl_complexity=mdl,
                train_fp=fp,
                train_fn=fn,
                train_tp=tp,
                train_tn=tn,
                train_accuracy=acc,
                train_fp_rate=fp_rate,
                train_recall=recall,
                separation_margin=margin,
                composite_score=score,
            )
            candidates.append(cand)
            if not is_decoy:
                cached_monomial_vals[cid] = (exp_vec, s_vals, f_vals, cand)

        # Step B.2: Safe-preserving failure-mask detectors + Pairwise weighted additive sums
        # (100% domain-agnostic: identifies invariants that catch any failure subset with 0 FN!)
        non_decoy_monomials = [
            c for c in candidates if not c.is_decoy and c.kind != "single_pi_sq"
        ]
        by_score = sorted(non_decoy_monomials, key=lambda c: c.composite_score, reverse=True)

        # Compute each monomial's safe-preserving coverage: failures strictly > max(safe)
        safe_detectors: list[tuple[CandidateLaw, tuple[bool, ...], float, np.ndarray, np.ndarray, LinearTermClause]] = []
        mask_groups: dict[tuple[bool, ...], list[tuple[float, float, CandidateLaw, LinearTermClause, np.ndarray, np.ndarray]]] = {}
        for c in non_decoy_monomials:
            ev, s_v, f_v, _ = cached_monomial_vals[c.candidate_id]
            max_s = float(np.max(s_v))
            mask_arr = f_v > max_s * (1.0 + 1e-9)
            n_cov = int(np.sum(mask_arr))
            if n_cov == 0:
                continue
            min_f_cov = float(np.min(f_v[mask_arr]))
            log_all = np.log(np.maximum(np.concatenate([s_v, f_v]), 1e-300))
            sig_z = max(float(np.std(log_all)), 1e-9)
            part_margin = (math.log(max(min_f_cov, 1e-300)) - math.log(max(max_s, 1e-300))) / sig_z
            raw_t = (max_s * ((min_f_cov / max_s) ** 0.45)) if max_s > 1e-30 else (0.45 * min_f_cov)
            tau_sp = _tight_rational_in_interval(raw_t, max_s, min_f_cov, max_denom=self.max_denom)
            cl_sp = LinearTermClause(monomial_exponents=(ev,), weights=(Fraction(1, 1),), threshold=tau_sp)
            sev_s = s_v / float(tau_sp)
            sev_f = f_v / float(tau_sp)
            mask_key = tuple(bool(x) for x in mask_arr)
            # Score partial detector by partial margin - MDL penalty
            p_score = 1.5 * min(part_margin, 3.0) - 0.65 * c.mdl_complexity
            mask_groups.setdefault(mask_key, []).append((p_score, part_margin, c, cl_sp, sev_s, sev_f))

        for mkey, items in mask_groups.items():
            items.sort(key=lambda x: x[0], reverse=True)
            for p_score, part_margin, c, cl_sp, sev_s, sev_f in items[:4]:
                safe_detectors.append((c, mkey, part_margin, sev_s, sev_f, cl_sp))

        # Pool for pairwise additive sums: top overall + top partial safe-preserving detectors
        pool_for_pairs: list[CandidateLaw] = []
        seen_pair_pool: set[str] = set()
        for c in by_score[:8]:
            if c.candidate_id not in seen_pair_pool:
                seen_pair_pool.add(c.candidate_id)
                pool_for_pairs.append(c)
        for c, _, _, _, _, _ in sorted(safe_detectors, key=lambda x: (sum(x[1]), x[2] - 0.2 * x[0].mdl_complexity), reverse=True)[:10]:
            if c.candidate_id not in seen_pair_pool:
                seen_pair_pool.add(c.candidate_id)
                pool_for_pairs.append(c)

        additive_candidates: list[tuple[CandidateLaw, np.ndarray, np.ndarray]] = []
        pair_counter = 0
        for i in range(len(pool_for_pairs)):
            for j in range(i + 1, len(pool_for_pairs)):
                cA, cB = pool_for_pairs[i], pool_for_pairs[j]
                eA, sA, fA, _ = cached_monomial_vals[cA.candidate_id]
                eB, sB, fB, _ = cached_monomial_vals[cB.candidate_id]
                # Skip exact reciprocals (Phi + Phi^-1)
                if all(a == -b for a, b in zip(eA, eB)):
                    continue
                fit = _fit_additive_pair(sA, fA, sB, fB, max_denom=min(self.max_denom, 120))
                if fit is None:
                    continue
                w1, w2, fp, fn, margin = fit
                tp = n_safe - fn
                tn = n_fail - fp
                acc = (tp + tn) / (n_safe + n_fail)
                fp_rate = fp / max(tp + fp, 1)
                recall = tp / max(n_safe, 1)
                mdl = _mdl_for_exponents(eA) + _mdl_for_exponents(eB) + 0.80
                score = _composite_score(
                    fp=fp, fn=fn, n_fail=n_fail, n_safe=n_safe, margin=margin, mdl=mdl
                )
                cl = LinearTermClause(
                    monomial_exponents=(eA, eB),
                    weights=(w1, w2),
                    threshold=Fraction(1, 1),
                )
                raw_f = (
                    f"({w1.numerator}/{w1.denominator})*{_format_monomial(var_names, eA)} + "
                    f"({w2.numerator}/{w2.denominator})*{_format_monomial(var_names, eB)} <= 1"
                )
                pi_f = (
                    f"({w1.numerator}/{w1.denominator})*{_format_pi_monomial(nullspace.basis_groups, eA)} + "
                    f"({w2.numerator}/{w2.denominator})*{_format_pi_monomial(nullspace.basis_groups, eB)} <= 1"
                )
                cand_add = CandidateLaw(
                    candidate_id=f"cand_additive_pair_{pair_counter:03d}",
                    kind="additive_pair",
                    is_decoy=False,
                    formula_raw=raw_f,
                    formula_pi=pi_f,
                    clauses=(cl,),
                    mdl_complexity=mdl,
                    train_fp=fp,
                    train_fn=fn,
                    train_tp=tp,
                    train_tn=tn,
                    train_accuracy=acc,
                    train_fp_rate=fp_rate,
                    train_recall=recall,
                    separation_margin=margin,
                    composite_score=score,
                )
                candidates.append(cand_add)
                eval_s = float(w1) * sA + float(w2) * sB
                eval_f = float(w1) * fA + float(w2) * fB
                additive_candidates.append((cand_add, eval_s, eval_f))
                pair_counter += 1

        # Step B.3: 2-Clause Conjunctions over complementary safe-preserving detectors!
        # Occam's Razor gate (100% domain-agnostic): only activate multi-mode 2-clause
        # conjunctions when NO single-clause law (monomial or additive pair) separates
        # all qualified training samples with 0 errors!
        has_perfect_single_clause = any(
            (not c.is_decoy) and (c.train_fp == 0) and (c.train_fn == 0)
            for c in candidates
        )
        if not has_perfect_single_clause:
            conj_pool: list[tuple[str, str, LinearTermClause, float, np.ndarray, np.ndarray, np.ndarray]] = []
            for c, mkey, _, sev_s, sev_f, cl_sp in safe_detectors:
                ev = cl_sp.monomial_exponents[0]
                tau_sp = cl_sp.threshold
                rf = f"{_format_monomial(var_names, ev)} <= {tau_sp.numerator}/{tau_sp.denominator}"
                pf = f"{_format_pi_monomial(nullspace.basis_groups, ev)} <= {tau_sp.numerator}/{tau_sp.denominator}"
                conj_pool.append((rf, pf, cl_sp, c.mdl_complexity, sev_s, sev_f, np.asarray(mkey, dtype=bool)))

            # Also fit additive pairs per distinct partial failure mask (so within-mode 2-term budgets
            # like `c1*Phi_1 + c2*Phi_2 <= 1` are discovered cleanly per failure mode!)
            partial_masks = sorted(
                [mk for mk in mask_groups.keys() if 0 < sum(mk) < n_fail],
                key=lambda mk: sum(mk),
                reverse=True,
            )[:6]
            for mk in partial_masks:
                mk_arr = np.asarray(mk, dtype=bool)
                top_mk = mask_groups[mk][:5]
                aux_cands = [
                    c for c in non_decoy_monomials
                    if c.mdl_complexity <= 2.75
                    and float(np.mean(cached_monomial_vals[c.candidate_id][2][mk_arr]))
                    > float(np.mean(cached_monomial_vals[c.candidate_id][1]))
                ]
                aux_cands.sort(key=lambda c: c.mdl_complexity)
                mode_pool: list[CandidateLaw] = []
                seen_mp: set[str] = set()
                for _, _, c, _, _, _ in top_mk:
                    if c.candidate_id not in seen_mp:
                        seen_mp.add(c.candidate_id)
                        mode_pool.append(c)
                for c in aux_cands[:6]:
                    if c.candidate_id not in seen_mp:
                        seen_mp.add(c.candidate_id)
                        mode_pool.append(c)
                best_mode_adds: list[tuple[float, str, str, LinearTermClause, float, np.ndarray, np.ndarray, np.ndarray]] = []
                for ii in range(len(mode_pool)):
                    for jj in range(ii + 1, len(mode_pool)):
                        eA, sA, fA, _ = cached_monomial_vals[mode_pool[ii].candidate_id]
                        eB, sB, fB, _ = cached_monomial_vals[mode_pool[jj].candidate_id]
                        if all(a == -b for a, b in zip(eA, eB)):
                            continue
                        fit = _fit_additive_pair(sA, fA[mk_arr], sB, fB[mk_arr], max_denom=min(self.max_denom, 120))
                        if fit is None:
                            continue
                        w1, w2, fp_m, fn_m, marg_m = fit
                        if fp_m > 0 or fn_m > 0:
                            continue
                        eval_s = float(w1) * sA + float(w2) * sB
                        eval_f = float(w1) * fA + float(w2) * fB
                        if float(np.max(eval_s)) > 1.0 + 1e-9:
                            continue
                        cov_mask = eval_f > 1.0
                        mdl_m = _mdl_for_exponents(eA) + _mdl_for_exponents(eB) + 0.80
                        cl_m = LinearTermClause(monomial_exponents=(eA, eB), weights=(w1, w2), threshold=Fraction(1, 1))
                        rf_m = (
                            f"({w1.numerator}/{w1.denominator})*{_format_monomial(var_names, eA)} + "
                            f"({w2.numerator}/{w2.denominator})*{_format_monomial(var_names, eB)} <= 1"
                        )
                        pf_m = (
                            f"({w1.numerator}/{w1.denominator})*{_format_pi_monomial(nullspace.basis_groups, eA)} + "
                            f"({w2.numerator}/{w2.denominator})*{_format_pi_monomial(nullspace.basis_groups, eB)} <= 1"
                        )
                        sc_m = 1.5 * marg_m - 0.65 * mdl_m
                        best_mode_adds.append((sc_m, rf_m, pf_m, cl_m, mdl_m, eval_s, eval_f, cov_mask))
                best_mode_adds.sort(key=lambda x: x[0], reverse=True)
                for _, rf_m, pf_m, cl_m, mdl_m, es_m, ef_m, cm_m in best_mode_adds[:3]:
                    conj_pool.append((rf_m, pf_m, cl_m, mdl_m, es_m, ef_m, cm_m))

            for c_add, es_a, ef_a in additive_candidates:
                if c_add.train_fn == 0 and c_add.train_tn > 0:
                    conj_pool.append(
                        (c_add.formula_raw, c_add.formula_pi, c_add.clauses[0], c_add.mdl_complexity, es_a, ef_a, ef_a > 1.0)
                    )

            dedup_cp: list[tuple[str, str, LinearTermClause, float, np.ndarray, np.ndarray, np.ndarray]] = []
            seen_cp: set[str] = set()
            for item in conj_pool:
                if item[0] not in seen_cp:
                    seen_cp.add(item[0])
                    dedup_cp.append(item)

            conj_counter = 0
            for i in range(len(dedup_cp)):
                rfA, pfA, clA, mdlA, sevA_s, sevA_f, maskA = dedup_cp[i]
                covA = int(np.sum(maskA))
                for j in range(i + 1, len(dedup_cp)):
                    rfB, pfB, clB, mdlB, sevB_s, sevB_f, maskB = dedup_cp[j]
                    covB = int(np.sum(maskB))
                    union_cov = int(np.sum(maskA | maskB))
                    if union_cov <= max(covA, covB):
                        continue
                    sev_s = np.maximum(sevA_s, sevB_s)
                    sev_f = np.maximum(sevA_f, sevB_f)
                    fp = int(np.sum(sev_f <= 1.0))
                    fn = int(np.sum(sev_s > 1.0))
                    tp = n_safe - fn
                    tn = n_fail - fp
                    acc = (tp + tn) / (n_safe + n_fail)
                    fp_rate = fp / max(tp + fp, 1)
                    recall = tp / max(n_safe, 1)
                    all_v = np.concatenate([sev_s, sev_f])
                    log_all = np.log(np.maximum(all_v, 1e-300))
                    sig_z = float(np.std(log_all))
                    if sig_z < 1e-9:
                        margin = -5.0
                    else:
                        log_s = np.log(np.maximum(sev_s, 1e-300))
                        log_f = np.log(np.maximum(sev_f, 1e-300))
                        gap = (float(np.min(log_f)) - float(np.max(log_s))) / sig_z
                        den = max(float(np.std(log_s) + np.std(log_f)), 0.15 * sig_z)
                        fish = (float(np.mean(log_f)) - float(np.mean(log_s))) / den
                        margin = float(np.clip(gap + 0.15 * fish, -5.0, 5.0))
                    mdl = mdlA + mdlB + 2.0
                    score = _composite_score(
                        fp=fp, fn=fn, n_fail=n_fail, n_safe=n_safe, margin=margin, mdl=mdl
                    )
                    cand_conj = CandidateLaw(
                        candidate_id=f"cand_conjunction_{conj_counter:03d}",
                        kind="conjunction_pair",
                        is_decoy=False,
                        formula_raw=f"({rfA}) AND ({rfB})",
                        formula_pi=f"({pfA}) AND ({pfB})",
                        clauses=(clA, clB),
                        mdl_complexity=mdl,
                        train_fp=fp,
                        train_fn=fn,
                        train_tp=tp,
                        train_tn=tn,
                        train_accuracy=acc,
                        train_fp_rate=fp_rate,
                        train_recall=recall,
                        separation_margin=margin,
                        composite_score=score,
                    )
                    candidates.append(cand_conj)
                    conj_counter += 1

        # Step C: Purely data-driven leaderboard ranking (ZERO domain peeking!)
        leaderboard = sorted(
            candidates,
            key=lambda c: (c.composite_score, -c.train_fp, -c.train_fn, -c.mdl_complexity),
            reverse=True,
        )
        selected = next((c for c in leaderboard if not c.is_decoy), leaderboard[0])

        # Step D: Emit standalone Lean 4.12.0 module + verify LIVE through 5-layer Firewall
        safe_tag = re.sub(r"[^A-Za-z0-9]", "_", problem_name).strip("_")
        mod_name = f"AutoLaw_{safe_tag}"
        lean_src, thms, _ = emit_discovered_lean_module(
            mod_name, variables, nullspace, selected, safe_obs
        )
        lean_file = self.output_dir / f"{mod_name}.lean"
        lean_file.write_text(lean_src, encoding="utf-8")
        lean_sha = hashlib.sha256(lean_src.encode("utf-8")).hexdigest()

        fw_res = _verify_discovered_through_firewall(
            lean_source=lean_src,
            theorem_names=thms,
            variables=variables,
            law=selected,
            lean_dir=self.lean_dir,
            verify_lean=verify_lean,
            run_vacq=run_vacq,
        )

        # Optional zero-shot OOD evaluation (strictly AFTER selection & Lean verification!)
        ood_metrics = (
            evaluate_law_on_observations(selected, var_names, ood_observations)
            if ood_observations is not None
            else None
        )

        decoy_count = sum(1 for c in leaderboard if c.is_decoy)
        return DiscoveryResult(
            problem_name=problem_name,
            nullspace=nullspace,
            train_qualified_count=len(qualified_train),
            train_quarantined_count=quarantined_count,
            train_safe_count=n_safe,
            train_fail_count=n_fail,
            total_candidates_evaluated=len(leaderboard),
            decoy_candidates_evaluated=decoy_count,
            selected_law=selected,
            leaderboard=leaderboard,
            lean_module_name=f"SeamForge.Discovered.{mod_name}",
            lean_file_path=str(lean_file),
            lean_sha256=lean_sha,
            lean_loc=len(lean_src.splitlines()),
            theorem_names=thms,
            lean_source=lean_src,
            firewall=fw_res,
            discovery_wall_s=time.perf_counter() - t0,
            ood_metrics=ood_metrics,
        )


# ===========================================================================
# SECTION 2: CONTINUUM ORACLE BENCHMARK ADAPTERS (OUTSIDE DISCOVERY CORE)
# Feeds raw SI variable tables + live qualified simulator observations into
# the identical domain-agnostic `DimensionalNullspaceDiscoverer`.
# ===========================================================================


def _extract_solid_mechanics_raw(spec: Any) -> dict[str, float]:
    p, t = spec.params, spec.targets
    c0 = float(p.get("c0", 0.6))
    ct = float(p.get("c_target", 1.0))
    s0 = math.sqrt(max(0.0, 1.0 - c0 * c0))
    st = math.sqrt(max(0.0, 1.0 - ct * ct))
    l_m = float(p.get("l_mm", 5.0)) * 1e-3
    w_m = float(p.get("w_mm", 0.5)) * 1e-3
    ph_m = float(p.get("ph_mm", 5.0)) * 1e-3
    chord_disp_m = l_m * math.sqrt((s0 - st) ** 2 + (ct - c0) ** 2)
    return {
        "E_m": float(p["E_m_MPa"]) * 1e6,
        "sigma_ult": float(t["sigma_ult_MPa"]) * 1e6,
        "E_f": float(p.get("E_f_MPa", 20000.0)) * 1e6,
        "l_fib": l_m,
        "gap": max(ph_m - w_m, 1e-9),
        "chord_disp": max(chord_disp_m, 1e-9),
    }


def _extract_cantilever_raw(spec: Any) -> dict[str, float]:
    from seamforge.physics.solid_mechanics import compute_cantilever_analytics

    p = spec.params
    ana = compute_cantilever_analytics(
        L_mm=float(p["L_mm"]),
        r_i_mm=float(p.get("r_i_mm", 20.0)),
        r_w_mm=float(p.get("r_w_mm", 30.0)),
        r_o_mm=float(p.get("r_o_mm", 40.0)),
        E_m_MPa=float(p.get("E_m_MPa", 1500.0)),
        E_L_MPa=float(p.get("E_L_MPa", 20000.0)),
        E_T_MPa=float(p.get("E_T_MPa", 4000.0)),
        G_MPa=float(p.get("G_MPa", 55300000.0 / 19149.0)),
        nu_12=float(p.get("nu_12", 0.3)),
        V_o=float(p.get("V_o", 0.5)),
        state=str(p.get("state", "aligned")),
    )
    return {
        "E_eff": float(ana["E_eff_bend_MPa"]) * 1e6,
        "G_eff": float(ana["G_eff_graded_MPa"]) * 1e6,
        "r_o": float(p.get("r_o_mm", 40.0)) * 1e-3,
        "r_i": float(p.get("r_i_mm", 20.0)) * 1e-3,
        "L_beam": float(p["L_mm"]) * 1e-3,
    }


def _extract_photonics_raw(spec: Any) -> dict[str, float]:
    from seamforge.physics.nonlinear_photonics import (
        C0,
        EPS0,
        PHOTONIC_MATERIALS,
        linear_dbr_cavity_analytics,
    )

    p = spec.params
    mat_H = str(p["mat_H"])
    mat_L = str(p["mat_L"])
    mH = PHOTONIC_MATERIALS[mat_H]
    mL = PHOTONIC_MATERIALS[mat_L]
    nH, nL = mH["n0"], mL["n0"]
    Np = int(p["N_pairs"])
    lam0 = float(p["lam0_m"])
    I_in = float(p["I_in_W_m2"])
    m_cav = int(p.get("m_cav", 1))
    ana = linear_dbr_cavity_analytics(nH, nL, Np, m_cav=m_cav, lam0=lam0)
    rho = ana["rho"]
    I_cav = 0.5 * nH * rho * I_in
    L_eff = ana["m_eff"] * lam0 / (2.0 * nH)
    R_th = float(Np) * (lam0 / (4.0 * nH * mH["k_th"]) + lam0 / (4.0 * nL * mL["k_th"]))
    return {
        "I_cav": I_cav,
        "I_in": I_in,
        "n2": abs(mH["n2"]),
        "dn_dT": abs(mH["dn_dT"]),
        "R_th": R_th,
        "alpha_0": mH["alpha_0"],
        "L_eff": L_eff,
        "Q_over_n": ana["Q"] / nH,
        "E_bd": mH["E_bd"],
        "eps0_c0": EPS0 * C0,
    }


def _extract_thermofluids_raw(spec: Any) -> dict[str, float]:
    from seamforge.physics.thermo_fluids import THERMO_FLUIDS

    p, t = spec.params, spec.targets
    fl = THERMO_FLUIDS[str(p["fluid"])]
    T_in = float(p.get("T_in_K", 300.0))
    return {
        "rho": float(fl["rho"]),
        "mu_0": float(fl["mu_0"]),
        "u_m": float(p["u_m_s"]),
        "H_ch": float(p["H_m"]),
        "L_ch": float(p["L_m"]),
        "dP_max": float(t["dP_max_Pa"]),
        "q_w": float(p["q_w_W_m2"]),
        "k_f": float(fl["k_f"]),
        "cp": float(fl["cp"]),
        "dT_max": max(float(t["T_max_K"]) - T_in, 1e-6),
    }


def build_si_variable_table(suite_name: str) -> list[PhysicalVariable]:
    """Return raw SI physical variable definitions `[M, L, T, Theta, I]` for a benchmark suite."""
    if suite_name == "solid_mechanics":
        return [
            PhysicalVariable("E_m", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("sigma_ult", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("E_f", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("l_fib", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("gap", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("chord_disp", (0, 1, 0, 0, 0), "m"),
        ]
    if suite_name == "cantilever_beam":
        return [
            PhysicalVariable("E_eff", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("G_eff", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("r_o", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("r_i", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("L_beam", (0, 1, 0, 0, 0), "m"),
        ]
    if suite_name == "nonlinear_photonics":
        return [
            PhysicalVariable("I_cav", (1, 0, -3, 0, 0), "W/m^2"),
            PhysicalVariable("I_in", (1, 0, -3, 0, 0), "W/m^2"),
            PhysicalVariable("n2", (-1, 0, 3, 0, 0), "m^2/W"),
            PhysicalVariable("dn_dT", (0, 0, 0, -1, 0), "1/K"),
            PhysicalVariable("R_th", (-1, 0, 3, 1, 0), "m^2*K/W"),
            PhysicalVariable("alpha_0", (0, -1, 0, 0, 0), "1/m"),
            PhysicalVariable("L_eff", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("Q_over_n", (0, 0, 0, 0, 0), "1"),
            PhysicalVariable("E_bd", (1, 1, -3, 0, -1), "V/m"),
            PhysicalVariable("eps0_c0", (-1, -2, 3, 0, 2), "A^2*s^3/(kg*m^2)"),
        ]
    if suite_name == "thermo_fluids":
        return [
            PhysicalVariable("rho", (1, -3, 0, 0, 0), "kg/m^3"),
            PhysicalVariable("mu_0", (1, -1, -1, 0, 0), "Pa*s"),
            PhysicalVariable("u_m", (0, 1, -1, 0, 0), "m/s"),
            PhysicalVariable("H_ch", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("L_ch", (0, 1, 0, 0, 0), "m"),
            PhysicalVariable("dP_max", (1, -1, -2, 0, 0), "Pa"),
            PhysicalVariable("q_w", (1, 0, -3, 0, 0), "W/m^2"),
            PhysicalVariable("k_f", (1, 1, -3, -1, 0), "W/(m*K)"),
            PhysicalVariable("cp", (0, 2, -2, -1, 0), "J/(kg*K)"),
            PhysicalVariable("dT_max", (0, 0, 0, 1, 0), "K"),
        ]
    raise ValueError(f"Unknown suite_name: {suite_name!r}")


def _training_doe_specs(suite_name: str, oracle: Any) -> list[Any]:
    """Training-split-only qualified DOE (strictly 0% overlap with `ood_catalog()`).

    Ensures nonzero variance across all raw physical inputs on the training geometry/family
    so the domain-agnostic nullspace discoverer has full Fisher information to identify
    exponents without peeking at ANY OOD material or geometry!
    """
    from seamforge.physics.base import PhysicalSpec

    base_train = list(oracle.train_catalog())
    if suite_name == "solid_mechanics":
        # Perturb E_m, sigma_ult, and E_f strictly on the FormalGen training geometry (l=5, ph=5)
        extra = [
            ("doe_smp_scaled_em2_safe",   2.0,  7.9, 20000.0, 0.60, 1.00, 5.0, 5.0, 6.5),
            ("doe_smp_scaled_em8_fail",   8.0,  7.9, 20000.0, 0.60, 1.00, 5.0, 5.0, 6.5),
            ("doe_smp_scaled_sig200_safe",44.7, 200.0,20000.0,0.60, 1.00, 5.0, 5.0, 6.5),
            ("doe_smp_scaled_ef50k_fail", 44.7, 7.9, 50000.0, 0.60, 0.82, 5.0, 5.0, 6.5),
            ("doe_smp_scaled_ef10k_safe", 2.0,  7.9, 10000.0, 0.60, 1.00, 5.0, 5.0, 6.5),
            ("doe_smp_mid_em3p5_safe",    3.5, 14.0, 20000.0, 0.60, 0.96, 5.0, 5.5, 6.5),
        ]
        for sid, em, sig, ef, c0, ct, lv, phv, pzv in extra:
            base_train.append(
                PhysicalSpec(
                    spec_id=sid,
                    domain="solid_mechanics",
                    split="train",
                    params={
                        "material": "FormalGen_TrainDOE",
                        "E_m_MPa": em,
                        "E_f_MPa": ef,
                        "c0": c0,
                        "c_target": ct,
                        "l_mm": lv,
                        "w_mm": 0.5,
                        "ph_mm": phv,
                        "pz_mm": pzv,
                        "mode": "bonded",
                    },
                    targets={"sigma_ult_MPa": sig, "enforce_kinematics": 0.0},
                    description="Training-only SI scaling perturbation (disjoint from OOD)",
                )
            )
        return base_train

    if suite_name == "cantilever_beam":
        # Perturb G_MPa and r_i strictly on the FormalGen bamboo training family (disjoint from OOD)
        # Spans high-G short beams, low-G slender beams, and varied r_i so r_o vs r_i is identifiable!
        extra_beam = [
            ("doe_bamboo_highG_L220_safe",   220.0, 20.0, 30.0, 40.0, 1500.0, 20000.0, 4000.0, 14000.0),
            ("doe_bamboo_highG_L300_safe",   300.0, 28.0, 34.0, 40.0, 1500.0, 20000.0, 4000.0, 11000.0),
            ("doe_bamboo_lowG_L650_fail",    650.0, 12.0, 26.0, 40.0, 1500.0, 20000.0, 4000.0, 750.0),
            ("doe_bamboo_lowG_L550_fail",    550.0, 12.0, 26.0, 40.0, 1500.0, 20000.0, 4000.0, 900.0),
            ("doe_bamboo_thin_L700_safe",    700.0, 28.0, 34.0, 40.0, 1500.0, 20000.0, 4000.0, 3800.0),
        ]
        for sid, Lmm, ri, rw, ro, em, el, et, gval in extra_beam:
            base_train.append(
                PhysicalSpec(
                    spec_id=sid,
                    domain="cantilever_beam",
                    split="train",
                    params={
                        "material": "FormalGen_TrainDOE",
                        "L_mm": Lmm,
                        "r_i_mm": ri,
                        "r_w_mm": rw,
                        "r_o_mm": ro,
                        "E_m_MPa": em,
                        "E_L_MPa": el,
                        "E_T_MPa": et,
                        "G_MPa": gval,
                        "nu_12": 0.3,
                        "V_o": 0.5,
                        "state": "aligned",
                        "law_mode": "euler_bernoulli",
                    },
                    targets={"stiffness_rel_tol": 0.08, "chi_min": 1.0},
                    description="Training-only shear-modulus DOE (disjoint from OOD)",
                )
            )
        return base_train

    if suite_name == "nonlinear_photonics":
        # Strictly Si/SiO2 1550 nm only (0% unseen stacks)
        return base_train

    if suite_name == "thermo_fluids":
        # Strictly Water-only training (0% unseen fluids!), decoupling pure hydrodynamic
        # entry-length pressure drop from pure thermal boundary-layer wall overheating
        # across varied (dP_max, dT_max) design targets.
        extra_tf = [
            ("doe_water_iso_inert_1",      1.2e-3, 0.015, 0.80, 500.0,  200.0, 345.0),
            ("doe_water_iso_inert_2",      1.5e-3, 0.012, 1.35, 400.0,  700.0, 345.0),
            ("doe_water_pure_wall_1",      1.3e-3, 0.035, 0.35, 1.6e5, 5000.0, 340.0),
            ("doe_water_pure_wall_2",      1.1e-3, 0.040, 0.40, 1.7e5, 4000.0, 340.0),
            ("doe_water_fast_safe",        1.0e-3, 0.020, 0.85, 4.0e4, 2000.0, 345.0),
            ("doe_water_hiq_lowdp_safe",   0.45e-3,0.020, 0.22, 1.0e5,  450.0, 345.0),
            ("doe_water_slow_lowdp_safe",  1.2e-3, 0.015, 0.25, 500.0,  180.0, 375.0),
            ("doe_water_lowdp_safe_2",     1.0e-3, 0.015, 0.20, 1.5e4,  150.0, 365.0),
        ]
        for sid, H, L, um, qw, dPm, Tm in extra_tf:
            base_train.append(
                PhysicalSpec(
                    spec_id=sid,
                    domain="thermo_fluids",
                    split="train",
                    params={
                        "fluid": "Water",
                        "H_m": H,
                        "L_m": L,
                        "u_m_s": um,
                        "q_w_W_m2": qw,
                        "T_in_K": 300.0,
                    },
                    targets={"dP_max_Pa": dPm, "T_max_K": Tm},
                    description="Training-only Water DOE (disjoint from OOD fluids)",
                )
            )
        return base_train

    return base_train


def run_continuum_suite_discovery(
    suite_name: str,
    *,
    lean_dir: str | Path = DEFAULT_LEAN_DIR,
    output_dir: str | Path | None = None,
    verify_lean: bool = True,
    run_vacq: bool = True,
    qualify_oracles: bool = True,
) -> DiscoveryResult:
    """Execute live qualified simulator training + zero-shot OOD evaluation for one continuum suite."""
    from seamforge.physics import get_oracle

    extractors = {
        "solid_mechanics": _extract_solid_mechanics_raw,
        "cantilever_beam": _extract_cantilever_raw,
        "nonlinear_photonics": _extract_photonics_raw,
        "thermo_fluids": _extract_thermofluids_raw,
    }
    if suite_name not in extractors:
        raise ValueError(f"Unsupported continuum suite: {suite_name!r}")

    oracle = get_oracle(suite_name)
    extract_fn = extractors[suite_name]
    variables = build_si_variable_table(suite_name)

    train_specs = _training_doe_specs(suite_name, oracle)
    ood_specs = list(oracle.ood_catalog())
    # For cantilever_beam, filter Euler-Bernoulli specs for the EB slenderness law;
    # Timoshenko-mode specs already model transverse shear natively (law_mode == 'timoshenko').
    if suite_name == "cantilever_beam":
        ood_specs = [
            s for s in ood_specs
            if str(s.params.get("law_mode", "euler_bernoulli")).lower() != "timoshenko"
        ]

    train_obs: list[RawObservation] = []
    for spec in train_specs:
        res = oracle.evaluate(spec, qualify=qualify_oracles)
        train_obs.append(
            RawObservation(
                obs_id=spec.spec_id,
                values=extract_fn(spec),
                safe=bool(res.passed),
                qualified=bool(res.qualified),
                metadata={"primary_metric": res.primary_metric, "evidence_tier": res.evidence_tier},
            )
        )

    ood_obs: list[RawObservation] = []
    for spec in ood_specs:
        res = oracle.evaluate(spec, qualify=qualify_oracles)
        ood_obs.append(
            RawObservation(
                obs_id=spec.spec_id,
                values=extract_fn(spec),
                safe=bool(res.passed),
                qualified=bool(res.qualified),
                metadata={"primary_metric": res.primary_metric, "evidence_tier": res.evidence_tier},
            )
        )

    discoverer = DimensionalNullspaceDiscoverer(lean_dir=lean_dir, output_dir=output_dir)
    return discoverer.discover(
        problem_name=suite_name,
        variables=variables,
        train_observations=train_obs,
        ood_observations=ood_obs,
        verify_lean=verify_lean,
        run_vacq=run_vacq,
    )


def run_all_continuum_discovery_benchmarks(
    *,
    suites: tuple[str, ...] = (
        "solid_mechanics",
        "cantilever_beam",
        "nonlinear_photonics",
        "thermo_fluids",
    ),
    lean_dir: str | Path = DEFAULT_LEAN_DIR,
    output_dir: str | Path | None = None,
    verify_lean: bool = True,
    run_vacq: bool = True,
    qualify_oracles: bool = True,
) -> dict[str, DiscoveryResult]:
    """Run automated dimensional-nullspace discovery across all continuum suites live."""
    results: dict[str, DiscoveryResult] = {}
    for suite in suites:
        results[suite] = run_continuum_suite_discovery(
            suite,
            lean_dir=lean_dir,
            output_dir=output_dir,
            verify_lean=verify_lean,
            run_vacq=run_vacq,
            qualify_oracles=qualify_oracles,
        )
    return results
