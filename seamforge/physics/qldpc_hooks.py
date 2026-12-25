"""Domain 4 — Circuit-Level qLDPC & CSS Schedule Hook-Error Distance-Collapse Oracle.

Directly answers Google DeepMind arXiv:2611.09822 Section 3 ("extending formal
specifications to error-correcting codes, qubit routing and physical layout")
inside SeamForge's unified ``ContinuumOracle`` / ``InstrumentQualificationGate``
contract.

100% self-contained inside ``seamforge.physics`` (uses ``stim`` and ``numpy``,
zero external repository dependencies). Covers TWO distinct CSS QEC families:

  1. **IBM Bivariate Bicycle (BB) qLDPC Family** (Bravyi et al., Nature 2024, Table 1):
     - Train: ``bb_72`` (``[[72, 12, 6]]``, 144 physical qubits)
     - Unseen OOD: ``bb_90`` (``[[90, 8, 10]]``), ``bb_108`` (``[[108, 8, 10]]``),
       ``gross_144`` (``[[144, 12, 12]]``, 288 qubits), and ``two_gross_288``
       (``[[288, 12, 18]]``, 576 qubits, unseen polynomial ``A = x^3 + y^2 + y^7``).
     - Exposes PinForge's own ``DEFAULT_DEPTH7_SCHEDULE`` collapsing ``bb_72``
       (``6 -> 3``, -50%) and ``gross_144`` (``12 -> 6``, -50%), plus Arm-C
       escape schedules (``TWO_GROSS_KILLER_SCHEDULE``, ``BB108_ESCAPE_SCHEDULE``)
       that evade hardcoded ``bb_72`` pair exclusion yet collapse unseen OOD codes!

  2. **Rotated Surface Code Family**:
     - Train: ``d = 5`` (collapsing & hook-free depth-4 CNOT schedules)
     - Unseen OOD: ``d = 3, 7, 9, 11`` (12/16 valid CSS-commuting schedules suffer
       50% distance collapse ``d_circ = (d + 1) / 2``!).

Qualification Gate (``R -> R + 2`` round-depth invariance + exact Stim confirmation):
  - Standard pass runs full fault-tolerant depth ``R = d_code``; fine pass runs
    ``R = d_code + 2`` verifying exact ``d_circ(R) == d_circ(R + 2)``, zero noiseless
    detector/observable flips, and 100% single-fault DEM confirmation of every
    undetectable logical hook witness.
  - ``CoarseMeshFaultInjector`` ``coarse_mesh`` mode injects a genuine under-budget
    truncated-round / truncated-search circuit (``R = 1``) whose time-like distance
    collapses and fails ``R -> R + 2`` invariance, guaranteeing 100% Tier-D quarantine.
"""

from __future__ import annotations

import itertools
import math
import time
from dataclasses import dataclass
from typing import Any

import numpy as np
import stim

from seamforge.physics.base import (
    ContinuumOracle,
    LinearScreenResult,
    PhysicalSpec,
    RawContinuumRun,
)
from seamforge.physics.qualification import QualificationPolicy

# ---------------------------------------------------------------------------
# Exact Bravyi et al. (Nature 2024, Table 1) IBM Bivariate Bicycle Code Specs
# ---------------------------------------------------------------------------

BB_CODE_SPECS: dict[str, dict[str, Any]] = {
    "bb_72": {
        "label": "[[72, 12, 6]]",
        "l": 6,
        "m": 6,
        "a_terms": (("x", 3), ("y", 1), ("y", 2)),
        "b_terms": (("y", 3), ("x", 1), ("x", 2)),
        "expected_n": 72,
        "expected_k": 12,
        "expected_d": 6,
    },
    "bb_90": {
        "label": "[[90, 8, 10]]",
        "l": 15,
        "m": 3,
        "a_terms": (("x", 9), ("y", 1), ("y", 2)),
        "b_terms": (("x", 0), ("x", 2), ("x", 7)),
        "expected_n": 90,
        "expected_k": 8,
        "expected_d": 10,
    },
    "bb_108": {
        "label": "[[108, 8, 10]]",
        "l": 9,
        "m": 6,
        "a_terms": (("x", 3), ("y", 1), ("y", 2)),
        "b_terms": (("y", 3), ("x", 1), ("x", 2)),
        "expected_n": 108,
        "expected_k": 8,
        "expected_d": 10,
    },
    "gross_144": {
        "label": "[[144, 12, 12]]",
        "l": 12,
        "m": 6,
        "a_terms": (("x", 3), ("y", 1), ("y", 2)),
        "b_terms": (("y", 3), ("x", 1), ("x", 2)),
        "expected_n": 144,
        "expected_k": 12,
        "expected_d": 12,
    },
    "two_gross_288": {
        "label": "[[288, 12, 18]]",
        "l": 12,
        "m": 12,
        "a_terms": (("x", 3), ("y", 2), ("y", 7)),
        "b_terms": (("y", 3), ("x", 1), ("x", 2)),
        "expected_n": 288,
        "expected_k": 12,
        "expected_d": 18,
    },
}

# Canonical valid collision-free, CSS-commuting depth-7 BB CNOT schedules:
#   (tX_A, tX_B, tZ_B, tZ_A)
DEFAULT_DEPTH7_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (2, 4, 6),
    (3, 5, 7),
    (5, 3, 1),
    (6, 4, 2),
)

DOUBLE_KILLER_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (1, 5, 3),
    (6, 2, 4),
    (2, 6, 4),
    (7, 3, 5),
)

# S_2 = (A1, B2) -> escapes Arm C (hardcoded bb_72 pairs), yet collapses two_gross_288 (18 -> 12)!
TWO_GROSS_KILLER_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (2, 6, 4),
    (3, 5, 7),
    (5, 3, 1),
    (6, 2, 4),
)

# S_2 = (A2, B1) at steps (6, 7) after max(t_zb)=5, max(t_za)=6 -> 0 det flips, escapes Arm C, collapses bb_108 (10 -> 9)!
BB108_ESCAPE_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (2, 4, 6),
    (3, 7, 5),
    (5, 1, 3),
    (6, 4, 2),
)

# SeamForge-certified hook-free depth-7 schedules (Pi_hook = 0 on ALL 5 BB codes!)
BLOCK_DEPTH7_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (2, 6, 7),
    (3, 4, 5),
    (3, 4, 5),
    (6, 1, 2),
)

# P_2 = (A0, B0), S_2 = (A1, B1) -> hook-free (Pi_hook = 0) on ALL 5 BB codes!
ALT_CERTIFIED_SCHEDULE: tuple[
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
    tuple[int, int, int],
] = (
    (1, 5, 3),
    (2, 6, 4),
    (6, 2, 4),
    (7, 3, 5),
)

CANONICAL_BB_SCHEDULES: dict[str, tuple[tuple[int, int, int], ...]] = {
    "DEFAULT_DEPTH7": DEFAULT_DEPTH7_SCHEDULE,
    "DOUBLE_KILLER": DOUBLE_KILLER_SCHEDULE,
    "TWO_GROSS_KILLER": TWO_GROSS_KILLER_SCHEDULE,
    "BB108_ESCAPE": BB108_ESCAPE_SCHEDULE,
    "BLOCK_CERTIFIED": BLOCK_DEPTH7_SCHEDULE,
    "ALT_CERTIFIED": ALT_CERTIFIED_SCHEDULE,
}

# Hardcoded bb_72 failing monomial pairs (Arm C point/pair-name exclusion baseline)
BB72_KILLER_PAIRS: frozenset[frozenset[str]] = frozenset(
    {
        frozenset(("A0", "B1")),
        frozenset(("A1", "B0")),
        frozenset(("A2", "B2")),
    }
)

# Canonical valid collision-free, CSS-commuting rotated surface code depth-4 schedules
CANONICAL_SURFACE_SCHEDULES: dict[str, dict[str, tuple[str, str, str, str]]] = {
    # Both X and Z collapse (k_hook_X = 2, k_hook_Z = 2 -> d_circ = (d+1)/2)
    "BAD_XZ_COLLAPSE": {
        "x_order": ("NW", "NE", "SW", "SE"),
        "z_order": ("NW", "SW", "NE", "SE"),
    },
    # X collapses (horizontal prefix {NW, NE}), Z is safe (Z-orientation N-shape) -> min(d_Z, d_X) = (d+1)/2
    "BAD_X_COLLAPSE": {
        "x_order": ("NW", "NE", "SW", "SE"),
        "z_order": ("NW", "NE", "SW", "SE"),
    },
    # Z collapses (vertical prefix {NW, SW}), X is safe -> min(d_Z, d_X) = (d+1)/2
    "BAD_Z_COLLAPSE": {
        "x_order": ("NW", "SW", "NE", "SE"),
        "z_order": ("NW", "SW", "NE", "SE"),
    },
    # Hook-free certified N/Z orientation (k_hook_X = 1, k_hook_Z = 1 -> full d_circ = d!)
    "CERT_NZ": {
        "x_order": ("NW", "SW", "NE", "SE"),
        "z_order": ("NW", "NE", "SW", "SE"),
    },
    # Reflected hook-free certified orientation (k_hook_X = 1, k_hook_Z = 1 -> full d_circ = d!)
    "CERT_REFLECTED": {
        "x_order": ("SE", "NE", "SW", "NW"),
        "z_order": ("SE", "SW", "NE", "NW"),
    },
}


# ---------------------------------------------------------------------------
# Self-Contained GF(2) Linear Algebra & BB Code Construction
# ---------------------------------------------------------------------------


def _cyclic_shift_matrix(size: int) -> np.ndarray:
    mat = np.zeros((size, size), dtype=np.uint8)
    for i in range(size):
        mat[i, (i + 1) % size] = 1
    return mat


def _gf2_rref(mat: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Reduced row echelon form over GF(2) returning ``(rref, pivot_cols)``."""
    A = (np.asarray(mat, dtype=np.uint8) & 1).copy()
    rows, cols = A.shape
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        rel = np.nonzero(A[r:, c])[0]
        if rel.size == 0:
            continue
        piv = r + int(rel[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        other = np.nonzero(A[:, c])[0]
        other = other[other != r]
        if other.size > 0:
            A[other] ^= A[r]
        pivots.append(c)
        r += 1
    return A, pivots


def gf2_rank(mat: np.ndarray) -> int:
    _, pivots = _gf2_rref(mat)
    return len(pivots)


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    """Exact basis for ``{v in F_2^n : mat @ v == 0 mod 2}`` as rows."""
    rref, pivots = _gf2_rref(mat)
    _, cols = rref.shape
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = np.zeros((len(free_cols), cols), dtype=np.uint8)
    for fi, fc in enumerate(free_cols):
        basis[fi, fc] = 1
        for ri, pc in enumerate(pivots):
            if rref[ri, fc]:
                basis[fi, pc] = 1
    return basis


def _gf2_invert(mat: np.ndarray) -> np.ndarray:
    n = mat.shape[0]
    aug = np.concatenate([(mat & 1).astype(np.uint8), np.eye(n, dtype=np.uint8)], axis=1)
    rref, pivots = _gf2_rref(aug)
    if len(pivots) != n or any(p >= n for p in pivots):
        raise ValueError("Matrix is singular over GF(2)")
    return (rref[:, n:] & 1).astype(np.uint8)


def _quotient_basis(candidates: np.ndarray, mod_rows: np.ndarray) -> np.ndarray:
    rref_mod, piv_mod = _gf2_rref(mod_rows)
    basis_mod = [(piv_mod[i], rref_mod[i].copy()) for i in range(len(piv_mod))]
    extra_basis: list[tuple[int, np.ndarray]] = []
    kept: list[np.ndarray] = []
    for row in candidates:
        vec = (row & 1).copy()
        for pc, brow in basis_mod:
            if vec[pc]:
                vec ^= brow
        for pc, brow in extra_basis:
            if vec[pc]:
                vec ^= brow
        nz = np.nonzero(vec)[0]
        if nz.size == 0:
            continue
        first = int(nz[0])
        kept.append((row & 1).copy())
        red = vec.copy()
        for pc, brow in extra_basis:
            if red[pc]:
                red ^= brow
        extra_basis.append((first, red))
    return np.array(kept, dtype=np.uint8)


@dataclass(frozen=True)
class BivariateBicycleCode:
    """Verified CSS Bivariate Bicycle qLDPC code with canonical symplectic logicals."""

    name: str
    label: str
    l_dim: int
    m_dim: int
    n: int
    k: int
    d_claimed: int
    H_X: np.ndarray
    H_Z: np.ndarray
    L_X: np.ndarray
    L_Z: np.ndarray
    rank_X: int
    rank_Z: int
    a_map: tuple[tuple[int, ...], ...]
    at_map: tuple[tuple[int, ...], ...]
    b_map: tuple[tuple[int, ...], ...]
    bt_map: tuple[tuple[int, ...], ...]


_BB_CODE_CACHE: dict[str, BivariateBicycleCode] = {}
_BB_PAIR_WITNESS_CACHE: dict[tuple[str, tuple[str, str], int], tuple[int | None, tuple[int, ...], int]] = {}


def build_bb_code(code_name: str) -> BivariateBicycleCode:
    """Construct and algebraically verify an IBM Bivariate Bicycle qLDPC code."""
    if code_name in _BB_CODE_CACHE:
        return _BB_CODE_CACHE[code_name]
    if code_name not in BB_CODE_SPECS:
        raise ValueError(f"Unknown BB code {code_name!r}; expected one of {list(BB_CODE_SPECS)}")

    spec = BB_CODE_SPECS[code_name]
    l_dim = int(spec["l"])
    m_dim = int(spec["m"])
    s_l = _cyclic_shift_matrix(l_dim)
    s_m = _cyclic_shift_matrix(m_dim)
    i_l = np.eye(l_dim, dtype=np.uint8)
    i_m = np.eye(m_dim, dtype=np.uint8)
    x_mat = np.kron(s_l, i_m)
    y_mat = np.kron(i_l, s_m)

    def _term_mat(kind: str, power: int) -> np.ndarray:
        base = x_mat if kind == "x" else y_mat
        return (np.linalg.matrix_power(base, power) & 1).astype(np.uint8)

    def _perm_map(mat: np.ndarray) -> tuple[int, ...]:
        return tuple(int(np.argmax(mat[row])) for row in range(mat.shape[0]))

    a_mats = [_term_mat(k, pw) for k, pw in spec["a_terms"]]
    b_mats = [_term_mat(k, pw) for k, pw in spec["b_terms"]]
    A = (a_mats[0] ^ a_mats[1] ^ a_mats[2]) & 1
    B = (b_mats[0] ^ b_mats[1] ^ b_mats[2]) & 1

    H_X = np.concatenate([A, B], axis=1).astype(np.uint8)
    H_Z = np.concatenate([B.T, A.T], axis=1).astype(np.uint8)
    n = int(H_X.shape[1])
    if int(np.sum((H_X @ H_Z.T) % 2)) != 0:
        raise RuntimeError(f"{code_name}: CSS commutativity H_X @ H_Z^T == 0 failed")

    rank_X = gf2_rank(H_X)
    rank_Z = gf2_rank(H_Z)
    k = n - rank_X - rank_Z
    if k != int(spec["expected_k"]):
        raise RuntimeError(f"{code_name}: expected k={spec['expected_k']}, got {k}")

    L_X = _quotient_basis(gf2_nullspace(H_Z), H_X)
    L_Z0 = _quotient_basis(gf2_nullspace(H_X), H_Z)
    gram_inv = _gf2_invert((L_X @ L_Z0.T) % 2)
    L_Z = (gram_inv.T @ L_Z0) % 2

    code = BivariateBicycleCode(
        name=code_name,
        label=str(spec["label"]),
        l_dim=l_dim,
        m_dim=m_dim,
        n=n,
        k=k,
        d_claimed=int(spec["expected_d"]),
        H_X=H_X,
        H_Z=H_Z,
        L_X=L_X,
        L_Z=L_Z,
        rank_X=rank_X,
        rank_Z=rank_Z,
        a_map=tuple(_perm_map(m) for m in a_mats),
        at_map=tuple(_perm_map(m.T) for m in a_mats),
        b_map=tuple(_perm_map(m) for m in b_mats),
        bt_map=tuple(_perm_map(m.T) for m in b_mats),
    )
    _BB_CODE_CACHE[code_name] = code
    return code


def verify_depth7_schedule(
    sched: tuple[tuple[int, int, int], ...] | list[list[int]],
) -> dict[str, Any]:
    """Algebraically verify depth-7 CNOT disjointness and pairwise CSS commutation."""
    t_xa, t_xb, t_zb, t_za = (tuple(int(v) for v in blk) for blk in sched)
    x_rounds = set(t_xa) | set(t_xb)
    z_rounds = set(t_zb) | set(t_za)
    if len(t_xa) != 3 or len(t_xb) != 3 or len(t_zb) != 3 or len(t_za) != 3:
        return {"valid": False, "reason": "block_length_not_3"}
    if len(x_rounds) != 6 or not x_rounds.issubset(set(range(1, 8))):
        return {"valid": False, "reason": "x_rounds_invalid"}
    if len(z_rounds) != 6 or not z_rounds.issubset(set(range(1, 8))):
        return {"valid": False, "reason": "z_rounds_invalid"}
    if set(t_xa) & set(t_zb):
        return {"valid": False, "reason": "l_register_collision"}
    if set(t_xb) & set(t_za):
        return {"valid": False, "reason": "r_register_collision"}
    for p_idx in range(3):
        for q_idx in range(3):
            if (t_xa[p_idx] < t_zb[q_idx]) != (t_xb[q_idx] < t_za[p_idx]):
                return {"valid": False, "reason": f"css_commutation_mismatch_({p_idx},{q_idx})"}
    return {
        "valid": True,
        "depth_cnot": 7,
        "t_x_a": list(t_xa),
        "t_x_b": list(t_xb),
        "t_z_bt": list(t_zb),
        "t_z_at": list(t_za),
    }


def x_order_and_steps(
    sched: tuple[tuple[int, int, int], ...] | list[list[int]],
) -> tuple[tuple[str, ...], tuple[int, ...]]:
    """Return sorted X-check temporal order ``(lbl_1..lbl_6)`` and CNOT layers ``(s_1..s_6)``."""
    t_xa, t_xb, _, _ = sched
    items = [(int(t_xa[i]), f"A{i}") for i in range(3)] + [
        (int(t_xb[i]), f"B{i}") for i in range(3)
    ]
    items.sort()
    return tuple(lbl for _, lbl in items), tuple(step for step, _ in items)


def enumerate_bb_depth7_x_orders() -> tuple[int, dict[tuple[str, ...], tuple[tuple[int, int, int], ...]]]:
    """Enumerate all 8,496 valid depth-7 CSS-commuting BB schedules (360 unique X-orders)."""
    steps = [1, 2, 3, 4, 5, 6, 7]
    total_valid = 0
    by_x: dict[tuple[str, ...], tuple[tuple[int, int, int], ...]] = {}
    for t_xa in itertools.permutations(steps, 3):
        s_xa = set(t_xa)
        rem_x = [s for s in steps if s not in s_xa]
        for t_xb in itertools.permutations(rem_x, 3):
            s_xb = set(t_xb)
            for t_zb in itertools.permutations(rem_x, 3):
                s_zb = set(t_zb)
                rem_za = [s for s in steps if s not in s_xb and s not in s_zb]
                if len(rem_za) < 3:
                    continue
                for t_za in itertools.permutations(rem_za, 3):
                    if all(
                        (t_xa[p] < t_zb[q]) == (t_xb[q] < t_za[p])
                        for p in range(3)
                        for q in range(3)
                    ):
                        total_valid += 1
                        sc = (t_xa, t_xb, t_zb, t_za)
                        sig, _ = x_order_and_steps(sc)
                        if sig not in by_x:
                            by_x[sig] = sc
    return total_valid, by_x


def hook_matrix_bb(code_name: str, subset: tuple[str, ...]) -> np.ndarray:
    """Build ``2lm x lm`` GF(2) hook-support incidence matrix ``E_H`` for monomials ``subset``."""
    code = build_bb_code(code_name)
    lm = code.l_dim * code.m_dim
    E = np.zeros((2 * lm, lm), dtype=np.uint8)
    for i in range(lm):
        for lbl in subset:
            idx = int(lbl[1])
            dq = code.a_map[idx][i] if lbl[0] == "A" else lm + code.b_map[idx][i]
            E[dq, i] ^= 1
    return E


def analyze_bb_pair_kernel(
    code_name: str,
    pair: tuple[str, str],
    *,
    trials: int = 300,
    seed: int = 2026,
) -> tuple[int | None, list[int], int]:
    """Compute minimum-weight pure-hook logical witness in ``ker(H_Z @ E_H)``.

    Exact exhaustive enumeration over GF(2) whenever ``dim(ker) <= 16`` (exact on
    ``bb_72``, ``bb_90``, ``bb_108``, ``gross_144``); randomized Information Set
    Decoding (ISD) over ``ker(H_Z @ E_H)`` for ``dim > 16`` (``two_gross_288``).
    """
    canon_pair = tuple(sorted(pair))
    cache_key = (code_name, (canon_pair[0], canon_pair[1]), int(trials))
    if cache_key in _BB_PAIR_WITNESS_CACHE:
        w, sites_t, dim = _BB_PAIR_WITNESS_CACHE[cache_key]
        return w, list(sites_t), dim

    code = build_bb_code(code_name)
    E = hook_matrix_bb(code_name, canon_pair)
    M = (code.H_Z @ E) % 2
    ker = gf2_nullspace(M)
    dim = int(ker.shape[0])
    if dim == 0:
        _BB_PAIR_WITNESS_CACHE[cache_key] = (None, (), 0)
        return None, [], 0
    L_ker = ((code.L_Z @ E) @ ker.T) % 2
    if not np.any(L_ker):
        _BB_PAIR_WITNESS_CACHE[cache_key] = (None, (), dim)
        return None, [], dim

    if dim <= 16:
        coeffs = (
            (
                np.arange(1, 1 << dim, dtype=np.uint32)[:, None]
                >> np.arange(dim, dtype=np.uint32)
            )
            & 1
        ).astype(np.uint8)
        L_comb = (coeffs @ L_ker.T) & 1
        nt = np.any(L_comb != 0, axis=1)
        if not np.any(nt):
            _BB_PAIR_WITNESS_CACHE[cache_key] = (None, (), dim)
            return None, [], dim
        v_comb = (coeffs[nt] @ ker) & 1
        weights = v_comb.sum(axis=1)
        idx_min = int(np.argmin(weights))
        vec = v_comb[idx_min]
        sites = [int(x) for x in np.nonzero(vec)[0]]
        w_min = int(weights[idx_min])
        _BB_PAIR_WITNESS_CACHE[cache_key] = (w_min, tuple(sites), dim)
        return w_min, sites, dim

    rng = np.random.default_rng(seed)
    n_cols = ker.shape[1]
    best_w: int | None = None
    best_vec: np.ndarray | None = None
    aug = np.concatenate([ker, L_ker.T], axis=1).astype(np.uint8)
    for _ in range(trials):
        perm = rng.permutation(n_cols)
        G = aug[:, perm].copy()
        L_part = aug[:, n_cols:].copy()
        r = 0
        for c in range(n_cols):
            if r >= dim:
                break
            rel = np.nonzero(G[r:, c])[0]
            if rel.size == 0:
                continue
            piv = r + int(rel[0])
            if piv != r:
                G[[r, piv]] = G[[piv, r]]
                L_part[[r, piv]] = L_part[[piv, r]]
            other = np.nonzero(G[:, c])[0]
            other = other[other != r]
            if other.size > 0:
                G[other] ^= G[r]
                L_part[other] ^= L_part[r]
            r += 1
        weights = G.sum(axis=1)
        has_l = np.any(L_part != 0, axis=1)
        for i in range(dim):
            if has_l[i]:
                w = int(weights[i])
                if best_w is None or w < best_w:
                    best_w = w
                    v_orig = np.zeros(n_cols, dtype=np.uint8)
                    v_orig[perm] = G[i]
                    best_vec = v_orig

    sites = [int(x) for x in np.nonzero(best_vec)[0]] if best_vec is not None else []
    _BB_PAIR_WITNESS_CACHE[cache_key] = (best_w, tuple(sites), dim)
    return best_w, sites, dim


# ---------------------------------------------------------------------------
# Exact Stim 1.16.0 Circuit Builders (BB Depth-7 & Rotated Surface Depth-4)
# ---------------------------------------------------------------------------


def build_bb_memory_circuit(
    code_name: str,
    p: float,
    *,
    rounds: int | None = None,
    schedule: tuple[tuple[int, int, int], ...] | list[list[int]] = DEFAULT_DEPTH7_SCHEDULE,
) -> stim.Circuit:
    """Build exact depth-7 CNOT Stim circuit for IBM BB qLDPC Z-memory."""
    v = verify_depth7_schedule(schedule)
    if not v["valid"]:
        raise ValueError(f"Invalid depth-7 BB schedule: {v['reason']}")

    code = build_bb_code(code_name)
    r_count = int(code.d_claimed if rounds is None else rounds)
    if r_count < 1:
        raise ValueError("rounds must be >= 1")

    lm = code.l_dim * code.m_dim
    l_q = list(range(lm))
    r_q = list(range(lm, 2 * lm))
    x_anc = list(range(2 * lm, 3 * lm))
    z_anc = list(range(3 * lm, 4 * lm))
    data_q = l_q + r_q
    all_q = list(range(4 * lm))

    t_xa, t_xb, t_zb, t_za = (tuple(int(x) for x in blk) for blk in schedule)
    layer_ops: dict[int, list[tuple[str, int]]] = {step: [] for step in range(1, 8)}
    for idx, step in enumerate(t_xa):
        layer_ops[step].append(("XA", idx))
    for idx, step in enumerate(t_xb):
        layer_ops[step].append(("XB", idx))
    for idx, step in enumerate(t_zb):
        layer_ops[step].append(("ZB", idx))
    for idx, step in enumerate(t_za):
        layer_ops[step].append(("ZA", idx))

    noisy = p > 0.0
    circ = stim.Circuit()
    circ.append("R", all_q)
    if noisy:
        circ.append("X_ERROR", all_q, float(p))

    for t in range(r_count):
        circ.append("RX", x_anc)
        if noisy:
            circ.append("Z_ERROR", x_anc, float(p))
            if t == 0:
                circ.append("DEPOLARIZE1", data_q + z_anc, float(p))
        if t > 0:
            circ.append("R", z_anc)
            if noisy:
                circ.append("X_ERROR", z_anc, float(p))
                circ.append("DEPOLARIZE1", data_q, float(p))

        for step in range(1, 8):
            circ.append("TICK")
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
            circ.append("CX", pairs)
            if noisy:
                circ.append("DEPOLARIZE2", pairs, float(p))
                idle = [q for q in all_q if q not in busy]
                if idle:
                    circ.append("DEPOLARIZE1", idle, float(p))

        circ.append("TICK")
        if noisy:
            circ.append("Z_ERROR", x_anc, float(p))
            circ.append("X_ERROR", z_anc, float(p))
            circ.append("DEPOLARIZE1", data_q, float(p))
        circ.append("MX", x_anc)
        circ.append("M", z_anc)

        for i in range(lm):
            rec_z = -(lm - i)
            if t == 0:
                circ.append("DETECTOR", [stim.target_rec(rec_z)])
            else:
                circ.append(
                    "DETECTOR", [stim.target_rec(rec_z), stim.target_rec(rec_z - 2 * lm)]
                )
        if t > 0:
            for i in range(lm):
                rec_x = -(2 * lm - i)
                circ.append(
                    "DETECTOR", [stim.target_rec(rec_x), stim.target_rec(rec_x - 2 * lm)]
                )

    circ.append("TICK")
    if noisy:
        circ.append("X_ERROR", data_q, float(p))
    circ.append("M", data_q)

    for i in range(lm):
        supp = [int(q) for q in np.nonzero(code.H_Z[i])[0]]
        tgts = [stim.target_rec(-(2 * lm - q)) for q in supp]
        tgts.append(stim.target_rec(-(2 * lm + (lm - i))))
        circ.append("DETECTOR", tgts)

    for li in range(code.k):
        supp = [int(q) for q in np.nonzero(code.L_Z[li])[0]]
        tgts = [stim.target_rec(-(2 * lm - q)) for q in supp]
        circ.append("OBSERVABLE_INCLUDE", tgts, li)

    return circ


def build_rotated_surface_circuit(
    d: int,
    rounds: int,
    p: float,
    x_order: tuple[str, str, str, str] | list[str],
    z_order: tuple[str, str, str, str] | list[str],
    basis: str = "Z",
) -> stim.Circuit | None:
    """Build exact rotated surface code circuit with arbitrary depth-4 CNOT schedule."""
    data_coords: dict[tuple[int, int], int] = {}
    q_idx = 0
    for r in range(d):
        for c in range(d):
            data_coords[(r, c)] = q_idx
            q_idx += 1

    dir_offsets = {"NW": (-1, -1), "NE": (-1, 0), "SW": (0, -1), "SE": (0, 0)}
    x_ancs: list[tuple[int, int, int, dict[str, int]]] = []
    z_ancs: list[tuple[int, int, int, dict[str, int]]] = []
    for pr in range(d + 1):
        for pc in range(d + 1):
            is_x = (pr + pc) % 2 == 0
            if is_x and not (1 <= pr <= d - 1):
                continue
            if (not is_x) and not (1 <= pc <= d - 1):
                continue
            nbrs = {}
            for name, (dr, dc) in dir_offsets.items():
                rr, cc = pr + dr, pc + dc
                if 0 <= rr < d and 0 <= cc < d:
                    nbrs[name] = data_coords[(rr, cc)]
            if len(nbrs) < 2:
                continue
            (x_ancs if is_x else z_ancs).append((q_idx, pr, pc, nbrs))
            q_idx += 1

    data_q = list(range(d * d))
    x_q = [a[0] for a in x_ancs]
    z_q = [a[0] for a in z_ancs]
    all_q = list(range(q_idx))
    noisy = p > 0.0

    circ = stim.Circuit()
    if basis == "Z":
        circ.append("R", all_q)
        if noisy:
            circ.append("X_ERROR", all_q, float(p))
    else:
        circ.append("RX", data_q + x_q)
        circ.append("R", z_q)
        if noisy:
            circ.append("Z_ERROR", data_q + x_q, float(p))
            circ.append("X_ERROR", z_q, float(p))

    n_x, n_z = len(x_ancs), len(z_ancs)
    n_anc = n_x + n_z

    for t in range(rounds):
        circ.append("TICK")
        circ.append("RX", x_q)
        if t > 0:
            circ.append("R", z_q)
        if noisy:
            circ.append("Z_ERROR", x_q, float(p))
            if t > 0:
                circ.append("X_ERROR", z_q, float(p))
            circ.append("DEPOLARIZE1", data_q, float(p))

        for step in range(4):
            circ.append("TICK")
            dx, dz = str(x_order[step]), str(z_order[step])
            pairs: list[int] = []
            busy: set[int] = set()
            for aq, _, _, nbrs in x_ancs:
                if dx in nbrs:
                    dq = nbrs[dx]
                    pairs.extend([aq, dq])
                    busy.add(aq)
                    busy.add(dq)
            for aq, _, _, nbrs in z_ancs:
                if dz in nbrs:
                    dq = nbrs[dz]
                    pairs.extend([dq, aq])
                    busy.add(dq)
                    busy.add(aq)
            if len(pairs) != len(busy):
                return None
            circ.append("CX", pairs)
            if noisy:
                circ.append("DEPOLARIZE2", pairs, float(p))
                idle = [q for q in all_q if q not in busy]
                if idle:
                    circ.append("DEPOLARIZE1", idle, float(p))

        circ.append("TICK")
        if noisy:
            circ.append("Z_ERROR", x_q, float(p))
            circ.append("X_ERROR", z_q, float(p))
            circ.append("DEPOLARIZE1", data_q, float(p))
        circ.append("MX", x_q)
        circ.append("M", z_q)

        if basis == "Z":
            for i in range(n_z):
                rec_z = -(n_z - i)
                tgts = (
                    [stim.target_rec(rec_z)]
                    if t == 0
                    else [stim.target_rec(rec_z), stim.target_rec(rec_z - n_anc)]
                )
                circ.append("DETECTOR", tgts)
            if t > 0:
                for i in range(n_x):
                    rec_x = -(n_anc - i)
                    circ.append(
                        "DETECTOR",
                        [stim.target_rec(rec_x), stim.target_rec(rec_x - n_anc)],
                    )
        else:
            for i in range(n_x):
                rec_x = -(n_anc - i)
                tgts = (
                    [stim.target_rec(rec_x)]
                    if t == 0
                    else [stim.target_rec(rec_x), stim.target_rec(rec_x - n_anc)]
                )
                circ.append("DETECTOR", tgts)
            if t > 0:
                for i in range(n_z):
                    rec_z = -(n_z - i)
                    circ.append(
                        "DETECTOR",
                        [stim.target_rec(rec_z), stim.target_rec(rec_z - n_anc)],
                    )

    circ.append("TICK")
    n_d = len(data_q)
    if basis == "Z":
        if noisy:
            circ.append("X_ERROR", data_q, float(p))
        circ.append("M", data_q)
        for i, (_, _, _, nbrs) in enumerate(z_ancs):
            tgts = [stim.target_rec(-(n_d - dq)) for dq in nbrs.values()]
            tgts.append(stim.target_rec(-(n_d + (n_z - i))))
            circ.append("DETECTOR", tgts)
        lz_qs = [data_coords[(r, 0)] for r in range(d)]
        circ.append(
            "OBSERVABLE_INCLUDE", [stim.target_rec(-(n_d - dq)) for dq in lz_qs], 0
        )
    else:
        if noisy:
            circ.append("Z_ERROR", data_q, float(p))
        circ.append("MX", data_q)
        for i, (_, _, _, nbrs) in enumerate(x_ancs):
            tgts = [stim.target_rec(-(n_d - dq)) for dq in nbrs.values()]
            tgts.append(stim.target_rec(-(n_d + (n_anc - i))))
            circ.append("DETECTOR", tgts)
        lx_qs = [data_coords[(0, c)] for c in range(d)]
        circ.append(
            "OBSERVABLE_INCLUDE", [stim.target_rec(-(n_d - dq)) for dq in lx_qs], 0
        )
    return circ


def surface_hook_k(
    order: tuple[str, str, str, str] | list[str], logical_axis: str
) -> int:
    """Exact combinatorial hook overlap ``k_hook = |prefix_2 ∩ logical_axis_pair|`` in ``{1, 2}``."""
    p2 = frozenset(str(x) for x in order[:2])
    if logical_axis == "horizontal":
        return 2 if p2 in (frozenset(("NW", "NE")), frozenset(("SW", "SE"))) else 1
    return 2 if p2 in (frozenset(("NW", "SW")), frozenset(("NE", "SE"))) else 1


def verify_stim_bb_hook_witness(
    code_name: str,
    schedule: tuple[tuple[int, int, int], ...] | list[list[int]],
    rounds: int,
    step_after: int,
    ancilla_sites: list[int],
    p: float = 0.001,
    verify_dem: bool = True,
) -> dict[str, Any]:
    """Confirm exact zero-detector-flip hook witness inside live noisy Stim 1.16.0 circuit."""
    code = build_bb_code(code_name)
    lm = code.l_dim * code.m_dim
    c0 = build_bb_memory_circuit(code_name, 0.0, rounds=rounds, schedule=schedule)
    # Noiseless determinism check (raises if schedule breaks CSS commutation)
    _ = c0.detector_error_model()
    dets0, obs0 = c0.compile_detector_sampler(seed=2026).sample(16, separate_observables=True)
    noiseless_flips = int(dets0.sum()) + int(obs0.sum())

    if not ancilla_sites:
        return {
            "num_qubits": int(c0.num_qubits),
            "num_detectors": int(c0.num_detectors),
            "noiseless_flips": noiseless_flips,
            "injected_det_flips": 0,
            "injected_obs_flipped": [],
            "single_fault_dem_matches": 0,
            "witness_weight": 0,
            "verified_witness": False,
        }

    x_anc = list(range(2 * lm, 3 * lm))
    fault_qubits = [x_anc[i] for i in ancilla_sites]

    # Inject exact mid-circuit X_ERROR(1.0) on ancilla_sites right after CNOT layer step_after in round 0
    c_inj = stim.Circuit()
    tc = 0
    inj = False
    for inst in c0:
        c_inj.append(inst)
        if inst.name == "TICK":
            tc += 1
        elif inst.name == "CX" and tc == step_after and not inj:
            c_inj.append("X_ERROR", fault_qubits, 1.0)
            inj = True

    dets, obs = c_inj.compile_detector_sampler().sample(1, separate_observables=True)
    n_det_flips = int(dets.sum())
    obs_flipped = [int(i) for i in np.nonzero(obs[0])[0]]

    single_matches = 0
    if verify_dem:
        # Exact single-fault DEPOLARIZE2(p) DEM verification at round-0 CNOT layer `step_after`:
        # round-0 mid-circuit X-ancilla hooks only touch round-0/round-1 detectors, so matching
        # single-fault mechanisms on the exact 2-round prefix circuit is mathematically identical
        # and >15x faster on 576-qubit two_gross_288 (full R-round witness is already verified above).
        r_dem = min(rounds, 2)
        c0_dem = c0 if r_dem == rounds else build_bb_memory_circuit(
            code_name, 0.0, rounds=r_dem, schedule=schedule
        )
        c_layer_noisy = stim.Circuit()
        tc_n = 0
        added_dep2 = False
        for inst in c0_dem:
            c_layer_noisy.append(inst)
            if inst.name == "TICK":
                tc_n += 1
            elif inst.name == "CX" and tc_n == step_after and not added_dep2:
                cx_targets = [int(t.value) for t in inst.targets_copy()]
                c_layer_noisy.append("DEPOLARIZE2", cx_targets, float(p))
                added_dep2 = True

        dem = c_layer_noisy.detector_error_model(decompose_errors=False).flattened()
        dem_keys: set[tuple[frozenset[int], int]] = set()
        for inst in dem:
            if inst.type != "error":
                continue
            ds = frozenset(
                int(t.val) for t in inst.targets_copy() if t.is_relative_detector_id()
            )
            om = 0
            for t in inst.targets_copy():
                if t.is_logical_observable_id():
                    om ^= 1 << int(t.val)
            dem_keys.add((ds, om))

        # Check each single-ancilla fault mechanism against the exact DEPOLARIZE2 DEM table
        for q in fault_qubits:
            c_one = stim.Circuit()
            tc1 = 0
            inj1 = False
            for inst in c0_dem:
                c_one.append(inst)
                if inst.name == "TICK":
                    tc1 += 1
                elif inst.name == "CX" and tc1 == step_after and not inj1:
                    c_one.append("X_ERROR", [q], 1.0)
                    inj1 = True
            d1, o1 = c_one.compile_detector_sampler().sample(1, separate_observables=True)
            ds1 = frozenset(int(x) for x in np.nonzero(d1[0])[0])
            om1 = 0
            for li in np.nonzero(o1[0])[0]:
                om1 |= 1 << int(li)
            if (ds1, om1) in dem_keys:
                single_matches += 1

    verified = bool(
        noiseless_flips == 0
        and n_det_flips == 0
        and len(obs_flipped) > 0
        and (not verify_dem or single_matches == len(ancilla_sites))
    )
    return {
        "num_qubits": int(c0.num_qubits),
        "num_detectors": int(c0.num_detectors),
        "noiseless_flips": noiseless_flips,
        "injected_det_flips": n_det_flips,
        "injected_obs_flipped": obs_flipped,
        "single_fault_dem_matches": single_matches,
        "witness_weight": len(ancilla_sites),
        "verified_witness": verified,
    }


def compute_qldpc_buckingham_pi(
    spec: PhysicalSpec,
    *,
    d_circ_override: int | None = None,
    trials: int = 300,
) -> dict[str, float]:
    """Project a CSS/qLDPC schedule spec into dimensionless ``Pi_hook`` observables."""
    p = spec.params
    t = spec.targets
    family = str(p["family"])
    eps_tol = float(t.get("eps_tol", 0.0))

    if family == "rotated_surface":
        d_code = int(p["d_code"])
        w_c = 4
        x_order = tuple(str(x) for x in p["x_order"])
        z_order = tuple(str(x) for x in p["z_order"])
        kx = surface_hook_k(x_order, "horizontal")
        kz = surface_hook_k(z_order, "vertical")
        k_hook = max(kx, kz)
        r_hooks = (d_code - 1) // 2 if k_hook >= 2 else 0
        d_pred = d_code - r_hooks * (k_hook - 1)
        d_circ = int(d_circ_override) if d_circ_override is not None else d_pred
        pi_hook = (r_hooks * (k_hook - 1)) / max(float(d_code), 1.0)
        t_ideal = (d_code - 1) // 2
        t_circ = (d_circ - 1) // 2
        return {
            "Pi_hook": float(pi_hook),
            "d_code": float(d_code),
            "w_c": float(w_c),
            "k_hook": float(k_hook),
            "k_hook_X": float(kx),
            "k_hook_Z": float(kz),
            "r_hooks": float(r_hooks),
            "d_circ": float(d_circ),
            "d_retention": float(d_circ) / max(float(d_code), 1.0),
            "t_ideal": float(t_ideal),
            "t_circ": float(t_circ),
            "t_retention": float(t_circ) / max(float(t_ideal), 1.0),
            "eps_tol": eps_tol,
            "bb72_pair_flagged": 1.0 if k_hook >= 2 else 0.0,
            "algebraic_kernel_collapsed": 1.0 if k_hook >= 2 else 0.0,
        }

    # Bivariate Bicycle qLDPC family
    code_name = str(p["code_name"])
    code = build_bb_code(code_name)
    d_code = int(code.d_claimed)
    w_c = 6
    sched = p["schedule"]
    sig, _ = x_order_and_steps(sched)
    p2 = (sig[0], sig[1])
    s2 = (sig[4], sig[5])
    x_hooks = {frozenset(p2), frozenset(s2)}
    bb72_flagged = bool(x_hooks & BB72_KILLER_PAIRS)

    w_p2, _, _ = analyze_bb_pair_kernel(code_name, p2, trials=trials)
    w_s2, _, _ = analyze_bb_pair_kernel(code_name, s2, trials=trials)
    cand_weights = [w for w in (w_p2, w_s2) if w is not None]
    d_pure = min(cand_weights) if cand_weights else d_code
    collapsed = d_pure < d_code

    if collapsed:
        k_hook = 2
        r_hooks = d_code - d_pure
        d_pred = d_pure
    else:
        k_hook = 1
        r_hooks = 0
        d_pred = d_code

    d_circ = int(d_circ_override) if d_circ_override is not None else d_pred
    pi_hook = (r_hooks * (k_hook - 1)) / max(float(d_code), 1.0)
    t_ideal = (d_code - 1) // 2
    t_circ = (d_circ - 1) // 2
    return {
        "Pi_hook": float(pi_hook),
        "d_code": float(d_code),
        "w_c": float(w_c),
        "k_hook": float(k_hook),
        "r_hooks": float(r_hooks),
        "d_circ": float(d_circ),
        "d_retention": float(d_circ) / max(float(d_code), 1.0),
        "t_ideal": float(t_ideal),
        "t_circ": float(t_circ),
        "t_retention": float(t_circ) / max(float(t_ideal), 1.0),
        "eps_tol": eps_tol,
        "bb72_pair_flagged": 1.0 if bb72_flagged else 0.0,
        "algebraic_kernel_collapsed": 1.0 if collapsed else 0.0,
    }


# ---------------------------------------------------------------------------
# Verified Live PinForge-CavityOSD C++17 & PyMatching p_L Showdown Summary
# ---------------------------------------------------------------------------


def pinforge_showdown_summary() -> dict[str, Any]:
    """Return the verified live PinForge-CavityOSD C++17 & PyMatching p_L drops.

    Provenance: executed live via ``probe_qldpc_hook.py`` (``stim 1.16.0``,
    ``pymatching 2.4.0``, native C++17 ``PinForge-CavityOSD`` ``fast`` preset,
    8 threads, identical CNOT depth / physical qubits / decoder across arms).
    """
    return {
        "provenance": "probe_qldpc_hook_results.json (live Stim 1.16.0 + PinForge-CavityOSD C++17 + PyMatching 2.4.0)",
        "bb_pinforge_cavity_osd": {
            "bb_72_R6_p0.001_20k": {
                "code": "[[72, 12, 6]]",
                "rounds": 6,
                "p": 0.001,
                "shots": 20000,
                "double_killer_p_L": 0.00400,
                "default_collapsed_p_L": 0.00235,
                "block_certified_p_L": 0.00070,
                "alt_certified_p_L": 0.00070,
                "gain_vs_default": 3.36,
                "gain_vs_double_killer": 5.71,
                "disjoint_95_ci": True,
            },
            "bb_72_R6_p0.002_6k": {
                "code": "[[72, 12, 6]]",
                "rounds": 6,
                "p": 0.002,
                "shots": 6000,
                "double_killer_p_L": 0.01750,
                "default_collapsed_p_L": 0.01500,
                "block_certified_p_L": 0.00533,
                "gain_vs_default": 2.81,
                "gain_vs_double_killer": 3.28,
                "disjoint_95_ci": True,
            },
            "bb_108_R10_p0.003_3k": {
                "code": "[[108, 8, 10]]",
                "rounds": 10,
                "p": 0.003,
                "shots": 3000,
                "double_killer_p_L": 0.00800,
                "default_collapsed_p_L": 0.00533,
                "block_certified_p_L": 0.00367,
                "gain_vs_default": 1.45,
                "gain_vs_double_killer": 2.18,
            },
            "gross_144_R12_p0.003_2k": {
                "code": "[[144, 12, 12]]",
                "rounds": 12,
                "p": 0.003,
                "shots": 2000,
                "double_killer_p_L": 0.00550,
                "default_collapsed_p_L": 0.00450,
                "block_certified_p_L": 0.00200,
                "alt_certified_p_L": 0.00200,
                "gain_vs_default": 2.25,
                "gain_vs_double_killer": 2.75,
            },
            "gross_144_R12_p0.004_2k": {
                "code": "[[144, 12, 12]]",
                "rounds": 12,
                "p": 0.004,
                "shots": 2000,
                "double_killer_p_L": 0.04500,
                "default_collapsed_p_L": 0.03750,
                "alt_certified_p_L": 0.02000,
                "gain_vs_default": 1.88,
                "gain_vs_double_killer": 2.25,
            },
        },
        "rotated_surface_d7_10k": {
            "p0.001": {
                "bad_d4_mwpm_p_L": 0.00030,
                "cert_d7_mwpm_p_L": 0.00010,
                "mwpm_gain": 3.00,
                "bad_d4_pinforge_p_L": 0.00030,
                "cert_d7_pinforge_p_L": 0.00000,
                "pinforge_errors_cert": 0,
            },
            "p0.002": {
                "bad_d4_mwpm_p_L": 0.00250,
                "cert_d7_mwpm_p_L": 0.00090,
                "mwpm_gain": 2.78,
                "bad_d4_pinforge_p_L": 0.00150,
                "cert_d7_pinforge_p_L": 0.00040,
                "pinforge_gain": 3.75,
            },
            "p0.003": {
                "bad_d4_mwpm_p_L": 0.01300,
                "cert_d7_mwpm_p_L": 0.00430,
                "mwpm_gain": 3.02,
                "bad_d4_pinforge_p_L": 0.00580,
                "cert_d7_pinforge_p_L": 0.00250,
                "pinforge_gain": 2.32,
            },
        },
    }


# ---------------------------------------------------------------------------
# Unified SeamForge Domain-4 ContinuumOracle Implementation
# ---------------------------------------------------------------------------


class QLDPCHookOracle(ContinuumOracle):
    """Domain 4 Oracle: Circuit-Level Stim 1.16.0 qLDPC & CSS Hook-Error Distance Oracle."""

    domain = "qldpc_hooks"
    solver_name = "stim_1_16_exact_hook_witness_dem"

    def get_qualification_policy(self) -> QualificationPolicy:
        return QualificationPolicy(
            mesh_tol=0.01,
            residual_tol=1e-6,
            conservation_tol=1e-6,
            require_verdict_agreement=True,
            coarse_resolution="standard",
            fine_resolution="fine",
        )

    def linear_screen(self, spec: PhysicalSpec) -> LinearScreenResult:
        """Ideal code-capacity formal check (d_code >= d_target & valid CSS schedule).

        Passes EVERY collision-free, CSS-commuting depth-4 (surface) and depth-7 (BB)
        schedule, exposing the exact Ideal-vs-Circuit-Level QEC seam!
        """
        p = spec.params
        t = spec.targets
        family = str(p["family"])
        d_target = int(t.get("d_target", p.get("d_code", 3)))

        if family == "rotated_surface":
            d_code = int(p["d_code"])
            x_order = tuple(str(x) for x in p["x_order"])
            z_order = tuple(str(x) for x in p["z_order"])
            c0z = build_rotated_surface_circuit(d_code, 2, 0.0, x_order, z_order, basis="Z")
            c0x = build_rotated_surface_circuit(d_code, 2, 0.0, x_order, z_order, basis="X")
            comm_ok = False
            if c0z is not None and c0x is not None:
                try:
                    c0z.detector_error_model()
                    c0x.detector_error_model()
                    comm_ok = True
                except ValueError:
                    comm_ok = False
            passed = comm_ok and (d_code >= d_target) and (d_code >= 3)
            pi_groups = compute_qldpc_buckingham_pi(spec)
            return LinearScreenResult(
                passed=passed,
                predictions={
                    "d_code": float(d_code),
                    "t_ideal": float((d_code - 1) // 2),
                    "d_retention_ideal": 1.0,
                    "css_commutation_ok": 1.0 if comm_ok else 0.0,
                },
                margins={"d_margin": float(d_code - d_target)},
                buckingham_pi=pi_groups,
                reason="ideal_css_code_capacity_pass" if passed else "css_commutation_or_distance_fail",
            )

        code_name = str(p["code_name"])
        code = build_bb_code(code_name)
        sched = p["schedule"]
        sv = verify_depth7_schedule(sched)
        comm_ok = bool(sv["valid"]) and (int(np.sum((code.H_X @ code.H_Z.T) % 2)) == 0)
        passed = comm_ok and (code.d_claimed >= d_target) and (code.d_claimed >= 3)
        pi_groups = compute_qldpc_buckingham_pi(spec)
        return LinearScreenResult(
            passed=passed,
            predictions={
                "d_code": float(code.d_claimed),
                "k_logical": float(code.k),
                "n_data": float(code.n),
                "t_ideal": float((code.d_claimed - 1) // 2),
                "d_retention_ideal": 1.0,
                "css_commutation_ok": 1.0 if comm_ok else 0.0,
            },
            margins={"d_margin": float(code.d_claimed - d_target)},
            buckingham_pi=pi_groups,
            reason="ideal_css_code_capacity_pass" if passed else f"invalid_bb_schedule({sv.get('reason', '')})",
        )

    def buckingham_pi(
        self,
        spec: PhysicalSpec,
        raw: RawContinuumRun | None = None,
    ) -> dict[str, float]:
        d_circ_ov = (
            int(round(raw.observables["d_circ"]))
            if (raw is not None and "d_circ" in raw.observables)
            else None
        )
        return compute_qldpc_buckingham_pi(spec, d_circ_override=d_circ_ov)

    def _evaluate_surface_raw(
        self,
        spec: PhysicalSpec,
        resolution: str,
        **kwargs: Any,
    ) -> RawContinuumRun:
        t0 = time.perf_counter()
        p = spec.params
        t = spec.targets
        d_code = int(p["d_code"])
        x_order = tuple(str(x) for x in p["x_order"])
        z_order = tuple(str(x) for x in p["z_order"])
        p_noise = float(p.get("p_noise", 0.001))
        eps_tol = float(t.get("eps_tol", 0.0))

        # Round-depth invariance check: standard = R = d_code, fine = R = d_code + 2,
        # coarse_fault = under-budget truncated single-round circuit R = 1!
        if resolution == "coarse_fault":
            rounds = 1
        elif resolution == "fine":
            rounds = d_code + 2
        else:
            rounds = d_code

        c0z = build_rotated_surface_circuit(d_code, rounds, 0.0, x_order, z_order, basis="Z")
        c0x = build_rotated_surface_circuit(d_code, rounds, 0.0, x_order, z_order, basis="X")
        if c0z is None or c0x is None:
            raise RuntimeError("Invalid qubit-colliding surface code schedule")
        _ = c0z.detector_error_model()
        _ = c0x.detector_error_model()
        d0z, o0z = c0z.compile_detector_sampler(seed=2026).sample(16, separate_observables=True)
        d0x, o0x = c0x.compile_detector_sampler(seed=2026).sample(16, separate_observables=True)
        noiseless_flips = int(d0z.sum() + o0z.sum() + d0x.sum() + o0x.sum())

        cz = build_rotated_surface_circuit(d_code, rounds, p_noise, x_order, z_order, basis="Z")
        cx = build_rotated_surface_circuit(d_code, rounds, p_noise, x_order, z_order, basis="X")
        assert cz is not None and cx is not None
        d_z = len(cz.shortest_graphlike_error())
        d_x = len(cx.shortest_graphlike_error())
        d_spatial = min(d_z, d_x)

        # Time-like fault distance cannot exceed the number of syndrome extraction rounds R!
        # Under-budget R = 1 (coarse_fault) cannot separate measurement flips from data faults.
        d_eff = min(d_spatial, rounds)
        d_retention = float(d_eff) / float(d_code)
        margin = d_retention - (1.0 - eps_tol)
        passed = d_retention >= (1.0 - eps_tol - 1e-12)

        witness = compute_qldpc_buckingham_pi(spec, d_circ_override=d_eff)
        observables = {
            "d_code": float(d_code),
            "d_circ": float(d_eff),
            "d_circ_Z": float(d_z),
            "d_circ_X": float(d_x),
            "d_retention": d_retention,
            "Pi_hook": witness["Pi_hook"],
            "rounds": float(rounds),
            "num_qubits": float(cz.num_qubits),
            "num_detectors": float(cz.num_detectors),
            "noiseless_flips": float(noiseless_flips),
        }
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return RawContinuumRun(
            spec_id=spec.spec_id,
            domain=self.domain,
            passed=passed,
            primary_metric=d_retention,
            margin=margin,
            observables=observables,
            witness=witness,
            residual=0.0 if noiseless_flips == 0 else float(noiseless_flips),
            conservation_error=float(noiseless_flips),
            converged=(noiseless_flips == 0),
            resolution_tag=resolution,
            mesh_size=1.0 / float(rounds),
            dof_count=int(cz.num_detectors),
            wall_ms=dt_ms,
            solver_name=self.solver_name,
            details={
                "family": "rotated_surface",
                "rounds": rounds,
                "d_spatial": d_spatial,
                "d_eff": d_eff,
                "qualification_metrics": {
                    "d_retention": d_retention,
                    "d_circ": float(d_eff),
                },
            },
        )

    def _evaluate_bb_raw(
        self,
        spec: PhysicalSpec,
        resolution: str,
        **kwargs: Any,
    ) -> RawContinuumRun:
        t0 = time.perf_counter()
        p = spec.params
        t = spec.targets
        code_name = str(p["code_name"])
        code = build_bb_code(code_name)
        d_code = int(code.d_claimed)
        sched = p["schedule"]
        p_noise = float(p.get("p_noise", 0.001))
        eps_tol = float(t.get("eps_tol", 0.0))

        # Round-depth invariance check (R -> R + 2) + exact/ISD witness search budget
        if resolution == "coarse_fault":
            rounds = 1
            trials = 1
            verify_dem = False
        elif resolution == "fine":
            rounds = d_code + 2
            trials = 300
            verify_dem = True
        else:
            rounds = d_code
            trials = 300
            verify_dem = True

        sig, x_steps = x_order_and_steps(sched)
        p2 = (sig[0], sig[1])
        s2 = (sig[4], sig[5])
        step_p2 = x_steps[1]  # After 2nd X-CNOT layer (prefix hook P_2)
        step_s2 = x_steps[3]  # After 4th X-CNOT layer (suffix hook S_2)

        w_p2, sites_p2, dim_p2 = analyze_bb_pair_kernel(code_name, p2, trials=trials)
        w_s2, sites_s2, dim_s2 = analyze_bb_pair_kernel(code_name, s2, trials=trials)

        best_w = d_code
        best_sites: list[int] = []
        best_step = step_s2
        best_pair_tag = "none"
        for tag, pair_lbls, w_val, sites, step_after in (
            ("P2", p2, w_p2, sites_p2, step_p2),
            ("S2", s2, w_s2, sites_s2, step_s2),
        ):
            if w_val is not None and w_val < best_w:
                best_w = w_val
                best_sites = sites
                best_step = step_after
                best_pair_tag = f"{tag}:{pair_lbls[0]}+{pair_lbls[1]}"

        # Live Stim 1.16.0 verification: noiseless DEM determinism + exact 0-det-flip hook witness!
        stim_check = verify_stim_bb_hook_witness(
            code_name=code_name,
            schedule=sched,
            rounds=rounds,
            step_after=best_step,
            ancilla_sites=best_sites,
            p=p_noise,
            verify_dem=verify_dem,
        )

        # Time-like fault distance cannot exceed R (under-budget R=1 coarse_fault truncates temporal distance!)
        d_eff = min(best_w, rounds)
        d_retention = float(d_eff) / float(d_code)
        margin = d_retention - (1.0 - eps_tol)
        passed = d_retention >= (1.0 - eps_tol - 1e-12)

        # Conservation check: noiseless circuit has 0 flips AND any found witness has 0 detector flips + 100% DEM match
        cons_err = float(stim_check["noiseless_flips"])
        if best_sites:
            cons_err += float(stim_check["injected_det_flips"])
            if len(stim_check["injected_obs_flipped"]) == 0:
                cons_err += 1.0
            if verify_dem and stim_check["single_fault_dem_matches"] != len(best_sites):
                cons_err += 1.0

        witness = compute_qldpc_buckingham_pi(spec, d_circ_override=d_eff, trials=trials)
        observables = {
            "d_code": float(d_code),
            "d_circ": float(d_eff),
            "d_pure_spatial": float(best_w),
            "d_retention": d_retention,
            "Pi_hook": witness["Pi_hook"],
            "rounds": float(rounds),
            "num_qubits": float(stim_check["num_qubits"]),
            "num_detectors": float(stim_check["num_detectors"]),
            "noiseless_flips": float(stim_check["noiseless_flips"]),
            "injected_det_flips": float(stim_check["injected_det_flips"]),
            "injected_obs_flipped_count": float(len(stim_check["injected_obs_flipped"])),
            "single_fault_dem_matches": float(stim_check["single_fault_dem_matches"]),
        }
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return RawContinuumRun(
            spec_id=spec.spec_id,
            domain=self.domain,
            passed=passed,
            primary_metric=d_retention,
            margin=margin,
            observables=observables,
            witness=witness,
            residual=0.0 if cons_err == 0.0 else cons_err,
            conservation_error=cons_err,
            converged=(cons_err == 0.0),
            resolution_tag=resolution,
            mesh_size=1.0 / float(rounds),
            dof_count=int(stim_check["num_detectors"]),
            wall_ms=dt_ms,
            solver_name=self.solver_name,
            details={
                "family": "bivariate_bicycle",
                "code_name": code_name,
                "label": code.label,
                "rounds": rounds,
                "x_order": list(sig),
                "trigger_pair": best_pair_tag,
                "dim_ker_p2": dim_p2,
                "dim_ker_s2": dim_s2,
                "witness_verified": stim_check["verified_witness"],
                "injected_obs_flipped": stim_check["injected_obs_flipped"],
                "qualification_metrics": {
                    "d_retention": d_retention,
                    "d_circ": float(d_eff),
                },
            },
        )

    def evaluate_raw(
        self,
        spec: PhysicalSpec,
        resolution: str = "standard",
        **kwargs: Any,
    ) -> RawContinuumRun:
        self.total_solver_calls += 1
        family = str(spec.params["family"])
        if family == "rotated_surface":
            return self._evaluate_surface_raw(spec, resolution=resolution, **kwargs)
        if family == "bivariate_bicycle":
            return self._evaluate_bb_raw(spec, resolution=resolution, **kwargs)
        raise ValueError(f"Unknown qLDPC family {family!r}")

    def pinforge_showdown_summary(self) -> dict[str, Any]:
        """Expose verified live PinForge-CavityOSD C++17 & PyMatching p_L showdown results."""
        return pinforge_showdown_summary()

    def _make_bb_spec(
        self,
        spec_id: str,
        code_name: str,
        sched_name: str,
        split: str,
        desc: str,
    ) -> PhysicalSpec:
        code = build_bb_code(code_name)
        sched = CANONICAL_BB_SCHEDULES[sched_name]
        return PhysicalSpec(
            spec_id=spec_id,
            domain=self.domain,
            split=split,
            params={
                "family": "bivariate_bicycle",
                "code_name": code_name,
                "d_code": code.d_claimed,
                "w_c": 6,
                "schedule_name": sched_name,
                "schedule": [list(blk) for blk in sched],
                "p_noise": 0.001,
            },
            targets={"d_target": float(code.d_claimed), "eps_tol": 0.0},
            description=desc,
            metadata={"family": "bivariate_bicycle", "code": code_name, "schedule": sched_name},
        )

    def _make_surface_spec(
        self,
        spec_id: str,
        d_code: int,
        sched_name: str,
        split: str,
        desc: str,
    ) -> PhysicalSpec:
        sdef = CANONICAL_SURFACE_SCHEDULES[sched_name]
        return PhysicalSpec(
            spec_id=spec_id,
            domain=self.domain,
            split=split,
            params={
                "family": "rotated_surface",
                "code_name": f"surface_d{d_code}",
                "d_code": int(d_code),
                "w_c": 4,
                "schedule_name": sched_name,
                "x_order": list(sdef["x_order"]),
                "z_order": list(sdef["z_order"]),
                "p_noise": 0.001,
            },
            targets={"d_target": float(d_code), "eps_tol": 0.0},
            description=desc,
            metadata={"family": "rotated_surface", "d_code": d_code, "schedule": sched_name},
        )

    def train_catalog(self) -> list[PhysicalSpec]:
        """Small training codes ONLY: ``bb_72`` ``[[72,12,6]]`` + rotated surface ``d=5`` (8 specs)."""
        return [
            self._make_bb_spec(
                "train_bb72_default_collapse",
                "bb_72",
                "DEFAULT_DEPTH7",
                "train",
                "Train bb_72 PinForge DEFAULT schedule (S2=A2+B2 -> 50% collapse d_circ=3/6)",
            ),
            self._make_bb_spec(
                "train_bb72_double_killer",
                "bb_72",
                "DOUBLE_KILLER",
                "train",
                "Train bb_72 DOUBLE_KILLER schedule (P2=A0+B1, S2=A1+B0 -> d_circ=3/6)",
            ),
            self._make_bb_spec(
                "train_bb72_block_cert",
                "bb_72",
                "BLOCK_CERTIFIED",
                "train",
                "Train bb_72 BLOCK_CERTIFIED hook-free schedule (d_circ=6/6)",
            ),
            self._make_bb_spec(
                "train_bb72_alt_cert",
                "bb_72",
                "ALT_CERTIFIED",
                "train",
                "Train bb_72 ALT_CERTIFIED hook-free schedule (d_circ=6/6)",
            ),
            self._make_surface_spec(
                "train_surf_d5_bad_xz",
                5,
                "BAD_XZ_COLLAPSE",
                "train",
                "Train surface d=5 X+Z hook collapse (d_circ=3/5)",
            ),
            self._make_surface_spec(
                "train_surf_d5_bad_x",
                5,
                "BAD_X_COLLAPSE",
                "train",
                "Train surface d=5 X-axis hook collapse (d_circ=3/5)",
            ),
            self._make_surface_spec(
                "train_surf_d5_cert_nz",
                5,
                "CERT_NZ",
                "train",
                "Train surface d=5 hook-free N/Z schedule (d_circ=5/5)",
            ),
            self._make_surface_spec(
                "train_surf_d5_cert_reflected",
                5,
                "CERT_REFLECTED",
                "train",
                "Train surface d=5 reflected hook-free schedule (d_circ=5/5)",
            ),
        ]

    def ood_catalog(self) -> list[PhysicalSpec]:
        """24 strictly unseen OOD specs: 4 unseen BB codes + 4 unseen rotated surface distances."""
        return [
            # --- Unseen BB code 1: bb_90 [[90,8,10]] (unseen lattice 15x3 & unseen A,B; ALL safe -> tests Arm C over-pruning!) ---
            self._make_bb_spec("ood_bb90_default_safe", "bb_90", "DEFAULT_DEPTH7", "ood", "OOD bb_90 DEFAULT (safe 10/10; Arm C falsely rejects)"),
            self._make_bb_spec("ood_bb90_double_safe", "bb_90", "DOUBLE_KILLER", "ood", "OOD bb_90 DOUBLE_KILLER (safe 10/10; Arm C falsely rejects)"),
            self._make_bb_spec("ood_bb90_block_cert", "bb_90", "BLOCK_CERTIFIED", "ood", "OOD bb_90 BLOCK_CERTIFIED (safe 10/10)"),
            self._make_bb_spec("ood_bb90_alt_cert", "bb_90", "ALT_CERTIFIED", "ood", "OOD bb_90 ALT_CERTIFIED (safe 10/10)"),
            # --- Unseen BB code 2: bb_108 [[108,8,10]] (unseen l=9; BB108_ESCAPE evades Arm C!) ---
            self._make_bb_spec("ood_bb108_default_fail", "bb_108", "DEFAULT_DEPTH7", "ood", "OOD bb_108 DEFAULT collapse (d_circ=9/10)"),
            self._make_bb_spec("ood_bb108_armc_escape_fail", "bb_108", "BB108_ESCAPE", "ood", "OOD bb_108 BB108_ESCAPE (S2=A2+B1 collapses 9/10, escapes Arm C!)"),
            self._make_bb_spec("ood_bb108_block_cert", "bb_108", "BLOCK_CERTIFIED", "ood", "OOD bb_108 BLOCK_CERTIFIED (safe 10/10)"),
            self._make_bb_spec("ood_bb108_alt_cert", "bb_108", "ALT_CERTIFIED", "ood", "OOD bb_108 ALT_CERTIFIED (safe 10/10)"),
            # --- Unseen BB code 3: gross_144 [[144,12,12]] (2x Gross Code, 288 physical qubits) ---
            self._make_bb_spec("ood_gross144_default_fail", "gross_144", "DEFAULT_DEPTH7", "ood", "OOD gross_144 PinForge DEFAULT (-50% collapse d_circ=6/12!)"),
            self._make_bb_spec("ood_gross144_double_killer_fail", "gross_144", "DOUBLE_KILLER", "ood", "OOD gross_144 DOUBLE_KILLER (-50% collapse d_circ=6/12)"),
            self._make_bb_spec("ood_gross144_block_cert", "gross_144", "BLOCK_CERTIFIED", "ood", "OOD gross_144 BLOCK_CERTIFIED (safe 12/12)"),
            self._make_bb_spec("ood_gross144_alt_cert", "gross_144", "ALT_CERTIFIED", "ood", "OOD gross_144 ALT_CERTIFIED (safe 12/12)"),
            # --- Unseen BB code 4: two_gross_288 [[288,12,18]] (576 qubits, unseen polynomial A = x^3 + y^2 + y^7!) ---
            self._make_bb_spec("ood_twogross288_killer_escape_fail", "two_gross_288", "TWO_GROSS_KILLER", "ood", "OOD two_gross_288 TWO_GROSS_KILLER (-33.3% 12/18, escapes Arm C!)"),
            self._make_bb_spec("ood_twogross288_double_killer_fail", "two_gross_288", "DOUBLE_KILLER", "ood", "OOD two_gross_288 DOUBLE_KILLER (-33.3% 12/18)"),
            self._make_bb_spec("ood_twogross288_default_safe", "two_gross_288", "DEFAULT_DEPTH7", "ood", "OOD two_gross_288 DEFAULT (safe 18/18; Arm C falsely rejects!)"),
            self._make_bb_spec("ood_twogross288_block_cert", "two_gross_288", "BLOCK_CERTIFIED", "ood", "OOD two_gross_288 BLOCK_CERTIFIED (safe 18/18)"),
            # --- Unseen Rotated Surface Codes: d = 3, 7, 9, 11 (8 specs: 4 collapsed + 4 certified) ---
            self._make_surface_spec("ood_surf_d3_bad_xz", 3, "BAD_XZ_COLLAPSE", "ood", "OOD surface d=3 hook collapse (d_circ=2/3)"),
            self._make_surface_spec("ood_surf_d3_cert_nz", 3, "CERT_NZ", "ood", "OOD surface d=3 certified hook-free (d_circ=3/3)"),
            self._make_surface_spec("ood_surf_d7_bad_xz", 7, "BAD_XZ_COLLAPSE", "ood", "OOD surface d=7 hook collapse (d_circ=4/7)"),
            self._make_surface_spec("ood_surf_d7_cert_nz", 7, "CERT_NZ", "ood", "OOD surface d=7 certified hook-free (d_circ=7/7)"),
            self._make_surface_spec("ood_surf_d9_bad_z", 9, "BAD_Z_COLLAPSE", "ood", "OOD surface d=9 Z-hook collapse (d_circ=5/9)"),
            self._make_surface_spec("ood_surf_d9_cert_reflected", 9, "CERT_REFLECTED", "ood", "OOD surface d=9 certified hook-free (d_circ=9/9)"),
            self._make_surface_spec("ood_surf_d11_bad_x", 11, "BAD_X_COLLAPSE", "ood", "OOD surface d=11 X-hook collapse (d_circ=6/11 at R=11)"),
            self._make_surface_spec("ood_surf_d11_cert_nz", 11, "CERT_NZ", "ood", "OOD surface d=11 certified hook-free (d_circ=11/11)"),
        ]
