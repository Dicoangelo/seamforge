# SeamForge v0.3.0 Reproducibility Guide

This guide provides exact, deterministic commands to rebuild the `SeamForge v0.3.0` Lean 4.12.0 formal library (`73` static theorems across `8` modules plus `25` dynamically emitted discovery theorems), run every live physics and quantum error-correction oracle plus the 5-layer anti-gaming firewall, reproduce the 5-suite (`96` unseen OOD specs) Prestige Benchmark Arena and all three `v0.3.0` hardening studies (`1,350,000`-shot qLDPC showdown + `tropidist` census, automated SI dimensional-matrix nullspace discovery, and compressible Neo-Hookean symmetry-breaking retraction), regenerate all 5 vector paper figures, and verify all `42/42` Ed25519 + RFC 6962 Merkle cryptographic receipts offline.

## 1. Reference Environment & Pinned Toolchains

All canonical v0.3.0 benchmarks executed natively without synthetic mocks on the following measured host configuration:

| Component | Exact Version / Source | Notes |
| :-- | :-- | :-- |
| **Host Hardware** | Apple M1 Pro (`arm64`, 8 cores, 16 GB unified RAM) | `Darwin 25.3.0 (arm64)` (portable to Linux `x86_64`/`arm64`) |
| **Lean 4 Toolchain** | `leanprover/lean4:v4.12.0` (`lean/lean-toolchain`) | Matches MIT `FormalGen` (`arXiv:2611.41809`) |
| **Mathlib 4** | `mathlib4 @ v4.12.0` (`lean/lakefile.lean`, `lean/lake-manifest.json`) | Selective imports in `SeamForge/Prelude.lean`; prebuilt `.olean` cache via `lake exe cache get` |
| **CalculiX FEM** | Native `ccx 2.23` (`pixi.toml`, `pixi.lock`, `conda-forge`) | Exact `FormalGen` version; isolated project-local `.pixi/` environment |
| **SMT Solver** | `z3-solver` (`Z3 5.5.0` inside `.venv`) | Two-Phase `SAT -> UNSAT` non-vacuity, `QF_NRA` screening, `7/7` Z3-`unknown` ablation |
| **Quantum Circuit Simulator** | `stim 1.16.0`, `pymatching 2.4.0`, native C++17 `PinForge-CavityOSD` (`PFv13-Fast`) | Domain 4 (`qldpc_hooks`) exact DEM hook witnesses, ISD-2 distances & 1.35M-shot decoding |
| **Python Scientific Stack** | Python `3.12.12` (`.venv`), `numpy 2.5.5`, `scipy 1.18.1`, `numba 0.68.1`, `sympy 1.14.0`, `jax`, `matplotlib`, `pytest` | Installed via `pyproject.toml` |
| **Cryptographic Receipts** | Pure Python stdlib (`seamforge/receipts/merkle_ed25519.py`) | RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle trees; zero external crypto dependencies |

## 2. Clean Environment Setup

Run from the repository root (`seamforge/`):

### 2.1 Lean 4.12.0 and Prebuilt Mathlib Cache

Install `elan` (e.g., `brew install elan-init` on macOS or the official `elan` installer on Linux), then fetch the pinned toolchain and prebuilt `.olean` cache:

```bash
elan toolchain install leanprover/lean4:v4.12.0
cd lean
lake exe cache get
lake build
cd ..
```

Expected result: `lake build` exits `0` with **0 errors and 0 warnings** across all 8 modules in `lean/SeamForge/` (`73` static theorems total, strictly within `{propext, Classical.choice, Quot.sound}`).

### 2.2 Isolated Native CalculiX `ccx 2.23`

Install `pixi` (`brew install pixi` on macOS) and materialize the lockfile:

```bash
pixi install
pixi run ccx -v
```

Expected result: CalculiX reports `This is Version 2.23`. `seamforge.physics.discover_ccx_binary()` automatically locates `.pixi/envs/default/bin/ccx`.

### 2.3 Isolated Python Virtual Environment

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[dev]"
uv pip install --python .venv/bin/python stim pymatching
.venv/bin/seamforge --help
```

## 3. Step-by-Step Verification Protocol

### Step 1: Full Automated Live Test Suite (`23/23 PASSED`)

```bash
.venv/bin/pytest -v tests/
```

Expected verified result: **`23/23 PASSED`** (`~631 s` on M1 Pro, `0` failures) spanning:
- `tests/test_physics_oracles.py`: FormalGen CalculiX `ccx 2.23` parity, Neo-Hookean Q4 FEM parity and redesigns, nonlinear photonics TMM+P1 heat BVP, conservative 2D Navier-Stokes + energy PDE, `Stim 1.16.0` qLDPC exact zero-detector-flip witnesses, and `CoarseMeshFaultInjector` quarantine across all 5 oracles.
- `tests/test_lean_and_firewall.py`: Lean 4.12.0 `#print axioms` audit, Z3 Two-Phase non-vacuity, live Lean `VacQ` probe, static junk/dimensional linter, `7/7` Z3-`unknown` ablation, and 24-attack mutation suite.
- `tests/test_compiler_salvage_receipts.py`: Dimensionless/hook projection, live Lean obstruction synthesis, prospective pre-commitment, append-only salvage ledger non-harm gate, and RFC 8032 Ed25519 / RFC 6962 Merkle test vectors and tamper rejection.
- `tests/test_arena_artifacts.py`: Sealed master manifest (`v0.3.0`), `42/42` receipt integrity under pinned pubkey `6505d6d1...`, and headline score verification.
- `tests/test_v03_hardening.py`: AST zero-hardcoding audit + unseen 5th synthetic physics domain discovery through Lean 4.12 + `VacQ`, live Stim layout-control & ISD-2 checks, exact Wilson CI / Fisher / Holm recomputation (`< 1e-11`), `SymmetryRetraction.lean` build & axiom audit, and live Tier-C compressible Q4 FEM spot verification.

### Step 2: 5-Layer Faithfulness Firewall & 4-Domain `7/7` Z3-`unknown` Ablation

```bash
.venv/bin/seamforge verify-firewall \
  --run-mutations \
  --run-z3-ablation \
  --output /tmp/seamforge_firewall_repro.json
```

Expected verified benchmarks:
- **24-Attack Mutation Suite:** `24/24` (`100.0%`) adversarial attacks caught across all 9 attack categories, `0.0%` false positives on genuine core Lean modules (`0` forbidden axioms, `0` warnings).
- **4-Domain Z3-`unknown` Ablation:** `7/7` universal cases time out in Z3 `5.5.0` at `1500 ms` while Lean `4.12.0` proves `7/7` with clean standard axioms (`[]` on `ABL-6`); decidable control `CTRL-1` returns `unsat` in `17.0 ms`.

### Step 3: Reproduce All Three v0.3.0 Hardening Studies

```bash
# 3a. High-Power 1,350,000-Shot qLDPC Showdown (Uniform + SI1000, IBM Bravyi, tropidist census)
.venv/bin/python -m seamforge.benchmarks.run_qldpc_v03_showdown \
  --output benchmarks/results/qldpc_v03_showdown_sealed.json

# 3b. Automated SI Dimensional-Matrix Nullspace Discovery + Compressible Neo-Hookean Retraction
.venv/bin/python -m seamforge.synthesis.symmetry_retraction
```

Expected verified outcomes:
- **qLDPC Showdown (`qldpc_v03_showdown_sealed.json`):** `1,350,000` shots across `10` regimes (`15k-30k` shots/regime, strictly identical synchronized layout); exact IBM Bravyi *Nature* 2024 distances `bb_72=6, bb_108=8, gross_144=10`, `SEAMFORGE_V03_OPT` `6/10/11`; Holm-significant `1.27x-5.90x` `p_L` cuts vs `PINFORGE_DEFAULT` under both Uniform and SI1000; `Pi_hook_TO` cuts optimal-schedule false rejects on `gross_144` from `49.53%` (`212/428`) to `0.00%` (`0/428`) at `100.0%` rejection precision.
- **Nullspace Discovery & Retraction (`v03_symbolic_and_retraction_sealed.json`):** `2,711` competing candidates (`163` decoys) across `4` continuum suites (`71` OOD specs) -> `0.0%` FP (`0/36`), `94.7%` Recall (`36/38`), `4/4` live Firewall+`VacQ` PASS; `14/14` compressible OOD Tier-C (`max_ood_mesh_convergence_error=0.14343 < 0.20`), Stage 1 `50.0%` FP (`7/14`) -> append-only retraction (`seq=16`) -> `SymmetryRetraction.lean` (`12` thms) + `2,810`-cand auto-discovery -> `0.0%` FP / `100.0%` Recall on compressible OOD and `0.0%` Monotonic Non-Harm Regression on all `18` original incompressible OOD specs.

### Step 4: Full 5-Suite Live Prestige Benchmark Arena (`96` Unseen OOD Specs)

```bash
.venv/bin/python -m seamforge.benchmarks.run_arena \
  --results-dir benchmarks/results \
  --report benchmarks/ARENA_REPORT.md
```

### Step 5: Regenerate All 5 Publication Figures & Compile Camera-Ready Paper PDF

```bash
.venv/bin/python paper/generate_figures.py
tectonic --outdir paper paper/seamforge_paper.tex
mv paper/seamforge_paper.pdf paper/seamforge_v03_paper.pdf
```

## 4. Offline Cryptographic Receipt Verification (`42/42 VALID`) & Tamper Check

Every sealed artifact in `benchmarks/results/` (all 8 top-level benchmark JSONs, all 18 append-only `salvage_ledger.jsonl` ledgers, and all 16 prospective pre-commit manifests) can be verified offline without invoking Lean, Z3, or any physics solver:

```bash
.venv/bin/seamforge verify-receipts \
  --public-key 6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13 \
  benchmarks/results/*_sealed.json
```

Expected canonical v0.3.0 Merkle roots and payload SHA-256 digests (`public_key: 6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13`):
- `arena_master_manifest_sealed.json` (`11` leaves, `v0.3.0`): Merkle `8c8c67d0088b4aa87b41c5d64b9512e83971dedf2342bffb3694e7771331f61b` | `payload_sha256`: `51a77153c93aa6ca47cde0e5158ce0213db6c5e5a359424ee3cc0d01c3b3d03f`
- `qldpc_v03_showdown_sealed.json` (`8` leaves): Merkle `ac8f52ac3cf972b25dc4df293a31c9017314445ab1e052bcc261e843ba346888` | `payload_sha256`: `73428c1662e835fa5046137246648201888a8cd3d789fd2b45e6862ca426d542`
- `v03_symbolic_and_retraction_sealed.json` (`7` leaves): Merkle `342cf7c3e4865ea03d5b45e6b3b79bcb5317702030547238c2cb17292cbdd3af` | `payload_sha256`: `533a423dc5676a3f2e8167c3a7da72224e1146218393a40167bb2d7a5df30497`
- `arena_6arm_ood_sealed.json` (`10` leaves): Merkle `51a88d96ef839d6eabb9f6ded1978cbd01f10fc2a9cdd34999ed305c4a0636fd` | `payload_sha256`: `7c9d3cac705116c977571082bfa098f1b0d600141fae1723b9f1f5a877edaeff`
- `formalgen_seam_closure_sealed.json` (`8` leaves): Merkle `f5ddaf9ab1a4725ecde0a640bab538f87bf1aaf090d458f9ba7aa1114e01d7d8` | `payload_sha256`: `07a3494112e6d7c433fee507e9da63ef9aa063fcdb3e31407379bcf86140ffea`
- `firewall_24_mutation_sealed.json` (`11` leaves): Merkle `9566b69e4a92017f08ed26b711e8fcf6288afdf4ca893e1f336cb7b62cc2ff38` | `payload_sha256`: `0d3a6fb43459bea2245af871ad3d8d7100317d60b92740ea3d52ad7989ffca86`
- `z3_unknown_ablation_sealed.json` (`10` leaves): Merkle `6e68f56f00dc004b59111a8d972dff453d0e87596c5ebdef479cd6b4c4abc20d` | `payload_sha256`: `b526aac4e37e8b1de7c6b1bbe9e8c2401f75e6e5b6dff1ba471b7c9958c7bb7f`
- `coarse_mesh_quarantine_sealed.json` (`4` leaves): Merkle `4b3a9ea35a9fa2509894ee67762d2e8c6e57d08edabdc408aa13837f5c41dae4` | `payload_sha256`: `995ee53074f5d45d8fd19777ff814c97b16e4cb17cbf5522ea8d927620746877`

### 1-Byte Tamper Rejection Smoke Test

```bash
cp benchmarks/results/z3_unknown_ablation_sealed.json /tmp/tampered.json
python3 -c 'p="/tmp/tampered.json"; s=open(p).read().replace("1500","1501",1); open(p,"w").write(s)'
.venv/bin/seamforge verify-receipts /tmp/tampered.json || echo "Tamper detected as expected (rc=$?)"
```

## 5. Determinism & Cross-Platform Tolerances

- **Exact Determinism:** Lean 4 kernel proofs, Z3 `QF_NRA` bounds, `SymPy` dimensional nullspace bases, `Stim` exact DEM hook-distance witnesses, RFC 6962 Merkle roots for fixed payloads, and deterministic Ed25519 key derivation (`Ed25519KeyPair.generate(seed="seamforge-prestige-arena-v0.1.0")`) are bit-exact across platforms.
- **Floating-Point & Monte Carlo Sampling:** Wall-clock timings scale with CPU architecture and BLAS backend. Floating-point FEM/PDE observables agree across `arm64` and `x86_64` within standard IEEE-754 tolerances (`<= 1e-6` nonlinear residual). High-power Monte Carlo `Stim` sampling uses deterministic seeds inside `run_qldpc_v03_showdown.py`.
- **Cryptographic Timestamps:** Re-running benchmark drivers embeds the current UTC timestamp inside newly generated receipts, updating timestamps and signatures while preserving identical scientific payloads (barring wall-clock timing fields).
