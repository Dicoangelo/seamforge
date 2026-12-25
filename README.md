# SeamForge v0.5.0

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25641704-a855f7?style=for-the-badge&logo=zenodo&logoColor=white&labelColor=0d1117)](https://doi.org/10.5281/zenodo.25641704)

**A Formal-to-Physical Counterexample-Guided Scientific Compiler Across Continuum Physics and Fault-Tolerant Quantum Codes**

Author: **Dico Angelo**, Independent Researcher, Metaventions AI (ORCID: [`0009-0001-6291-7311`](https://orcid.org/0009-0001-6291-7311))  
License: [Apache-2.0](LICENSE) | Citation: [CITATION.cff](CITATION.cff) | Dispatch: [The Convergence Horizon Issue #013](https://horizon.metaventionsai.com/horizon/2026-12-25-seamforge-v03-closing-formal-physical-seam) | Manuscript: [paper/seamforge_paper.tex](paper/seamforge_paper.tex) ([v0.5 PDF](paper/seamforge_v05_paper.pdf)) | Arena Report: [benchmarks/ARENA_REPORT.md](benchmarks/ARENA_REPORT.md) | Reproduction Runbook: [REPRODUCIBILITY.md](REPRODUCIBILITY.md)

![SeamForge End-to-End Formal-to-Physical Counterexample Compiler and Retraction Loop](docs/images/seamforge_architecture.jpg)

## Overview

Reduced analytical and algebraic laws verified in interactive theorem provers routinely pass kernel typechecking while failing when evaluated in unmodified nonlinear continuum or circuit-level physical simulators (`Lean PASS / Physical Simulator FAIL`). Late-2026 systems such as MIT `FormalGen` (`arXiv:2611.41809`), `fracture_lean` (`arXiv:2612.13267`), and Google DeepMind `formal-quantum-computation` (`arXiv:2611.09822`, Section 3 outlook on extending formal verification to quantum error-correcting codes and syndrome-extraction schedules) expose this exact seam. Across commercial CAE/EDA (Synopsys/Ansys, Cadence, Siemens/Altair, COMSOL) and AI-physics surrogate platforms (PhysicsX, Neural Concept, Luminary Cloud), formal verification stays confined to digital RTL while continuum surrogates ship without machine-checked physical proof certificates.

**SeamForge v0.5.0** builds on the verified v0.3.0 compiler arena and v0.4.0 industrial wrappers (detailed in [*The Convergence Horizon* Issue #013](https://horizon.metaventionsai.com/horizon/2026-12-25-seamforge-v03-closing-formal-physical-seam)) and adds:
1. **Native Multi-Grid Finite-Volume CFD + OpenFOAM Case Runner (`seamforge/solvers/openfoam_native.py`, CLI `seamforge run-cfd`):** Runs genuine 3-grid (`h, h/2, h/4`, default `16x16 / 32x32 / 64x64`) 2D incompressible laminar lid-driven cavity and developing Poiseuille channel studies, writes authentic OpenFOAM case directories (`system/controlDict`, `system/fvSchemes`, `system/fvSolution`, `system/blockMeshDict`, `constant/transportProperties`, `0/U`, `0/p`, `log.icoFoam`, `postProcessing/probes/0/`), invokes real `icoFoam`/`blockMesh` when installed on `PATH` (`solver_backend: "native_openfoam"`) or executes SeamForge's built-in 2nd-order staggered-MAC incremental pressure-projection FVM solver (`solver_backend: "built_in_fvm_reference"`), feeds all 3 grids directly into `wrap_openfoam`, certifies ASME V&V 20 Roache `GCI_fine < 0.03` (`Tier C`) on converged cases, and quarantines CFL-unstable (`dt` too large) runs as `Tier D` (`exit_code=1`) with Ed25519 + RFC 6962 Merkle receipts.
2. **600,000-Shot Biased-Noise (`eta = 1, 10, 100`) & Pauli-Twirled Coherent-Over-Rotation (`theta = 0.02, 0.04`) qLDPC Showdown (`seamforge/benchmarks/run_qldpc_biased_v05.py`):** Evaluates `SEAMFORGE_V03_OPT` (`d=6/10/11`), `IBM_BRAVYI_NATURE2024` (`d=6/8/10`), and `PINFORGE_DEFAULT` (`d=3/7/6`) across `bb_72`, `bb_108`, and `gross_144` under Z-biased and coherent Z-over-rotation circuit-level noise using live `Stim 1.16.0` + 8-thread native C++17 `PinForge-CavityOSD`, sealed at `benchmarks/results/qldpc_v05_biased_sealed.json`.
3. **PyPI Packaging, GitHub Actions CI/OIDC Release & arXiv Preprint Bundle:** Clean wheel/sdist packaging (`pyproject.toml`, `.github/workflows/ci.yml`, `.github/workflows/release-pypi.yml`) plus updated camera-ready PDF (`paper/seamforge_v05_paper.pdf`) and arXiv source bundle (`paper/arxiv_seamforge_v05.tar.gz`).

SeamForge closes the formal-to-physical seam across **four physical sciences (five live solver suites + multi-grid FVM/OpenFOAM runner, 96 unseen arena OOD specs + 14 compressible symmetry-breaking OOD specs)** through **Dual-Oracle Epistemic Inversion**:

1. **Formal Pre-Screen (Tier A/B):** A Lean 4.12.0 + Mathlib library (**`73` static theorems across `8` modules** plus **`25` dynamically emitted discovery theorems**; `0 sorry`, `0` warnings, `0` custom axioms) paired with Z3 `5.5.0` `QF_NRA` screens candidate designs against base laws and active obstruction certificates.
2. **Instrument-Qualified Physical Oracles (Tier C):** Unmodified local solvers evaluate candidates under mandatory convergence/invariance gating (`h -> h/2` or `h, h/2, h/4` Roache `GCI_fine` mesh refinement, nonlinear residual, conservation balance, or `R -> R + 2` syndrome-round invariance):
   - **Suite 1a (`solid_mechanics` & `symmetry_retraction`):** 2D plane-stress incompressible Neo-Hookean Q4 FEM plus condensed plane-stress compressible Yeoh-Neo-Hookean Q4 FEM (`4x4` cut-cell fractions, `J_3 in [1.07, 1.29]`, aligned with `ASME V&V 10/40`).
   - **Suite 1b (`cantilever_beam`):** Native 3D industrial CalculiX `ccx 2.23` (`C3D20R`, aligned with `CMH-17` / `NASA-STD-7009`).
   - **Suite 2 (`nonlinear_photonics`):** 1D full-wave nonlinear Maxwell-Helmholtz (sub-slab TMM) + P1 heat BVP (aligned with `IEEE 802.3dj` / `OCP Open Silicon Photonics`).
   - **Suite 3 (`thermo_fluids` & `openfoam_native`):** 2D developing incompressible Navier-Stokes + strictly conservative FVM Arrhenius-viscosity energy PDE (`ASHRAE W17-W+` / `OCP UQD v2.0`) plus 3-grid 2nd-order staggered MAC FVM / OpenFOAM `icoFoam` case runner (`ASME V&V 20`).
   - **Suite 4 (`qldpc_hooks`):** Circuit-level `Stim 1.16.0` exact DEM hook-error verification across IBM Bivariate Bicycle (BB) qLDPC (`[[72,12,6]]` to 576-qubit `[[288,12,18]]`, Bravyi et al. *Nature* 2024) and rotated surface codes (`d = 3..11`), paired with native C++17 `PinForge-CavityOSD` (`PFv13-Fast`) and `PyMatching 2.4.0` decoding showdowns audited against `tropidist` (`arXiv:2611.08247`).
3. **Automated SI Dimensional-Matrix Nullspace Discovery & Time-Ordered Hook Kernels:**
   - `seamforge/synthesis/dimensional_discovery.py` computes exact rational Buckingham-Pi bases via `sympy.Matrix(D).nullspace()` (`arXiv:2509.13142`) with **zero hardcoded domain or material logic** inside the discovery core, scores `2,711` competing monomial, additive, and decoy candidates (`163` decoys) across all 4 continuum suites, and emits live Lean 4.12 modules verified by the 5-layer firewall + `VacQ`.
   - For qLDPC circuits, time-ordered `Pi_hook_TO(X, t_Z)` (`ker(H_Z E_H) cap ker(M_same)`) drops optimal-schedule false rejects against `tropidist`'s 8,496-schedule ground truth from `49.53%` (`212/428`) down to **`0.00%` (`0/428`)** at **`100.0%`** rejection precision.
4. **5-Layer Faithfulness & Anti-Gaming Firewall:** Frozen-specification Lean Comparator (L1), Two-Phase Z3 `SAT -> UNSAT` + live Lean opaque `VacQ` goal replacement (L2), static semantics and dimensional linter (L3), SymPy symbolic roundtrip and numerical boundary probing (L4), and cross-family adversarial veto (L5).
5. **Hash-Committed Prospective Boundary Validation:** Pre-commits a SHA-256 + Ed25519 manifest of unseen boundary-straddling points before querying the qualified oracle.
6. **Append-Only Retraction, Monotonic Non-Harm Gate, Salvage Ledger & Cryptographic Sealing:** When new Tier-C physics breaks a promoted 1st-order law (e.g., compressible Yeoh-Neo-Hookean elastomers breaking v0.2's incompressible law), `SalvageLedger` logs an append-only `RETRACTED_SIMILARITY_BROKEN` event, synthesizes and proves a 2nd-order Lean 4 theorem (`SymmetryRetraction.lean`), verifies `0.0%` regression on the original manifold, and seals all artifacts offline via pure-stdlib RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle trees.

![SeamForge Verified Benchmarks and Drop-In Lab CLI Suite](docs/images/seamforge_cli_benchmarks.jpg)

## Verified Live Results (SeamForge v0.5.0)

All results below executed natively on Apple M1 Pro (`arm64`, Lean `4.12.0` + Mathlib, Z3 `5.5.0`, CalculiX `ccx 2.23`, `Stim 1.16.0`, SymPy `1.14.0`, Numba/SciPy) with **0 failures, 0 Lean warnings, 0 ruff errors, 0 mocks, `41/41` pytest passing (`28` v0.2/v0.3 + `7` v0.4 + `6` v0.5 live CFD & biased/coherent qLDPC tests), and `43/43` archived Ed25519 + RFC 6962 Merkle receipts verified offline**.

### 1. Executive Scorecard

| Verification / Benchmark Pillar | Measured Live v0.5.0 Result | Sealed Artifact |
| :-- | :-- | :-- |
| **Lean 4.12.0 + Mathlib Library** | **`73`** static theorems across `8` modules (`+ 25` dynamic discovered thms); **`0 sorry`**, **`0` warnings**, **`0` custom axioms** | `benchmarks/results/v03_symbolic_and_retraction_sealed.json` |
| **Full Live Pytest Suite (`tests/`)** | **`41/41 PASSED`** (`0` failures: `17` v0.2 + `6` v0.3 + `5` v0.3 CLI + `7` v0.4 wrappers + `6` v0.5 multi-grid CFD & biased/coherent qLDPC) | `tests/` |
| **v0.5.0 Multi-Grid CFD & OpenFOAM Runner (`run-cfd`)** | 3-grid (`16x16/32x32/64x64`, `built_in_fvm_reference` or native `icoFoam` on PATH) piped into `wrap_openfoam`: **Cavity Re=100** `GCI_fine = 0.0223 < 0.03` (`psi_max = 0.1031` vs Ghia `0.1034`, `p_obs = 1.58-1.86`, `Tier C`); **Poiseuille Re=40** `GCI_fine = 0.0028 < 0.03` (`u_exit = 1.4988` vs `1.5000`, `p_obs = 1.994`, `Tier C`); **CFL-unstable (`dt=0.25`)** `Co_max = 3.16..75.11`, `GCI_fine = 0.2687`, quarantined `Tier D` (`exit_code=1`) | `tests/test_v05_cfd_biased.py` |
| **v0.5.0 600,000-Shot Biased & Coherent qLDPC Showdown** | 15 regimes (`eta in {1, 10, 100}`, `theta in {0.02, 0.04}`) across `bb_72` (`20k`/arm), `bb_108` (`10k`/arm), `gross_144` (`10k`/arm) in CSS X-memory (`L_X`): `SEAMFORGE_V03_OPT` achieves **`15/15`** nominal reductions (`1.12x-2.03x`) & **`6/15`** Holm-significant wins vs `PINFORGE_DEFAULT` (`0` losses; `IBM_BRAVYI` `5/15` Holm wins) and **`0/15/0`** Holm statistical parity vs `IBM_BRAVYI`; exposes `2.5x-10.3x` Z-bias (`eta=100`) & `4.2x-16.4x` coherent (`theta=0.04`) `p_L` amplification across standard CX schedules | `benchmarks/results/qldpc_v05_biased_sealed.json` |
| **v0.4.0 Drop-In Industrial Wrappers & Stim Noise Audits** | `wrap-openfoam` (ASME V&V 20 Roache `GCI_fine`), `audit-abaqus` (ASME V&V 10 `.sta`/`.msg`/`.dat`), `audit-stim` (`uniform`, `si1000`, Z-biased `eta`, Pauli-twirled coherent `sin^2(theta/2)`, Lean 4 witness verified Tier A by `audit-lean`) | `tests/test_v04_wrappers.py` |
| **v0.3.0 1,350,000-Shot qLDPC Showdown (`Uniform` vs `SI1000`)** | `BLOCK_CERT`, `V03_OPT` (`d=6/10/11`), and `IBM_BRAVYI_NATURE2024` (`d=6/8/10`) all achieve Holm-significant **`1.27x-5.90x`** `p_L` cuts vs `PINFORGE_DEFAULT`; `tropidist` 8,496-schedule census shows `Pi_hook_TO` cuts optimal-schedule false rejects from `49.53%` (`212/428`) to **`0.00%` (`0/428`)** at **`100.0%`** precision | `benchmarks/results/qldpc_v03_showdown_sealed.json` |
| **Automated SI Nullspace Discovery & Compressible Retraction** | `0` hardcoded domain rules; **`2,711`** candidates (`163` decoys) across `71` OOD specs -> **`0.0%` FP (`0/36`)**, `94.7%` Recall (`36/38`), `4/4` live Firewall+`VacQ` PASS; compressible Yeoh-Neo-Hookean retraction (`14/14` Tier-C, `J_3 in [1.07, 1.29]`): `50.0%` -> **`0.0%` FP / `100.0%` Recall** with **`0.0%` Non-Harm Regression** on all `18` original incompressible OOD specs | `benchmarks/results/v03_symbolic_and_retraction_sealed.json` |
| **5-Suite OOD Prestige Arena (`96` unseen specs) & `FormalGen` Closure** | Arm A FP **`44.8%` (`43/96`)** -> Arm F **`0.0%` (`0/53`)**, Recall **`100.0%` (`53/53`)**, Seq. Success **`100.0%` (`96/96`)**, Calls **`336`** vs `378/442/386`; closes both MIT `FormalGen` Pass-4 seams (**F1** `ccx 2.23` `-27.5%` -> Timoshenko `+0.56%`; **F3** Q4 FEM `c=0.66` / `100.88 MPa` -> both redesigns Tier C PASS) | `arena_6arm_ood_sealed.json`, `formalgen_seam_closure_sealed.json` |
| **Z3-`unknown` Ablation, Firewall & Quarantine** | **`7/7`** Z3 `5.5.0` timeouts vs **`7/7`** Lean `4.12.0` `PROVED`; **`24/24` (`100.0%`)** gaming attacks caught (`0.0%` FP); **`20/20` (`100.0%`)** injected faults quarantined Tier D (`0` leaks) | `z3_unknown_ablation`, `firewall_24_mutation`, `coarse_mesh_quarantine` |
| **Cryptographic Receipts (`RFC 8032` + `RFC 6962`)** | **`43/43`** archived sealed JSONs, pre-commit manifests, and append-only ledgers verified `VALID` offline | `benchmarks/results/` |

### 2. High-Power Biased-Noise (`eta = 1, 10, 100`) & Coherent-Twirl (`theta = 0.02, 0.04`) qLDPC Showdown (`600,000` Live Shots)

All 15 regimes ran live on `Stim 1.16.0` + 8-thread native C++17 `PinForge-CavityOSD` (`PFv13-Fast`) in the synchronized 6-round CSS X-memory basis (`L_X`, X-check DEM), which is directly exposed to Z-type faults and represents the limiting memory sector under Z-bias and coherent Z-over-rotation (`benchmarks/results/qldpc_v05_biased_sealed.json`). Exact two-sided Fisher p-values and 30-test family Holm-Bonferroni FWER-adjusted p-values are reported honestly (including ties).

| Code (`R=6`, `p`, shots/arm) | Noise Regime | `PINFORGE_DEFAULT` (`p_L`) | `IBM_BRAVYI` (`p_L`) | `SEAMFORGE_V03_OPT` (`p_L`) | `V03` vs `DEF` (Fold / `p_holm` / Verdict) | `V03` vs `IBM` (Fold / `p_holm`) |
| :-- | :-- | --: | --: | --: | :-- | :-- |
| `bb_72` (`0.002`, `20k`) | `eta = 1` (isotropic) | `1.105%` (`221`) | `0.675%` (`135`) | **`0.545%`** (`109`) | **`2.03x`** / `1.53e-08` / **win** | `1.24x` / `1.00` (tie) |
| `bb_72` (`0.002`, `20k`) | `eta = 10` (Z-bias) | `2.235%` (`447`) | `1.425%` (`285`) | **`1.420%`** (`284`) | **`1.57x`** / `3.17e-08` / **win** | `1.00x` / `1.00` (tie) |
| `bb_72` (`0.002`, `20k`) | `eta = 100` (Z-bias) | `2.780%` (`556`) | `1.765%` (`353`) | **`1.745%`** (`349`) | **`1.59x`** / `1.05e-10` / **win** | `1.01x` / `1.00` (tie) |
| `bb_72` (`0.002`, `20k`) | `theta = 0.02` (coh) | `1.815%` (`363`) | `1.030%` (`206`) | **`1.005%`** (`201`) | **`1.81x`** / `1.81e-10` / **win** | `1.02x` / `1.00` (tie) |
| `bb_72` (`0.002`, `20k`) | `theta = 0.04` (coh) | `4.680%` (`936`) | **`3.600%`** (`720`) | `3.635%` (`727`) | **`1.29x`** / `4.02e-06` / **win** | `0.99x` / `1.00` (tie) |
| `bb_108` (`0.003`, `10k`) | `eta = 1` (isotropic) | `0.310%` (`31`) | `0.320%` (`32`) | **`0.230%`** (`23`) | `1.35x` / `1.00` (tie) | `1.39x` / `1.00` (tie) |
| `bb_108` (`0.003`, `10k`) | `eta = 10` (Z-bias) | `1.200%` (`120`) | `0.950%` (`95`) | **`0.870%`** (`87`) | `1.38x` / `0.402` (`p_raw=0.025`, tie) | `1.09x` / `1.00` (tie) |
| `bb_108` (`0.003`, `10k`) | `eta = 100` (Z-bias) | `1.690%` (`169`) | `1.310%` (`131`) | **`1.270%`** (`127`) | `1.33x` / `0.276` (`p_raw=0.016`, tie) | `1.03x` / `1.00` (tie) |
| `bb_108` (`0.003`, `10k`) | `theta = 0.02` (coh) | `0.700%` (`70`) | `0.550%` (`55`) | **`0.430%`** (`43`) | `1.63x` / `0.249` (`p_raw=0.014`, tie) | `1.28x` / `1.00` (tie) |
| `bb_108` (`0.003`, `10k`) | `theta = 0.04` (coh) | `2.950%` (`295`) | `2.320%` (`232`) | **`1.990%`** (`199`) | **`1.48x`** / `2.84e-04` / **win** | `1.17x` / `1.00` (tie) |
| `gross_144` (`0.003`, `10k`) | `eta = 1` (isotropic) | `0.170%` (`17`) | `0.130%` (`13`) | **`0.090%`** (`9`) | `1.89x` / `1.00` (tie) | `1.44x` / `1.00` (tie) |
| `gross_144` (`0.003`, `10k`) | `eta = 10` (Z-bias) | `0.660%` (`66`) | **`0.550%`** (`55`) | `0.590%` (`59`) | `1.12x` / `1.00` (tie) | `0.93x` / `1.00` (tie) |
| `gross_144` (`0.003`, `10k`) | `eta = 100` (Z-bias) | `1.120%` (`112`) | `0.960%` (`96`) | **`0.930%`** (`93`) | `1.20x` / `1.00` (tie) | `1.03x` / `1.00` (tie) |
| `gross_144` (`0.003`, `10k`) | `theta = 0.02` (coh) | `0.290%` (`29`) | `0.310%` (`31`) | **`0.240%`** (`24`) | `1.21x` / `1.00` (tie) | `1.29x` / `1.00` (tie) |
| `gross_144` (`0.003`, `10k`) | `theta = 0.04` (coh) | `1.810%` (`181`) | `1.540%` (`154`) | **`1.480%`** (`148`) | `1.22x` / `1.00` (`p_raw=0.075`, tie) | `1.04x` / `1.00` (tie) |

**Honest takeaway:** Across all 15 regimes (`600,000` shots), `SEAMFORGE_V03_OPT` outperforms `PINFORGE_DEFAULT` nominally in `15/15` regimes (`6/15` Holm-significant wins, `0` losses) and matches `IBM_BRAVYI_NATURE2024` statistically (`0` wins / `15` ties / `0` losses, nominally lower in `13/15`). Crucially, strong Z-bias (`eta = 100`) amplifies X-memory `p_L` by `2.5x-10.3x` and coherent over-rotation (`theta = 0.04`) amplifies `p_L` by `4.2x-16.4x` across all three standard-CX schedules, compressing schedule-only fold gains and highlighting the need for bias-preserving gates or Clifford-deformed BB codes under heavy Z-bias.

### 3. Top-Level Sealed Cryptographic Receipts (`43/43 VALID`)

Pinned Ed25519 project public key:  
`6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13`

| Artifact (`benchmarks/results/`) | Type | Leaves | RFC 6962 Merkle Root (SHA-256) | Payload SHA-256 |
| :-- | :-- | :--: | :-- | :-- |
| `qldpc_v05_biased_sealed.json` | `qldpc_v05_biased_showdown` (`v0.5.0`) | 15 | `05c648d88d6ad0830af5d19308a491c9ae891c246eaa4980a04203fc977768c0` | `e0d5262be75cffc4c9a85bd73a0dd4aa95f3fed588b4abb74e32e7a299ba5260` |
| `arena_master_manifest_sealed.json` | `arena_master_manifest` (`v0.3.0`) | 11 | `8c8c67d0088b4aa87b41c5d64b9512e83971dedf2342bffb3694e7771331f61b` | `51a77153c93aa6ca47cde0e5158ce0213db6c5e5a359424ee3cc0d01c3b3d03f` |
| `qldpc_v03_showdown_sealed.json` | `qldpc_v03_showdown` | 8 | `ac8f52ac3cf972b25dc4df293a31c9017314445ab1e052bcc261e843ba346888` | `73428c1662e835fa5046137246648201888a8cd3d789fd2b45e6862ca426d542` |
| `v03_symbolic_and_retraction_sealed.json` | `v03_symbolic_and_retraction` | 7 | `342cf7c3e4865ea03d5b45e6b3b79bcb5317702030547238c2cb17292cbdd3af` | `533a423dc5676a3f2e8167c3a7da72224e1146218393a40167bb2d7a5df30497` |
| `arena_6arm_ood_sealed.json` | `arena_6arm_ood_matrix` | 10 | `51a88d96ef839d6eabb9f6ded1978cbd01f10fc2a9cdd34999ed305c4a0636fd` | `7c9d3cac705116c977571082bfa098f1b0d600141fae1723b9f1f5a877edaeff` |
| `formalgen_seam_closure_sealed.json` | `formalgen_seam_closure` | 8 | `f5ddaf9ab1a4725ecde0a640bab538f87bf1aaf090d458f9ba7aa1114e01d7d8` | `07a3494112e83d7c433fee507e9da63ef9aa063fcdb3e31407379bcf86140ffea` |
| `firewall_24_mutation_sealed.json` | `firewall_24_mutation_suite` | 11 | `9566b69e4a92017f08ed26b711e8fcf6288afdf4ca893e1f336cb7b62cc2ff38` | `0d3a6fb43459bea2245af871ad3d8d7100317d60b92740ea3d52ad7989ffca86` |
| `z3_unknown_ablation_sealed.json` | `z3_unknown_ablation` | 10 | `6e68f56f00dc004b59111a8d972dff453d0e87596c5ebdef479cd6b4c4abc20d` | `b526aac4e37e8b1de7c6b1bbe9e8c2401f75e6e5b6dff1ba471b7c9958c7bb7f` |
| `coarse_mesh_quarantine_sealed.json` | `coarse_mesh_quarantine` | 4 | `4b3a9ea35a9fa2509894ee67762d2e8c6e57d08edabdc408aa13837f5c41dae4` | `995ee53074f5d45d8fd19777ff814c97b16e4cb17cbf5522ea8d927620746877` |

## Repository Layout

```text
seamforge/
├── .github/workflows/
│   ├── ci.yml                          # Ruff lint + fast/CLI pytest + build/twine + wheel smoke CI
│   └── release-pypi.yml                # PyPI OIDC Trusted Publisher workflow on GitHub Release
├── docs/images/
│   ├── seamforge_architecture.jpg      # 4-zone formal-to-physical architecture schematic
│   └── seamforge_cli_benchmarks.jpg    # Verified benchmarks and drop-in CLI suite overview
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.12.0
│   ├── lakefile.lean                   # Pinned mathlib4 @ v4.12.0
│   └── SeamForge/                      # 8 modules, 73 static Lean 4.12 theorems (0 sorry, 0 warnings)
├── seamforge/
│   ├── solvers/                        # v0.5.0 multi-grid FVM / native OpenFOAM icoFoam case runner
│   ├── physics/                        # 5 physical oracles (Q4 FEM, CalculiX 2.23, Photonics, 2D NS, Stim qLDPC)
│   ├── firewall/                       # 5-Layer Faithfulness Firewall (Comparator, Z3 Two-Phase + VacQ, Linter, Audit)
│   ├── synthesis/                      # DimensionalNullspaceDiscoverer, symmetry_retraction, Buckingham-Pi, Compiler
│   ├── salvage/                        # Append-only hash-chained SalvageLedger, retraction & Non-Harm Gate
│   ├── receipts/                       # Pure-stdlib RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle sealing
│   ├── benchmarks/                     # run_arena.py, run_qldpc_v03_showdown.py, run_qldpc_biased_v05.py
│   ├── cli.py                          # `seamforge` CLI entrypoint (pipeline + 6 drop-in scientific tools)
│   └── tools.py                        # Universal drop-in audit tools (`audit-lean`, `audit-stim`, `wrap-ccx`, `wrap-openfoam`, `audit-abaqus`)
├── tests/                              # 41 live unit, hardening & end-to-end pytest checks
├── benchmarks/
│   ├── ARENA_REPORT.md                 # Full live arena report & honest caveats
│   └── results/                        # 43 Ed25519 + Merkle-sealed benchmark JSONs, manifests & ledgers
├── paper/
│   ├── seamforge_paper.tex             # Camera-ready LaTeX manuscript (SeamForge v0.5.0)
│   ├── seamforge_v05_paper.pdf         # Compiled camera-ready v0.5.0 PDF
│   ├── arxiv_seamforge_v05.tar.gz      # Clean arXiv source submission tarball
│   ├── generate_figures.py             # Deterministic vector figure generator
│   └── figures/                        # 5 vector PDF figures embedded in the manuscript
├── REPRODUCIBILITY.md                  # Deterministic reproduction & verification runbook
├── CITATION.cff                        # Machine-readable citation metadata (v0.5.0)
└── LICENSE                             # Apache-2.0
```

## Quickstart

Full environment setup and checksum verification steps are documented in [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

```bash
# 1. Install SeamForge (clean Python 3.11+ wheel / editable dev install)
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[dev]"

# 2. (Optional, for full Lean 4 + CalculiX suite) Build Lean 4.12 + CalculiX ccx 2.23
cd lean && lake exe cache get && lake build && cd ..
pixi install

# 3. Run all 41 live unit, hardening, wrapper, CFD & qLDPC tests
.venv/bin/pytest -v tests/

# 4. Run Ruff lint and verify all 43 archived Ed25519 + RFC 6962 Merkle receipts offline
ruff check seamforge tests
.venv/bin/seamforge verify-receipts \
  --public-key 6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13 \
  benchmarks/results/*_sealed.json

# 5. Recompile camera-ready SeamForge v0.5.0 PDF
tectonic --outdir paper paper/seamforge_paper.tex
```

### Universal Drop-In Scientific CLI Tools (Run on Your Own Files)

Any external research group or engineering lab can run SeamForge v0.5.0 directly on arbitrary local `.lean` files, `.stim` circuits, CalculiX `.inp` decks, OpenFOAM cases, Abaqus/CalculiX `.sta`/`.msg`/`.dat` solver logs, or live 3-grid CFD studies, emit machine-readable JSON (`--json`), and seal offline-verifiable Ed25519 + RFC 6962 Merkle receipts (`--seal`).

```bash
# 1. Run a live 3-grid (16x16/32x32/64x64) laminar CFD benchmark (native icoFoam if on PATH,
#    or built_in_fvm_reference) directly into wrap-openfoam ASME V&V 20 Roache GCI qualification
.venv/bin/seamforge run-cfd --case cavity --reynolds 100 --grids 16,32,64 --gci-tol 0.03 --seal cfd_cavity_receipt.json
.venv/bin/seamforge run-cfd --case poiseuille --reynolds 40 --grids 16,32,64 --gci-tol 0.03 --seal cfd_poiseuille_receipt.json
# CFL-unstable control (exits 1, Tier D quarantined):
.venv/bin/seamforge run-cfd --case cavity --dt 0.25 --end-time 2.5

# 2. Audit any external .lean file or directory (5-layer Firewall, #print axioms, opaque VacQ, --frozen-spec)
.venv/bin/seamforge audit-lean path/to/Proofs.lean \
  --frozen-spec path/to/FrozenSpec.lean \
  --seal lean_audit_receipt.json

# 3. Audit any external QEC .stim circuit under native, uniform, SI1000, Z-biased (eta = p_Z/p_X),
#    or Pauli-twirled coherent Z-over-rotation (p_Z = sin^2(theta/2)) noise + Lean 4 witness emission
.venv/bin/seamforge audit-stim path/to/circuit_R6.stim \
  --code-distance 6 \
  --fine-circuit path/to/circuit_R8.stim \
  --noise-model biased \
  --bias-eta 100 \
  --emit-lean stim_witness.lean \
  --seal stim_biased_receipt.json

# 4. Run and ASME V&V 10 qualify any external CalculiX/Abaqus .inp deck
.venv/bin/seamforge wrap-ccx path/to/coarse.inp --fine-deck path/to/fine.inp --mesh-tol 0.05 --seal ccx_receipt.json

# 5. Audit and ASME V&V 20 qualify any external OpenFOAM case (2-grid or 3-grid Roache GCI_fine)
.venv/bin/seamforge wrap-openfoam path/to/coarse_case --medium-case path/to/med_case --fine-case path/to/fine_case --gci-tol 0.05 --seal openfoam_receipt.json

# 6. Audit any external Abaqus/CalculiX .sta, .msg, or .dat solver log
.venv/bin/seamforge audit-abaqus path/to/coarse_job.sta --fine-path path/to/fine_job.sta --mesh-tol 0.05 --seal abaqus_receipt.json

# 7. Offline verify any emitted receipt without network access
.venv/bin/seamforge verify-receipts cfd_cavity_receipt.json lean_audit_receipt.json stim_biased_receipt.json
```

All six commands exit `0` on a clean pass and `1` on any detected gaming defect, axiom leak, vacuous premise, non-deterministic detector, hook-error distance collapse (`d_circ < d_code`), coherent-floor degradation, CFL/continuity/residual stall, increment cutback, negative eigenvalue, plastic-strain/contact non-convergence, or `h -> h/2` / `GCI_fine` / `R -> R + 2` Tier-D qualification failure.

## Epistemic Scope and Honest Limitations

Consistent with `arXiv:2610.08144` (proving general natural-language-to-Lean semantic faithfulness has $\mathrm{SCI} = \infty$) and `arXiv:2611.23319` (4-tier evidence separation), SeamForge enforces a strict trust boundary:
- **Tier A (Lean 4 Kernel):** Universally certifies the synthesized dimensionless/combinatorial obstruction laws, 2nd-order compressible non-harm reductions, and zero-search pullbacks. Lean does **not** prove full 3D nonlinear PDE weak solutions or Python-to-Stim translation directly.
- **Tier B (Z3 `QF_NRA` & Symbolic/Numerical Audit):** Certifies existential witness satisfiability (Phase-1 SAT), exact SI dimensional rank-nullity (`D*B=0`), fast rational screening, and algebraic/numerical observable consistency.
- **Tier C (Instrument-Qualified Physical Solvers):** Empirically validates alignment between synthesized boundaries and unmodified continuum PDE or `Stim` DEM solvers under `h -> h/2` (`GCI_fine`) or `R -> R + 2` convergence tolerances.
- **Tier D (Quarantined Runs):** Any unconverged, CFL-unstable, coarse-mesh, or truncated-round run is strictly blocked from triggering Lean synthesis or law retraction.

Detailed honest caveats (including Z-bias/coherent amplification on standard-CX BB codes, higher-order weight->=3 QEC hooks beyond `Pi_hook_TO`, v0.2 `ALT_CERT`'s loss vs IBM Bravyi on `gross_144`, `nonlinear_photonics` 86.7% recall from 6 single-stack training runs, `Arm E1` vs `Arm F` single-domain parity, and upfront compilation amortization on short queues) are documented in Section 7 of [paper/seamforge_paper.tex](paper/seamforge_paper.tex) and Sections 6 and 8 of [benchmarks/ARENA_REPORT.md](benchmarks/ARENA_REPORT.md).
