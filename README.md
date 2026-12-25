# SeamForge v0.4.0

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25641705-a855f7?style=for-the-badge&logo=zenodo&logoColor=white&labelColor=0d1117)](https://doi.org/10.5281/zenodo.25641705)

**A Formal-to-Physical Counterexample-Guided Scientific Compiler Across Continuum Physics and Fault-Tolerant Quantum Codes**

Author: **Dico Angelo**, Independent Researcher, Metaventions AI (ORCID: [`0009-0001-6291-7311`](https://orcid.org/0009-0001-6291-7311))  
License: [Apache-2.0](LICENSE) | Citation: [CITATION.cff](CITATION.cff) | Dispatch: [The Convergence Horizon Issue #013](https://horizon.metaventionsai.com/horizon/2026-12-25-seamforge-v03-closing-formal-physical-seam) | Manuscript: [paper/seamforge_paper.tex](paper/seamforge_paper.tex) ([PDF](paper/seamforge_v03_paper.pdf)) | Arena Report: [benchmarks/ARENA_REPORT.md](benchmarks/ARENA_REPORT.md) | Reproduction Runbook: [REPRODUCIBILITY.md](REPRODUCIBILITY.md)

## Overview

Reduced analytical and algebraic laws verified in interactive theorem provers routinely pass kernel typechecking while failing when evaluated in unmodified nonlinear continuum or circuit-level physical simulators (`Lean PASS / Physical Simulator FAIL`). Late-2026 systems such as MIT `FormalGen` (`arXiv:2611.41809`), `fracture_lean` (`arXiv:2612.13267`), and Google DeepMind `formal-quantum-computation` (`arXiv:2611.09822`, Section 3 outlook on extending formal verification to quantum error-correcting codes and syndrome-extraction schedules) expose this exact seam. Across commercial CAE/EDA (Synopsys/Ansys, Cadence, Siemens/Altair, COMSOL) and AI-physics surrogate platforms (PhysicsX, Neural Concept, Luminary Cloud), formal verification stays confined to digital RTL while continuum surrogates ship without machine-checked physical proof certificates.

**SeamForge v0.4.0** builds directly on the verified v0.3.0 compiler and arena foundation (detailed in [*The Convergence Horizon* Issue #013](https://horizon.metaventionsai.com/horizon/2026-12-25-seamforge-v03-closing-formal-physical-seam)) and expands the universal drop-in CLI suite to **five standalone scientific audit tools** covering Lean 4 proofs, Stim 1.16.0 QEC circuits (with Z-biased noise `eta = p_Z/p_X` and Pauli-twirled coherent Z-over-rotation `p_Z = sin^2(theta/2)` plus Lean 4 witness emission), native CalculiX `ccx 2.23` decks, OpenFOAM cases (ASME V&V 20 Roache `GCI_fine`), and Abaqus/CalculiX `.sta`/`.msg`/`.dat` solver logs (ASME V&V 10). SeamForge closes the formal-to-physical seam across **four physical sciences (five live solver suites, 96 unseen arena OOD specs + 14 compressible symmetry-breaking OOD specs)** through **Dual-Oracle Epistemic Inversion**:

1. **Formal Pre-Screen (Tier A/B):** A Lean 4.12.0 + Mathlib library (**`73` static theorems across `8` modules** plus **`25` dynamically emitted discovery theorems**; `0 sorry`, `0` warnings, `0` custom axioms) paired with Z3 `5.5.0` `QF_NRA` screens candidate designs against base laws and active obstruction certificates.
2. **Instrument-Qualified Physical Oracles (Tier C):** Unmodified local solvers evaluate candidates under mandatory convergence/invariance gating (`h -> h/2` mesh refinement, nonlinear residual, conservation balance, or `R -> R + 2` syndrome-round invariance):
   - **Suite 1a (`solid_mechanics` & `symmetry_retraction`):** 2D plane-stress incompressible Neo-Hookean Q4 FEM plus condensed plane-stress compressible Yeoh-Neo-Hookean Q4 FEM (`4x4` cut-cell fractions, `J_3 in [1.07, 1.29]`, aligned with `ASME V&V 10/40`).
   - **Suite 1b (`cantilever_beam`):** Native 3D industrial CalculiX `ccx 2.23` (`C3D20R`, aligned with `CMH-17` / `NASA-STD-7009`).
   - **Suite 2 (`nonlinear_photonics`):** 1D full-wave nonlinear Maxwell-Helmholtz (sub-slab TMM) + P1 heat BVP (aligned with `IEEE 802.3dj` / `OCP Open Silicon Photonics`).
   - **Suite 3 (`thermo_fluids`):** 2D developing incompressible Navier-Stokes + strictly conservative FVM Arrhenius-viscosity energy PDE (aligned with `ASHRAE W17-W+` / `OCP UQD v2.0`).
   - **Suite 4 (`qldpc_hooks`):** Circuit-level `Stim 1.16.0` exact DEM hook-error verification across IBM Bivariate Bicycle (BB) qLDPC (`[[72,12,6]]` to 576-qubit `[[288,12,18]]`, Bravyi et al. *Nature* 2024) and rotated surface codes (`d = 3..11`), paired with native C++17 `PinForge-CavityOSD` (`PFv13-Fast`) and `PyMatching 2.4.0` decoding showdowns audited against `tropidist` (`arXiv:2611.08247`).
3. **Automated SI Dimensional-Matrix Nullspace Discovery & Time-Ordered Hook Kernels (v0.3.0):**
   - `seamforge/synthesis/dimensional_discovery.py` computes exact rational Buckingham-Pi bases via `sympy.Matrix(D).nullspace()` (`arXiv:2509.13142`) with **zero hardcoded domain or material logic** inside the discovery core, scores `2,711` competing monomial, additive, and decoy candidates (`163` decoys) across all 4 continuum suites, and emits live Lean 4.12 modules verified by the 5-layer firewall + `VacQ`.
   - For qLDPC circuits, v0.3.0 upgrades static `Pi_hook(X)` to time-ordered `Pi_hook_TO(X, t_Z)` (`ker(H_Z E_H) cap ker(M_same)`), dropping optimal-schedule false rejects against `tropidist`'s 8,496-schedule ground truth from `49.53%` (`212/428`) down to **`0.00%` (`0/428`)** at **`100.0%`** rejection precision.
4. **5-Layer Faithfulness & Anti-Gaming Firewall:** Frozen-specification Lean Comparator (L1), Two-Phase Z3 `SAT -> UNSAT` + live Lean opaque `VacQ` goal replacement (L2), static semantics and dimensional linter (L3), SymPy symbolic roundtrip and numerical boundary probing (L4), and cross-family adversarial veto (L5).
5. **Hash-Committed Prospective Boundary Validation:** Pre-commits a SHA-256 + Ed25519 manifest of unseen boundary-straddling points before querying the qualified oracle.
6. **Append-Only Retraction, Monotonic Non-Harm Gate, Salvage Ledger & Cryptographic Sealing:** When new Tier-C physics breaks a promoted 1st-order law (e.g., compressible Yeoh-Neo-Hookean elastomers breaking v0.2's incompressible law), `SalvageLedger` logs an append-only `RETRACTED_SIMILARITY_BROKEN` event, synthesizes and proves a 2nd-order Lean 4 theorem (`SymmetryRetraction.lean`), verifies `0.0%` regression on the original manifold, and seals all artifacts offline via pure-stdlib RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle trees.

```text
  [1. Formal Screen (Lean 4.12 + Z3 QF_NRA)]
                      |
                      v (Lean PASS)
  [2. Unmodified Physical Oracle (CalculiX / Q4 FEM / Maxwell-Heat / 2D NS / Stim 1.16)]
                      |
           +==========+==========+
           |                     |
      (Tier D Fault)        (Tier C Qualified Counterexample)
           |                     |
           v                     v
  [Quarantine to Ledger]   [3. Auto SI Nullspace Discovery / Time-Ordered Hook Kernel]
                                 |
                                 v
                           [4. Rational Bound Fit -> Live Lean 4 Module
                               -> 5-Layer Anti-Gaming Firewall (L1-L5 + VacQ)]
                                 |
                                 v
                           [5. Hash-Committed Prospective Straddling Validation]
                                 |
                                 v
                           [6. Append-Only Retraction / Non-Harm Gate -> Ed25519 Seal]
                                 |
                                 +=====> (Zero-Search Promotion Back to Stage 1)
```

## Verified Live Results (SeamForge v0.4.0)

All results below executed natively on Apple M1 Pro (`arm64`, Lean `4.12.0` + Mathlib, Z3 `5.5.0`, CalculiX `ccx 2.23`, `Stim 1.16.0`, SymPy `1.14.0`, Numba/SciPy) with **0 failures, 0 Lean warnings, 0 mocks, `35/35` pytest passing (`28` v0.2/v0.3 + `7` v0.4 live CLI/wrapper tests), and `42/42` archived Ed25519 + RFC 6962 Merkle receipts verified offline alongside live v0.4 CLI receipts**.

### 1. Executive Scorecard

| Verification / Benchmark Pillar | Measured Live v0.4.0 Result | Sealed Artifact |
| :-- | :-- | :-- |
| **Lean 4.12.0 + Mathlib Library** | **`73`** static theorems across `8` modules (`+ 25` dynamic discovered thms); **`0 sorry`**, **`0` warnings**, **`0` custom axioms** | `benchmarks/results/v03_symbolic_and_retraction_sealed.json` |
| **Full Live Pytest Suite (`tests/`)** | **`35/35 PASSED`** (`0` failures: `17` v0.2 + `6` v0.3 hardening + `5` v0.3 CLI + `7` v0.4 OpenFOAM/Abaqus/biased-coherent Stim & adversarial tests) | `tests/` |
| **v0.4.0 Drop-In Industrial Wrappers & Stim Noise Audits** | `wrap-openfoam` (ASME V&V 20 2/3-grid Roache `GCI_fine`, CFL/continuity/stall Tier-D quarantine), `audit-abaqus` (ASME V&V 10 `.sta`/`.msg`/`.dat` cutbacks, SDI, negative eigenvalues, plasticity/contact quarantine), `audit-stim` (`uniform`, `si1000`, Z-biased `eta`, Pauli-twirled coherent `sin^2(theta/2)`, Dijkstra ML witness, `Pi_hook_TO`, Lean 4 witness verified Tier A by `audit-lean`) | `tests/test_v04_wrappers.py` |
| **1,350,000-Shot qLDPC Showdown (`Uniform` vs `SI1000`, Identical Layout)** | `BLOCK_CERT`, `V03_OPT` (`d=6/10/11`), and exact `IBM_BRAVYI_NATURE2024` (`d=6/8/10`) all achieve Holm-significant **`1.27x-5.90x`** `p_L` cuts vs `PINFORGE_DEFAULT`; `BLOCK`/`V03_OPT` statistically tie IBM Bravyi on `bb_72`/`gross_144` and show nominal `1.18x-1.32x` edge on `bb_108`; honest audit shows v0.2 `ALT_CERT` (`d=4/8`) loses to IBM on `gross_144` | `benchmarks/results/qldpc_v03_showdown_sealed.json` |
| **`tropidist` 8,496-Schedule Census** | Static `Pi_hook(X)` catches `48/48` (`100%`) worst hooks but falsely rejects `212/428` (`49.53%`) optimal Gross schedules; v0.3 time-ordered `Pi_hook_TO(X, t_Z)` cuts false rejects to **`0/428` (`0.00%`)** at **`100.0%`** rejection precision (`64/64`, `72/72`, `112/112`) | `benchmarks/results/qldpc_v03_showdown_sealed.json` |
| **Automated SI Nullspace Discovery (`dimensional_discovery.py`)** | `0` hardcoded domain rules; **`2,711`** candidates (`163` decoys) across `4` continuum suites (`71` OOD specs) -> **`0.0%` FP (`0/36`)**, **`94.7%` Recall (`36/38`)**, `97.2%` Acc, `4/4` live Firewall+`VacQ` PASS (`+` unseen 5th synthetic domain `0%` FP / `100%` Rec) | `benchmarks/results/v03_symbolic_and_retraction_sealed.json` |
| **Symmetry-Breaking Compressible Retraction (`SymmetryRetraction.lean`)** | `14/14` compressible OOD Tier-C (`J_3 in [1.07, 1.29]`): v0.2 breaks at **`50.0%` FP (`7/14`)** -> append-only `RETRACTED_SIMILARITY_BROKEN` (`seq=16`) -> `12` Lean thms + `2,810`-cand auto-discovery -> **`0.0%` FP / `100.0%` Recall** on compressible OOD and **`0.0%` Non-Harm Regression** on all `18` original incompressible OOD specs | `benchmarks/results/v03_symbolic_and_retraction_sealed.json` |
| **5-Suite OOD Prestige Arena (`96` unseen specs)** | Arm A FP **`44.8%` (`43/96`)** -> Arm F **`0.0%` (`0/53`)**, Recall **`100.0%` (`53/53`)**, Seq. Success **`100.0%` (`96/96`)**, Calls **`336`** (`2.25`/target post-init) vs Arm B `378`, Arm C `442`, Arm D `386` | `benchmarks/results/arena_6arm_ood_sealed.json` |
| **MIT `FormalGen` Pass-4 Seam Closure (`F1` & `F3`)** | **F1 (`ccx 2.23`):** `0.7252 / chi_A = 0.9575 < 1` -> Timoshenko **`+0.56%`** (`Tier C PASS`). **F3 (Q4 FEM):** `c = 0.66`, `100.88 MPa` -> Compliant Elastomer (`4.00/15.0 MPa`) and Staged Sheath (`4.21/7.9 MPa`) both `Tier C PASS` | `benchmarks/results/formalgen_seam_closure_sealed.json` |
| **4-Domain Z3-`unknown` Ablation, Firewall & Quarantine** | **`7/7`** Z3 `5.5.0` timeouts vs **`7/7`** Lean `4.12.0` `PROVED` (`CTRL-1` `17.0 ms`); **`24/24` (`100.0%`)** gaming attacks caught (`0.0%` FP); **`20/20` (`100.0%`)** injected faults quarantined Tier D (`0` leaks) | `z3_unknown_ablation`, `firewall_24_mutation`, `coarse_mesh_quarantine` |
| **Cryptographic Receipts (`RFC 8032` + `RFC 6962`)** | **`42/42`** sealed JSONs, prospective pre-commit manifests, and append-only ledgers verified `VALID` offline | `benchmarks/results/arena_master_manifest_sealed.json` |

### 2. Top-Level Sealed Cryptographic Receipts (`42/42 VALID`)

Pinned Ed25519 arena public key:  
`6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13`

| Artifact (`benchmarks/results/`) | Type | Leaves | RFC 6962 Merkle Root (SHA-256) | Payload SHA-256 |
| :-- | :-- | :--: | :-- | :-- |
| `arena_master_manifest_sealed.json` | `arena_master_manifest` (`v0.3.0`) | 11 | `8c8c67d0088b4aa87b41c5d64b9512e83971dedf2342bffb3694e7771331f61b` | `51a77153c93aa6ca47cde0e5158ce0213db6c5e5a359424ee3cc0d01c3b3d03f` |
| `qldpc_v03_showdown_sealed.json` | `qldpc_v03_showdown` | 8 | `ac8f52ac3cf972b25dc4df293a31c9017314445ab1e052bcc261e843ba346888` | `73428c1662e835fa5046137246648201888a8cd3d789fd2b45e6862ca426d542` |
| `v03_symbolic_and_retraction_sealed.json` | `v03_symbolic_and_retraction` | 7 | `342cf7c3e4865ea03d5b45e6b3b79bcb5317702030547238c2cb17292cbdd3af` | `533a423dc5676a3f2e8167c3a7da72224e1146218393a40167bb2d7a5df30497` |
| `arena_6arm_ood_sealed.json` | `arena_6arm_ood_matrix` | 10 | `51a88d96ef839d6eabb9f6ded1978cbd01f10fc2a9cdd34999ed305c4a0636fd` | `7c9d3cac705116c977571082bfa098f1b0d600141fae1723b9f1f5a877edaeff` |
| `formalgen_seam_closure_sealed.json` | `formalgen_seam_closure` | 8 | `f5ddaf9ab1a4725ecde0a640bab538f87bf1aaf090d458f9ba7aa1114e01d7d8` | `07a3494112e6d7c433fee507e9da63ef9aa063fcdb3e31407379bcf86140ffea` |
| `firewall_24_mutation_sealed.json` | `firewall_24_mutation_suite` | 11 | `9566b69e4a92017f08ed26b711e8fcf6288afdf4ca893e1f336cb7b62cc2ff38` | `0d3a6fb43459bea2245af871ad3d8d7100317d60b92740ea3d52ad7989ffca86` |
| `z3_unknown_ablation_sealed.json` | `z3_unknown_ablation` | 10 | `6e68f56f00dc004b59111a8d972dff453d0e87596c5ebdef479cd6b4c4abc20d` | `b526aac4e37e8b1de7c6b1bbe9e8c2401f75e6e5b6dff1ba471b7c9958c7bb7f` |
| `coarse_mesh_quarantine_sealed.json` | `coarse_mesh_quarantine` | 4 | `4b3a9ea35a9fa2509894ee67762d2e8c6e57d08edabdc408aa13837f5c41dae4` | `995ee53074f5d45d8fd19777ff814c97b16e4cb17cbf5522ea8d927620746877` |

## Repository Layout

```text
seamforge/
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.12.0
│   ├── lakefile.lean                   # Pinned mathlib4 @ v4.12.0
│   └── SeamForge/
│       ├── Prelude.lean                # Selective Mathlib imports + zero-search combinators (5 thms)
│       ├── SolidMechanics.lean         # FormalGen Pass-4, F1 Timoshenko, F3 Neo-Hookean (16 thms)
│       ├── SymmetryRetraction.lean     # v0.3 Compressible Yeoh-Neo-Hookean retraction & non-harm (12 thms)
│       ├── NonlinearPhotonics.lean     # DBR/Fabry-Perot + Kerr/TPA/thermo-optic/breakdown (8 thms)
│       ├── ThermoFluids.lean           # Hagen-Poiseuille + Shah-London + Graetz-Leveque + Arrhenius (9 thms)
│       ├── QLDPCHooks.lean             # Domain 4 Finset hook-collapse & exponential suppression (13 thms)
│       ├── NonlinearAblation.lean      # 7 universal transcendental/inductive Z3-unknown cases (7 thms)
│       └── Sanity.lean                 # Minimal kernel smoke checks (3 thms)
├── seamforge/
│   ├── physics/                        # 5 physical oracles (Q4 FEM, CalculiX 2.23, Photonics, 2D NS, Stim qLDPC) & Qualification Gate
│   ├── firewall/                       # 5-Layer Faithfulness Firewall (Comparator, Z3 Two-Phase + VacQ, Linter, Audit, 24-Attack Suite)
│   ├── synthesis/                      # DimensionalNullspaceDiscoverer, symmetry_retraction, Buckingham-Pi, Prospective validator, Compiler
│   ├── salvage/                        # Append-only hash-chained SalvageLedger, retraction events & Monotonic Non-Harm Gate
│   ├── receipts/                       # Pure-stdlib RFC 8032 Ed25519 + RFC 6962 SHA-256 Merkle sealing & verification
│   ├── benchmarks/                     # run_arena.py (5-suite OOD arena) & run_qldpc_v03_showdown.py (1.35M-shot + tropidist)
│   ├── cli.py                          # `seamforge` CLI entrypoint (pipeline + 5 universal drop-in tools)
│   └── tools.py                        # Universal drop-in audit utilities (`audit-lean`, `audit-stim`, `wrap-ccx`, `wrap-openfoam`, `audit-abaqus`)
├── tests/                              # 35 live unit & end-to-end pytest checks (17 v0.2 + 6 v0.3 + 5 v0.3 CLI + 7 v0.4 wrappers)
├── benchmarks/
│   ├── ARENA_REPORT.md                 # Full live v0.2 + v0.3 arena report & honest caveats (Section 8)
│   └── results/                        # 42 Ed25519 + Merkle-sealed benchmark JSONs, manifests & ledgers
├── paper/
│   ├── seamforge_paper.tex             # Camera-ready LaTeX manuscript (SeamForge v0.3.0)
│   ├── seamforge_v03_paper.pdf         # Compiled camera-ready PDF
│   ├── generate_figures.py             # Deterministic vector figure generator reading strictly from sealed JSONs
│   └── figures/                        # 5 vector PDF figures embedded in the manuscript
├── REPRODUCIBILITY.md                  # Deterministic reproduction & verification runbook
├── CITATION.cff                        # Machine-readable citation metadata (v0.4.0)
└── LICENSE                             # Apache-2.0
```

## Quickstart

Full environment setup and checksum verification steps are documented in [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

```bash
# 1. Build the Lean 4.12.0 + Mathlib formal library (73 static theorems across 8 modules)
cd lean && lake exe cache get && lake build && cd ..

# 2. Install isolated CalculiX ccx 2.23 via pixi and Python environment via uv
pixi install
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -e ".[dev]"

# 3. Run all 35 live unit, hardening & universal CLI tests (v0.2 + v0.3 + v0.4)
.venv/bin/pytest -v tests/

# 4. Run the 5-layer Firewall 24-attack mutation suite and 7/7 Z3-unknown ablation
.venv/bin/seamforge verify-firewall --run-mutations --run-z3-ablation

# 5. Offline verify all 42 sealed JSON receipts, pre-commit manifests, and salvage ledgers
.venv/bin/seamforge verify-receipts \
  --public-key 6505d6d1d9afe9dea1f0293ac63a87f328f8903a718056ea70b2b5971b92df13 \
  benchmarks/results/*_sealed.json

# 6. Regenerate all 5 vector PDF figures & compile camera-ready SeamForge v0.3.0 PDF
.venv/bin/python paper/generate_figures.py
tectonic --outdir paper paper/seamforge_paper.tex
```

### Universal Drop-In CLI Tools (Run on Your Own Files)

Any external research group or engineering lab can run SeamForge v0.4.0 directly on arbitrary local `.lean` files, `.stim` circuits, CalculiX `.inp` decks, OpenFOAM case directories, or Abaqus/CalculiX `.sta`/`.msg`/`.dat` solver logs, emit machine-readable JSON (`--json`), and seal offline-verifiable Ed25519 + RFC 6962 Merkle audit receipts (`--seal`). Background and full benchmark context appear in [*The Convergence Horizon* Issue #013](https://horizon.metaventionsai.com/horizon/2026-12-25-seamforge-v03-closing-formal-physical-seam).

```bash
# 1. Audit any external .lean file or directory (5-layer Firewall, #print axioms, opaque VacQ, optional --frozen-spec)
.venv/bin/seamforge audit-lean path/to/Proofs.lean \
  --frozen-spec path/to/FrozenSpec.lean \
  --seal lean_audit_receipt.json

# 2. Audit any external QEC .stim circuit under native, uniform, SI1000, Z-biased (eta = p_Z/p_X),
#    or Pauli-twirled coherent Z-over-rotation (p_Z = sin^2(theta/2)) noise, with Pi_hook_TO detection
#    and Lean 4 theorem witness emission
.venv/bin/seamforge audit-stim path/to/circuit_R6.stim \
  --code-distance 6 \
  --fine-circuit path/to/circuit_R8.stim \
  --noise-model biased \
  --bias-eta 100 \
  --emit-lean stim_witness.lean \
  --seal stim_biased_receipt.json

.venv/bin/seamforge audit-stim path/to/circuit_R5.stim \
  --code-distance 5 \
  --noise-model coherent-twirl \
  --coherent-theta 0.04 \
  --emit-lean coherent_witness.lean \
  --seal stim_coherent_receipt.json

# 3. Run and ASME V&V 10 qualify any external CalculiX/Abaqus .inp deck (convergence, cutbacks, h -> h/2 mesh error)
.venv/bin/seamforge wrap-ccx path/to/coarse.inp \
  --fine-deck path/to/fine.inp \
  --mesh-tol 0.05 \
  --seal ccx_evidence_receipt.json

# 4. Audit and ASME V&V 20 qualify any external OpenFOAM case (controlDict, transportProperties/physicalProperties,
#    Co_max Courant check, continuity errors, residual stalls, and 2-grid/3-grid Roache GCI_fine)
.venv/bin/seamforge wrap-openfoam path/to/coarse_case \
  --fine-case path/to/fine_case \
  --gci-tol 0.05 \
  --seal openfoam_vv20_receipt.json

# 5. Audit any external Abaqus/CalculiX .sta, .msg, or .dat solver log (cutbacks U, severe discontinuity iterations,
#    negative eigenvalues, plastic-strain/contact non-convergence, and h -> h/2 mesh-refinement delta)
.venv/bin/seamforge audit-abaqus path/to/coarse_job.sta \
  --fine-path path/to/fine_job.sta \
  --mesh-tol 0.05 \
  --seal abaqus_vv10_receipt.json

# 6. Offline verify any emitted receipt without network access
.venv/bin/seamforge verify-receipts \
  lean_audit_receipt.json stim_biased_receipt.json stim_coherent_receipt.json \
  ccx_evidence_receipt.json openfoam_vv20_receipt.json abaqus_vv10_receipt.json
```

All five commands exit `0` on a clean pass and `1` on any detected gaming defect, axiom leak, vacuous premise, non-deterministic detector, hook-error distance collapse (`d_circ < d_code`), coherent-floor degradation, CFL/continuity/residual stall, increment cutback, negative eigenvalue, plastic-strain/contact non-convergence, or `h -> h/2` / `GCI_fine` / `R -> R + 2` Tier-D qualification failure.

## Epistemic Scope and Honest Limitations

Consistent with `arXiv:2610.08144` (proving general natural-language-to-Lean semantic faithfulness has $\mathrm{SCI} = \infty$) and `arXiv:2611.23319` (4-tier evidence separation), SeamForge enforces a strict trust boundary:
- **Tier A (Lean 4 Kernel):** Universally certifies the synthesized dimensionless/combinatorial obstruction laws, 2nd-order compressible non-harm reductions, and zero-search pullbacks. Lean does **not** prove full 3D nonlinear PDE weak solutions or Python-to-Stim translation directly.
- **Tier B (Z3 `QF_NRA` & Symbolic/Numerical Audit):** Certifies existential witness satisfiability (Phase-1 SAT), exact SI dimensional rank-nullity (`D*B=0`), fast rational screening, and algebraic/numerical observable consistency.
- **Tier C (Instrument-Qualified Physical Solvers):** Empirically validates alignment between synthesized boundaries and unmodified continuum PDE or `Stim` DEM solvers under `h -> h/2` or `R -> R + 2` convergence tolerances.
- **Tier D (Quarantined Runs):** Any unconverged, coarse-mesh, or truncated-round run is strictly blocked from triggering Lean synthesis or law retraction.

Detailed honest caveats (including higher-order weight->=3 QEC hooks beyond `Pi_hook_TO`, v0.2 `ALT_CERT`'s loss vs IBM Bravyi on `gross_144`, `nonlinear_photonics` 86.7% recall from 6 single-stack training runs, `Arm E1` vs `Arm F` single-domain parity, and upfront compilation amortization on short queues) are documented in Section 7 of [paper/seamforge_paper.tex](paper/seamforge_paper.tex) and Sections 6 and 8 of [benchmarks/ARENA_REPORT.md](benchmarks/ARENA_REPORT.md).
