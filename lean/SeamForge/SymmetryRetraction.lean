import SeamForge.Prelude
import SeamForge.SolidMechanics

/-!
# SeamForge v0.3.0: Symmetry-Breaking Compressible Neo-Hookean Retraction & 2nd-Order Refinement

Formalizes the 4-stage Symmetry-Breaking Retraction Loop for finite-strain hyperelastic strips
when the v0.2 1st-order incompressible Neo-Hookean symmetry (`ν_m = 1/2`, `α_Y = 0`) breaks
on compressible & strain-stiffening elastomers (`ν_m ∈ [0, 1/2)`, `α_Y = c₂ / μ ≥ 0`):

1. **Exact Compressible Lamé & 2nd-Order Yeoh Effective Shear Modulus**:
   - `μ(E_m, ν_m) = E_m / (2 (1 + ν_m))` with amplification factor `3 / (2 (1 + ν_m)) > 1` for `ν_m < 1/2`.
   - `μ_eff(E_m, ν_m, α_Y, γ) = μ(E_m, ν_m) * (1 + 2 α_Y γ²)`, reducing identically to `E_m / 3`
     at the v0.2 incompressible Neo-Hookean limit `(ν_m = 1/2, α_Y = 0)`.
2. **Symmetry-Breaking False-Pass Existence (`Stage 1`)**:
   - Proves universally that whenever `ν_m < 1/2` OR `α_Y > 0`, the false-pass wedge where the
     1st-order incompressible law predicts SAFE while the 2nd-order compressible-Yeoh law predicts
     RUPTURE is mathematically non-empty.
3. **2nd-Order Compressible-Yeoh Obstruction & Safe-Regime Theorems (`Stage 3`)**:
   - Exact bidirectional radical-to-chord-polynomial equivalence reusing `SolidMechanics`.
   - Universal cleared-denominator rupture obstruction and safe-regime theorems.
   - Exact monotonicity in compressibility `(1/2 - ν_m)` and Yeoh stiffening `α_Y`.
4. **Monotonic Non-Harm & Zero-Search Compositional Assembly (`Stage 4`)**:
   - Proves `0%` regression on the entire original v0.2 incompressible Neo-Hookean manifold (`ν_m = 1/2, α_Y = 0`).
   - Packages a non-tautological `ObstructionCertificate` composed zero-search via
     `SeamForge.composeLawWithObstruction`.
-/

namespace SeamForge.SymmetryRetraction

/-! ## Part A: Compressible Plane-Stress Lamé & Yeoh Hyperelastic Definitions -/

/-- Exact compressible isotropic shear modulus `μ = E_m / (2 (1 + ν_m))`. -/
noncomputable def compressibleShearModulus (Em nu_m : ℝ) : ℝ :=
  Em / (2 * (1 + nu_m))

/-- Dimensionless compressibility shear-amplification factor `3 / (2 (1 + ν_m))`.
    Equals `1` at the incompressible limit `ν_m = 1/2` and strictly exceeds `1` for `ν_m < 1/2`. -/
noncomputable def compressibilityAmplification (nu_m : ℝ) : ℝ :=
  3 / (2 * (1 + nu_m))

/-- 2nd-order compressible Yeoh-Neo-Hookean effective finite-strain shear modulus
    `μ_eff = (E_m / (2 (1 + ν_m))) * (1 + 2 α_Y γ²)`. -/
noncomputable def yeohEffectiveModulus (Em nu_m alpha_y gamma : ℝ) : ℝ :=
  compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * gamma ^ 2)

/-- Dimensionless simple-shear principal stretch factor `s(γ) = γ²/2 + γ √(1 + γ²/4)`. -/
noncomputable def simpleShearFactor (gamma : ℝ) : ℝ :=
  gamma ^ 2 / 2 + gamma * Real.sqrt (1 + gamma ^ 2 / 4)

/-- v0.2 1st-order incompressible Neo-Hookean chord-shear invariant
    `Π_nh,1 = (E_m / (3 σ_ult)) * (E_m / (3 σ_ult) + 1) * Π_geom * chord_sq`. -/
noncomputable def incompressibleChordInvariant (Em sig_ult Pi_geom chord_sq : ℝ) : ℝ :=
  (Em / (3 * sig_ult)) * (Em / (3 * sig_ult) + 1) * Pi_geom * chord_sq

/-- v0.3 2nd-order compressible Yeoh-Neo-Hookean chord-shear invariant
    `Π_nh,2 = (μ_eff / σ_ult) * (μ_eff / σ_ult + 1) * Π_geom * chord_sq`,
    where `μ_eff = (E_m / (2 (1 + ν_m))) * (1 + 2 α_Y Π_geom chord_sq)`. -/
noncomputable def compressibleYeohChordInvariant
    (Em sig_ult nu_m alpha_y Pi_geom chord_sq : ℝ) : ℝ :=
  let mu_eff := compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * Pi_geom * chord_sq)
  (mu_eff / sig_ult) * (mu_eff / sig_ult + 1) * Pi_geom * chord_sq

/-! ## Part B: Exact Incompressible Limit & Compressibility Amplification -/

/-- Exact reduction theorem: at the incompressible Neo-Hookean limit `(ν_m = 1/2, α_Y = 0)`,
    the 2nd-order compressible Yeoh modulus and chord invariant reduce identically to v0.2. -/
theorem compressible_reduces_to_incompressible_at_half
    (Em sig_ult gamma Pi_geom chord_sq : ℝ)
    (hsig : 0 < sig_ult) :
    compressibleShearModulus Em (1 / 2 : ℝ) = Em / 3 ∧
      compressibilityAmplification (1 / 2 : ℝ) = 1 ∧
      yeohEffectiveModulus Em (1 / 2 : ℝ) 0 gamma = Em / 3 ∧
      compressibleYeohChordInvariant Em sig_ult (1 / 2 : ℝ) 0 Pi_geom chord_sq =
        incompressibleChordInvariant Em sig_ult Pi_geom chord_sq := by
  dsimp only [compressibleShearModulus, compressibilityAmplification, yeohEffectiveModulus,
    compressibleYeohChordInvariant, incompressibleChordInvariant]
  have hsig_ne : sig_ult ≠ 0 := ne_of_gt hsig
  refine ⟨by ring, by norm_num, by ring, ?_⟩
  field_simp [hsig_ne]
  ring

/-- Strict compressibility shear amplification for all `0 ≤ ν_m < 1/2`:
    lowering Poisson's ratio below `1/2` strictly increases `μ = E_m / (2 (1 + ν_m))`
    above the incompressible value `E_m / 3` (and likewise `μ_eff > E_m / 3`). -/
theorem compressible_shear_amplification_gt_one
    (Em nu_m alpha_y gamma : ℝ)
    (hEm : 0 < Em) (hnu0 : 0 ≤ nu_m) (hnu_lt : nu_m < 1 / 2)
    (hay : 0 ≤ alpha_y) :
    1 < compressibilityAmplification nu_m ∧
      Em / 3 < compressibleShearModulus Em nu_m ∧
      Em / 3 < yeohEffectiveModulus Em nu_m alpha_y gamma := by
  dsimp only [compressibilityAmplification, compressibleShearModulus, yeohEffectiveModulus]
  have hden : 0 < 2 * (1 + nu_m) := by linarith
  have hlt3 : 2 * (1 + nu_m) < 3 := by linarith
  have hamp : 1 < 3 / (2 * (1 + nu_m)) := by
    rw [one_lt_div hden]
    exact hlt3
  have hmu_gt : Em / 3 < Em / (2 * (1 + nu_m)) := by
    apply SeamForge.real_div_lt_div_of_mul_lt (by norm_num) hden
    nlinarith only [hEm, hlt3]
  have hyeoh_ge : 1 ≤ 1 + 2 * alpha_y * gamma ^ 2 := by
    have hterm : 0 ≤ 2 * alpha_y * gamma ^ 2 := by positivity
    linarith
  have hmu_pos : 0 < Em / (2 * (1 + nu_m)) := div_pos hEm hden
  have hyeoh_gt : Em / 3 < Em / (2 * (1 + nu_m)) * (1 + 2 * alpha_y * gamma ^ 2) := by
    nlinarith only [hmu_gt, hyeoh_ge, hmu_pos]
  exact ⟨hamp, hmu_gt, hyeoh_gt⟩

/-- Strict Yeoh finite-strain stiffening amplification whenever `α_Y > 0` and `γ > 0`
    (for any `0 ≤ ν_m ≤ 1/2`). -/
theorem yeoh_stiffening_amplifies_modulus
    (Em nu_m alpha_y gamma : ℝ)
    (hEm : 0 < Em) (hnu0 : 0 ≤ nu_m) (hnu_le : nu_m ≤ 1 / 2)
    (hay : 0 < alpha_y) (hgamma : 0 < gamma) :
    Em / 3 < yeohEffectiveModulus Em nu_m alpha_y gamma := by
  dsimp only [yeohEffectiveModulus, compressibleShearModulus]
  have hden : 0 < 2 * (1 + nu_m) := by linarith
  have hle3 : 2 * (1 + nu_m) ≤ 3 := by linarith
  have hmu_ge : Em / 3 ≤ Em / (2 * (1 + nu_m)) := by
    have h1 : Em / 3 * (3 * (2 * (1 + nu_m))) ≤
        Em / (2 * (1 + nu_m)) * (3 * (2 * (1 + nu_m))) := by
      have hl : Em / 3 * (3 * (2 * (1 + nu_m))) = Em * (2 * (1 + nu_m)) := by ring
      have hr : Em / (2 * (1 + nu_m)) * (3 * (2 * (1 + nu_m))) = Em * 3 := by
        field_simp [ne_of_gt hden]
        ring
      rw [hl, hr]
      nlinarith only [hEm, hle3]
    have hpos : 0 < 3 * (2 * (1 + nu_m)) := by linarith
    nlinarith only [h1, hpos]
  have hmu_pos : 0 < Em / (2 * (1 + nu_m)) := div_pos hEm hden
  have hgt1 : 1 < 1 + 2 * alpha_y * gamma ^ 2 := by
    have hterm : 0 < 2 * alpha_y * gamma ^ 2 := by positivity
    linarith
  nlinarith only [hmu_ge, hmu_pos, hgt1]

/-! ## Part C: Stage 1 — Non-Empty Symmetry-Breaking False-Pass Wedge -/

/-- Helper: simple-shear stretch factor `s(γ)` is strictly positive for all `γ > 0`. -/
lemma simple_shear_factor_pos (gamma : ℝ) (hgamma : 0 < gamma) :
    0 < simpleShearFactor gamma := by
  dsimp only [simpleShearFactor]
  have hsqrt : 0 < Real.sqrt (1 + gamma ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 0 < gamma ^ 2 / 2 := by positivity
  have h2 : 0 < gamma * Real.sqrt (1 + gamma ^ 2 / 4) := mul_pos hgamma hsqrt
  linarith

/-- Stage 1 Symmetry-Breaking Theorem: whenever EITHER incompressibility (`ν_m < 1/2`) OR
    Gaussian Neo-Hookean linearity (`α_Y > 0`) breaks, there exists a positive material strength
    `σ_ult > 0` where the v0.2 1st-order incompressible law predicts SAFE (`σ₁,inc < σ_ult`)
    yet the true 2nd-order compressible-Yeoh principal stress strictly RUPTURES (`σ_ult < σ₁,comp`). -/
theorem symmetry_breaking_first_order_false_pass_exists
    (Em nu_m alpha_y gamma : ℝ)
    (hEm : 0 < Em) (hnu0 : 0 ≤ nu_m) (hnu_le : nu_m ≤ 1 / 2)
    (hay0 : 0 ≤ alpha_y) (hgamma : 0 < gamma)
    (hbreak : nu_m < 1 / 2 ∨ 0 < alpha_y) :
    ∃ sig_ult : ℝ, 0 < sig_ult ∧
      (Em / 3) * simpleShearFactor gamma < sig_ult ∧
      sig_ult < yeohEffectiveModulus Em nu_m alpha_y gamma * simpleShearFactor gamma := by
  have hmu_gt : Em / 3 < yeohEffectiveModulus Em nu_m alpha_y gamma := by
    rcases hbreak with hnu_lt | hay_pos
    · exact (compressible_shear_amplification_gt_one Em nu_m alpha_y gamma hEm hnu0 hnu_lt hay0).2.2
    · exact yeoh_stiffening_amplifies_modulus Em nu_m alpha_y gamma hEm hnu0 hnu_le hay_pos hgamma
  have hs_pos : 0 < simpleShearFactor gamma := simple_shear_factor_pos gamma hgamma
  have hsig_inc_pos : 0 < (Em / 3) * simpleShearFactor gamma := by positivity
  have hgap : (Em / 3) * simpleShearFactor gamma <
      yeohEffectiveModulus Em nu_m alpha_y gamma * simpleShearFactor gamma :=
    mul_lt_mul_of_pos_right hmu_gt hs_pos
  refine ⟨((Em / 3) * simpleShearFactor gamma +
      yeohEffectiveModulus Em nu_m alpha_y gamma * simpleShearFactor gamma) / 2, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-! ## Part D: Stage 3 — 2nd-Order Compressible-Yeoh Obstruction & Safe-Regime Theorems -/

/-- Exact bidirectional radical-elimination equivalence for 2nd-order compressible Yeoh-Neo-Hookean
    simple shear, proved directly by instantiating `SolidMechanics.neohookean_radical_to_chord_polynomial_iff`. -/
theorem compressible_yeoh_radical_to_chord_polynomial_iff
    (Em nu_m alpha_y gamma sig_lim : ℝ)
    (hEm : 0 < Em) (hnu0 : 0 ≤ nu_m) (hay0 : 0 ≤ alpha_y)
    (hgamma : 0 ≤ gamma) (hsig : 0 < sig_lim) :
    let mu_eff := yeohEffectiveModulus Em nu_m alpha_y gamma
    mu_eff * simpleShearFactor gamma ≤ sig_lim ↔
      mu_eff * gamma ^ 2 * (mu_eff + sig_lim) ≤ sig_lim ^ 2 := by
  have hden : 0 < 2 * (1 + nu_m) := by linarith
  have hfac : 0 < 1 + 2 * alpha_y * gamma ^ 2 := by
    have ht : 0 ≤ 2 * alpha_y * gamma ^ 2 := by positivity
    linarith
  have hmu_pos : 0 < yeohEffectiveModulus Em nu_m alpha_y gamma := by
    dsimp only [yeohEffectiveModulus, compressibleShearModulus]
    exact mul_pos (div_pos hEm hden) hfac
  dsimp only [simpleShearFactor]
  exact SeamForge.SolidMechanics.neohookean_radical_to_chord_polynomial_iff
    (yeohEffectiveModulus Em nu_m alpha_y gamma) gamma sig_lim hmu_pos hgamma hsig

/-- Universal 2nd-Order Compressible-Yeoh Obstruction Theorem:
    whenever the 2nd-order compressible-Yeoh invariant exceeds `1 / K_sq`, the cleared-denominator
    compressible rupture polynomial strictly breaches `σ_ult²`. -/
theorem compressible_yeoh_obstruction
    (Em sig_ult nu_m alpha_y Pi_geom chord_sq K_sq : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sig_ult) (hnu0 : 0 ≤ nu_m) (hnu_le : nu_m ≤ 1 / 2)
    (hay0 : 0 ≤ alpha_y) (hgeom : 0 < Pi_geom) (hchord : 0 ≤ chord_sq) (hK : 0 < K_sq)
    (hfail : 1 / K_sq < compressibleYeohChordInvariant Em sig_ult nu_m alpha_y Pi_geom chord_sq) :
    let mu_eff := compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * Pi_geom * chord_sq)
    let g_sq := K_sq * Pi_geom * chord_sq
    sig_ult ^ 2 < mu_eff * g_sq * (mu_eff + sig_ult) := by
  have _ := hEm; have _ := hnu0; have _ := hnu_le; have _ := hay0
  have _ := hgeom; have _ := hchord
  dsimp only [compressibleYeohChordInvariant] at hfail ⊢
  set mu_eff := compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * Pi_geom * chord_sq)
  have hsig_ne : sig_ult ≠ 0 := ne_of_gt hsig
  have hK_ne : K_sq ≠ 0 := ne_of_gt hK
  have hscale_pos : 0 < K_sq * sig_ult ^ 2 := by positivity
  have hmul : (1 / K_sq) * (K_sq * sig_ult ^ 2) <
      ((mu_eff / sig_ult) * (mu_eff / sig_ult + 1) * Pi_geom * chord_sq) * (K_sq * sig_ult ^ 2) :=
    mul_lt_mul_of_pos_right hfail hscale_pos
  have hlhs : (1 / K_sq) * (K_sq * sig_ult ^ 2) = sig_ult ^ 2 := by
    field_simp [hK_ne]
  have hrhs : ((mu_eff / sig_ult) * (mu_eff / sig_ult + 1) * Pi_geom * chord_sq) * (K_sq * sig_ult ^ 2) =
      mu_eff * (K_sq * Pi_geom * chord_sq) * (mu_eff + sig_ult) := by
    field_simp [hsig_ne]
    ring
  linarith only [hmul, hlhs, hrhs]

/-- Universal 2nd-Order Compressible-Yeoh Safe-Regime Theorem:
    whenever `compressibleYeohChordInvariant ≤ 1 / K_sq`, the cleared-denominator rupture
    polynomial satisfies `μ_eff * g_sq * (μ_eff + σ_ult) ≤ σ_ult²`. -/
theorem compressible_yeoh_safe_regime
    (Em sig_ult nu_m alpha_y Pi_geom chord_sq K_sq : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sig_ult) (hnu0 : 0 ≤ nu_m) (hnu_le : nu_m ≤ 1 / 2)
    (hay0 : 0 ≤ alpha_y) (hgeom : 0 < Pi_geom) (hchord : 0 ≤ chord_sq) (hK : 0 < K_sq)
    (hsafe : compressibleYeohChordInvariant Em sig_ult nu_m alpha_y Pi_geom chord_sq ≤ 1 / K_sq) :
    let mu_eff := compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * Pi_geom * chord_sq)
    let g_sq := K_sq * Pi_geom * chord_sq
    mu_eff * g_sq * (mu_eff + sig_ult) ≤ sig_ult ^ 2 := by
  have _ := hEm; have _ := hnu0; have _ := hnu_le; have _ := hay0
  have _ := hgeom; have _ := hchord
  dsimp only [compressibleYeohChordInvariant] at hsafe ⊢
  set mu_eff := compressibleShearModulus Em nu_m * (1 + 2 * alpha_y * Pi_geom * chord_sq)
  have hsig_ne : sig_ult ≠ 0 := ne_of_gt hsig
  have hK_ne : K_sq ≠ 0 := ne_of_gt hK
  have hscale_pos : 0 < K_sq * sig_ult ^ 2 := by positivity
  have hmul : ((mu_eff / sig_ult) * (mu_eff / sig_ult + 1) * Pi_geom * chord_sq) * (K_sq * sig_ult ^ 2) ≤
      (1 / K_sq) * (K_sq * sig_ult ^ 2) :=
    mul_le_mul_of_nonneg_right hsafe (le_of_lt hscale_pos)
  have hlhs : ((mu_eff / sig_ult) * (mu_eff / sig_ult + 1) * Pi_geom * chord_sq) * (K_sq * sig_ult ^ 2) =
      mu_eff * (K_sq * Pi_geom * chord_sq) * (mu_eff + sig_ult) := by
    field_simp [hsig_ne]
    ring
  have hrhs : (1 / K_sq) * (K_sq * sig_ult ^ 2) = sig_ult ^ 2 := by
    field_simp [hK_ne]
  linarith only [hmul, hlhs, hrhs]

/-- Exact monotonicity in both symmetry-breaking parameters: lower Poisson ratio (`ν₁ ≤ ν₂`)
    and higher Yeoh stiffening (`α₁ ≤ α₂`) never decrease the 2nd-order compressible invariant. -/
theorem compressible_yeoh_invariant_monotone
    (Em sig_ult nu1 nu2 ay1 ay2 Pi_geom chord_sq : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sig_ult)
    (hnu1 : 0 ≤ nu1) (hnu_le : nu1 ≤ nu2)
    (hay1 : 0 ≤ ay1) (hay_le : ay1 ≤ ay2)
    (hgeom : 0 < Pi_geom) (hchord : 0 ≤ chord_sq) :
    compressibleYeohChordInvariant Em sig_ult nu2 ay1 Pi_geom chord_sq ≤
      compressibleYeohChordInvariant Em sig_ult nu1 ay2 Pi_geom chord_sq := by
  dsimp only [compressibleYeohChordInvariant, compressibleShearModulus]
  have hd1 : 0 < 2 * (1 + nu1) := by linarith
  have hd2 : 0 < 2 * (1 + nu2) := by linarith
  have hmu_le : Em / (2 * (1 + nu2)) ≤ Em / (2 * (1 + nu1)) := by
    have hprod : Em / (2 * (1 + nu2)) * (2 * (1 + nu1) * (2 * (1 + nu2))) ≤
        Em / (2 * (1 + nu1)) * (2 * (1 + nu1) * (2 * (1 + nu2))) := by
      have hl : Em / (2 * (1 + nu2)) * (2 * (1 + nu1) * (2 * (1 + nu2))) =
          Em * (2 * (1 + nu1)) := by field_simp [ne_of_gt hd2]; ring
      have hr : Em / (2 * (1 + nu1)) * (2 * (1 + nu1) * (2 * (1 + nu2))) =
          Em * (2 * (1 + nu2)) := by field_simp [ne_of_gt hd1]; ring
      rw [hl, hr]
      nlinarith only [hEm, hnu_le]
    have hpd : 0 < 2 * (1 + nu1) * (2 * (1 + nu2)) := mul_pos hd1 hd2
    nlinarith only [hprod, hpd]
  have hgc : 0 ≤ Pi_geom * chord_sq := mul_nonneg (le_of_lt hgeom) hchord
  have hf_le : 1 + 2 * ay1 * Pi_geom * chord_sq ≤ 1 + 2 * ay2 * Pi_geom * chord_sq := by
    have hdiff : 0 ≤ 2 * (ay2 - ay1) * (Pi_geom * chord_sq) := by
      have ha : 0 ≤ ay2 - ay1 := by linarith
      positivity
    linarith
  have hmu2_pos : 0 < Em / (2 * (1 + nu2)) := div_pos hEm hd2
  have hf1_pos : 0 < 1 + 2 * ay1 * Pi_geom * chord_sq := by
    have ht : 0 ≤ 2 * ay1 * (Pi_geom * chord_sq) := by positivity
    linarith
  have hmu1_pos : 0 < Em / (2 * (1 + nu1)) := div_pos hEm hd1
  set m_lo := Em / (2 * (1 + nu2)) * (1 + 2 * ay1 * Pi_geom * chord_sq)
  set m_hi := Em / (2 * (1 + nu1)) * (1 + 2 * ay2 * Pi_geom * chord_sq)
  have hm_lo_pos : 0 < m_lo := mul_pos hmu2_pos hf1_pos
  have hm_le : m_lo ≤ m_hi := mul_le_mul hmu_le hf_le (le_of_lt hf1_pos) (le_of_lt hmu1_pos)
  have hdiv_le : m_lo / sig_ult ≤ m_hi / sig_ult := div_le_div_of_nonneg_right hm_le (le_of_lt hsig)
  have hdiv_pos : 0 < m_lo / sig_ult := div_pos hm_lo_pos hsig
  have hquad_le : (m_lo / sig_ult) * (m_lo / sig_ult + 1) ≤ (m_hi / sig_ult) * (m_hi / sig_ult + 1) := by
    nlinarith only [hdiv_le, hdiv_pos]
  have hfinal : (m_lo / sig_ult) * (m_lo / sig_ult + 1) * (Pi_geom * chord_sq) ≤
      (m_hi / sig_ult) * (m_hi / sig_ult + 1) * (Pi_geom * chord_sq) :=
    mul_le_mul_of_nonneg_right hquad_le hgc
  linarith only [hfinal]

/-! ## Part E: Stage 4 — Monotonic Non-Harm & Zero-Search Compositional Assembly -/

/-- Monotonic Non-Harm Regression Theorem (Stage 4):
    ANY design on the original v0.2 incompressible Neo-Hookean manifold (`ν_m = 1/2`, `α_Y = 0`)
    certified by the 1st-order law (`Π_nh,1 ≤ τ₁`) is AUTOMATICALLY certified by the 2nd-order
    compressible-Yeoh law for any `τ₁ ≤ τ₂` (`0.0%` regression by mathematical proof!). -/
theorem second_order_monotonic_non_harm_incompressible
    (Em sig_ult Pi_geom chord_sq tau1 tau2 : ℝ)
    (hsig : 0 < sig_ult) (htau : tau1 ≤ tau2)
    (hv02 : incompressibleChordInvariant Em sig_ult Pi_geom chord_sq ≤ tau1) :
    compressibleYeohChordInvariant Em sig_ult (1 / 2 : ℝ) 0 Pi_geom chord_sq ≤ tau2 := by
  have hred := (compressible_reduces_to_incompressible_at_half Em sig_ult 0 Pi_geom chord_sq hsig).2.2.2
  rw [hred]
  linarith

/-- Constructive Phase-1 non-vacuity witness inside the 2nd-order compressible safe domain
    (`E_m = 1`, `σ_ult = 10`, `ν_m = 1/4`, `α_Y = 1/5`, `Π_geom = 1`, `chord_sq = 1/4`, `K_sq = 10`). -/
theorem compressible_yeoh_witness_sat :
    ∃ Em sig_ult nu_m alpha_y Pi_geom chord_sq K_sq : ℝ,
      0 < Em ∧ 0 < sig_ult ∧ 0 ≤ nu_m ∧ nu_m ≤ 1 / 2 ∧
      0 ≤ alpha_y ∧ 0 < Pi_geom ∧ 0 ≤ chord_sq ∧ 0 < K_sq ∧
      compressibleYeohChordInvariant Em sig_ult nu_m alpha_y Pi_geom chord_sq ≤ 1 / K_sq := by
  refine ⟨1, 10, 1 / 4, 1 / 5, 1, 1 / 4, 10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · dsimp only [compressibleYeohChordInvariant, compressibleShearModulus]
    norm_num

/-- Parameter bundle for a 2nd-order compressible hyperelastic graded composite strip. -/
structure CompressibleStripDesign where
  Em : ℝ
  sig_ult : ℝ
  nu_m : ℝ
  alpha_y : ℝ
  Pi_geom : ℝ
  chord_sq : ℝ
  K_sq : ℝ
  stiffening_ratio : ℝ

/-- Base Pass-4 stiffening law for compressible composite strips. -/
noncomputable def compressibleBaseLaw : SeamForge.PhysicalLaw CompressibleStripDesign where
  admissible := fun d =>
    0 < d.Em ∧ 0 < d.sig_ult ∧ 0 ≤ d.nu_m ∧ d.nu_m ≤ 1 / 2 ∧
    0 ≤ d.alpha_y ∧ 0 < d.Pi_geom ∧ 0 ≤ d.chord_sq ∧ 0 < d.K_sq ∧
    1 < d.stiffening_ratio
  property := fun d => 1 < d.stiffening_ratio
  sound := fun _ h => h.2.2.2.2.2.2.2.2

/-- Physical domain guard for the 2nd-order compressible Yeoh-Neo-Hookean manifold. -/
def compressibleDomain (d : CompressibleStripDesign) : Prop :=
  0 < d.Em ∧ 0 < d.sig_ult ∧ 0 ≤ d.nu_m ∧ d.nu_m ≤ 1 / 2 ∧
  0 ≤ d.alpha_y ∧ 0 < d.Pi_geom ∧ 0 ≤ d.chord_sq ∧ 0 < d.K_sq

/-- 2nd-Order Compressible-Yeoh Obstruction Certificate (post-retraction upgrade).
    `safe_sound` dispatches to `compressible_yeoh_safe_regime` and `obstructs`
    non-tautologically dispatches to `compressible_yeoh_obstruction`. -/
noncomputable def compressibleObstructionCert :
    SeamForge.ObstructionCertificate CompressibleStripDesign where
  safePrecondition := fun d =>
    compressibleDomain d ∧
    compressibleYeohChordInvariant d.Em d.sig_ult d.nu_m d.alpha_y d.Pi_geom d.chord_sq ≤ 1 / d.K_sq
  safeProperty := fun d =>
    let mu_eff := compressibleShearModulus d.Em d.nu_m * (1 + 2 * d.alpha_y * d.Pi_geom * d.chord_sq)
    mu_eff * (d.K_sq * d.Pi_geom * d.chord_sq) * (mu_eff + d.sig_ult) ≤ d.sig_ult ^ 2
  continuumFailure := fun d =>
    ¬ compressibleDomain d ∨
    (let mu_eff := compressibleShearModulus d.Em d.nu_m * (1 + 2 * d.alpha_y * d.Pi_geom * d.chord_sq)
     d.sig_ult ^ 2 < mu_eff * (d.K_sq * d.Pi_geom * d.chord_sq) * (mu_eff + d.sig_ult))
  safe_sound := fun d ⟨⟨hEm, hsig, hnu0, hnu1, hay, hgeom, hch, hK⟩, hsafe⟩ =>
    compressible_yeoh_safe_regime d.Em d.sig_ult d.nu_m d.alpha_y d.Pi_geom d.chord_sq d.K_sq
      hEm hsig hnu0 hnu1 hay hgeom hch hK hsafe
  obstructs := fun d hnot => by
    by_cases hdom : compressibleDomain d
    · right
      rcases hdom with ⟨hEm, hsig, hnu0, hnu1, hay, hgeom, hch, hK⟩
      have hgt : 1 / d.K_sq <
          compressibleYeohChordInvariant d.Em d.sig_ult d.nu_m d.alpha_y d.Pi_geom d.chord_sq :=
        lt_of_not_ge (fun hle => hnot ⟨⟨hEm, hsig, hnu0, hnu1, hay, hgeom, hch, hK⟩, hle⟩)
      exact compressible_yeoh_obstruction d.Em d.sig_ult d.nu_m d.alpha_y d.Pi_geom d.chord_sq d.K_sq
        hEm hsig hnu0 hnu1 hay hgeom hch hK hgt
    · left
      exact hdom

/-- Zero-search compositional 2nd-order safe-design certificate via `composeLawWithObstruction`. -/
noncomputable def compressibleCoupledCertificate :
    SeamForge.CoupledCertificate CompressibleStripDesign :=
  SeamForge.composeLawWithObstruction compressibleBaseLaw compressibleObstructionCert

theorem compressible_coupled_safe_certificate
    (d : CompressibleStripDesign)
    (hdom : compressibleCoupledCertificate.refinedDomain d) :
    compressibleCoupledCertificate.baseProperty d ∧
      compressibleCoupledCertificate.safeProperty d :=
  compressibleCoupledCertificate.sound d hdom

end SeamForge.SymmetryRetraction
