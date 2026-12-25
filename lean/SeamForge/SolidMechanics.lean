import SeamForge.Prelude

/-!
# SeamForge Solid Mechanics: FormalGen Pass-4 Base Law + Continuum Obstruction Theorems

Reproduces and formally closes the open continuum physics seams in MIT FormalGen
(`arXiv:2611.41809`, sunflower × bamboo graded composite):
1. Pass-4 balanced bonded-laminate affine modulus & stiffening monotonicity + Pass-3 free-layer
   sign-inversion diagnosis.
2. **F3 (Neo-Hookean Finite-Strain Matrix Rupture)**:
   - Exact biaxial-tension Cauchy stress lower bound `σ₂ ≥ 0 → σ₁ ≥ (E_m/3)(λ₁² - λ₁⁻¹)`.
   - Universal rupture obstruction theorem in dimensionless group `Π_mat = E_m / σ_ult`.
   - Exact refutation of FormalGen's SMP point (`E_m = 44.7 MPa`, `σ_ult = 7.9 MPa`).
   - Redesign safe-regime theorem and exact bidirectional degree-4 chord-polynomial equivalence
     `μ (γ²/2 + γ √(1 + γ²/4)) ≤ σ_lim ↔ μ γ² (μ + σ_lim) ≤ σ_lim²`.
3. **F1 (Timoshenko Transverse-Shear Cantilever Shortfall & Grading Inversion)**:
   - Exact stiffness ratio `S_Timo / S_EB = 1 / (1 + Π_shear)` in dimensionless shear-flexure group.
   - Universal shortfall & grading-inversion obstruction (`χ_Timo < 1` despite `χ_EB > 1`).
   - Safe slenderness regime theorem.
4. **Compositional Zero-Search Chain Assembly**:
   - Couples Pass-4 stiffening + Neo-Hookean safety + Timoshenko slenderness safety via
     `SeamForge.composeLawWithObstruction` with zero new proof search.
-/

namespace SeamForge.SolidMechanics

/-! ## Part A: FormalGen Pass-4 Bonded-Laminate Base Law & Pass-3 Inversion -/

/-- Balanced plane-stress bonded laminate axial stiffness `A₁₁ - A₁₂² / A₂₂`. -/
noncomputable def bondedLaminateModulus (A11 A12 A22 : ℝ) : ℝ :=
  A11 - A12 ^ 2 / A22

/-- FormalGen Pass-4 matched-coupling exact algebraic identity:
    when `M₁₂ = ν_m M₂₂`, `M₁₁ - ν_m² M₂₂ = E_m`, and `Q₁₂ = ν_m Q₂₂`, the bonded laminate
    modulus reduces identically to an affine mixture in fiber volume fraction `V_o`. -/
theorem bonded_laminate_matched_coupling_affine
    (Em nu_m Vo M11 M12 M22 Q11 Q12 Q22 : ℝ)
    (hM12 : M12 = nu_m * M22)
    (hM_iso : M11 - nu_m ^ 2 * M22 = Em)
    (hQ12 : Q12 = nu_m * Q22)
    (hA22 : 0 < (1 - Vo) * M22 + Vo * Q22) :
    let A11 := (1 - Vo) * M11 + Vo * Q11
    let A12 := (1 - Vo) * M12 + Vo * Q12
    let A22 := (1 - Vo) * M22 + Vo * Q22
    bondedLaminateModulus A11 A12 A22 = Em + Vo * (Q11 - nu_m ^ 2 * Q22 - Em) := by
  dsimp only [bondedLaminateModulus]
  have hne : (1 - Vo) * M22 + Vo * Q22 ≠ 0 := ne_of_gt hA22
  rw [hM12, hQ12]
  have hM11 : M11 = Em + nu_m ^ 2 * M22 := by linarith
  rw [hM11]
  field_simp [hne]
  ring

/-- Pass-4 annular graded tube flexural stiffening monotonicity:
    if aligned outer effective modulus exceeds diagonal modulus (`E_A > E_D > 0`) on an annular
    cross section with positive radial moment integrals `I_inner, I_outer > 0`, then `B_A > B_D`
    and stiffening ratio `B_A / B_D > 1`. -/
theorem graded_tube_stiffening_monotone
    (Em E_D E_A I_inner I_outer : ℝ)
    (hEm : 0 < Em) (hED : 0 < E_D) (hEA_gt : E_D < E_A)
    (hIi : 0 < I_inner) (hIo : 0 < I_outer) :
    let B_D := Em * I_inner + E_D * I_outer
    let B_A := Em * I_inner + E_A * I_outer
    0 < B_D ∧ B_D < B_A ∧ 1 < B_A / B_D := by
  dsimp only
  have hBD : 0 < Em * I_inner + E_D * I_outer := by positivity
  have hBA_gt : Em * I_inner + E_D * I_outer < Em * I_inner + E_A * I_outer := by
    nlinarith
  refine ⟨hBD, hBA_gt, ?_⟩
  rw [one_lt_div hBD]
  exact hBA_gt

/-- Pass-3 free-layer failure diagnosis: when balanced `±θ` ply constraint yields higher
    bonded modulus at the diagonal state than the aligned state (`E_bonded_D > E_bonded_A > 0`),
    the true flexural rigidity ratio inverts strictly below 1 (`B_A / B_D < 1`), refuting the
    free-layer softening prediction (`ratio > 1`). -/
theorem pass3_bonded_sign_inversion
    (Em E_bonded_D E_bonded_A I_inner I_outer : ℝ)
    (hEm : 0 < Em) (hEA : 0 < E_bonded_A) (hInv : E_bonded_A < E_bonded_D)
    (hIi : 0 < I_inner) (hIo : 0 < I_outer) :
    let B_D := Em * I_inner + E_bonded_D * I_outer
    let B_A := Em * I_inner + E_bonded_A * I_outer
    0 < B_D ∧ B_A / B_D < 1 := by
  dsimp only
  have hED : 0 < E_bonded_D := by linarith
  have hBD : 0 < Em * I_inner + E_bonded_D * I_outer := by positivity
  have hlt : Em * I_inner + E_bonded_A * I_outer < Em * I_inner + E_bonded_D * I_outer := by
    nlinarith
  refine ⟨hBD, ?_⟩
  rw [div_lt_one hBD]
  exact hlt

/-! ## Part B: Exact Incompressible Plane-Stress Neo-Hookean Finite-Strain Rupture (F3) -/

/-- Exact plane-stress incompressible Neo-Hookean principal Cauchy stress:
    `σ₁ = (E_m / 3) * (λ₁² - (λ₁² λ₂²)⁻¹)`. -/
noncomputable def neoHookeanStress (Em lam1 lam2 : ℝ) : ℝ :=
  (Em / 3) * (lam1 ^ 2 - (lam1 ^ 2 * lam2 ^ 2)⁻¹)

/-- Exact uniaxial plane-stress lower-bound envelope `(E_m / 3) * (λ² - λ⁻¹)`. -/
noncomputable def neoHookeanUniaxial (Em lam : ℝ) : ℝ :=
  (Em / 3) * (lam ^ 2 - lam⁻¹)

/-- Helper: for `1 < λ`, the dimensionless Neo-Hookean stretch factor `λ² - λ⁻¹` is strictly positive. -/
theorem neohookean_stretch_factor_pos (lam : ℝ) (hlam : 1 < lam) :
    0 < lam ^ 2 - lam⁻¹ := by
  have hpos : 0 < lam := by linarith
  have hne : lam ≠ 0 := ne_of_gt hpos
  have hsq : 1 < lam ^ 2 := by nlinarith only [hlam, hpos]
  have hcube : 1 < lam ^ 3 := by nlinarith only [hlam, hpos, hsq]
  have hmul : 0 < (lam ^ 2 - lam⁻¹) * lam := by
    have heq : (lam ^ 2 - lam⁻¹) * lam = lam ^ 3 - 1 := by
      field_simp [hne]
      ring
    linarith only [hcube, heq]
  nlinarith only [hmul, hpos]

/-- Exact biaxial-tension lower bound for incompressible plane-stress Neo-Hookean hyperelasticity:
    whenever transverse principal stress is nonnegative (`σ₂ ≥ 0`), the major principal stress
    `σ₁` is bounded below identically by the uniaxial law `(E_m / 3) * (λ₁² - λ₁⁻¹)`. -/
theorem biaxial_tension_neohookean_lower_bound
    (Em lam1 lam2 : ℝ)
    (hEm : 0 < Em) (hlam1 : 1 < lam1) (hlam2 : 0 < lam2)
    (hsig2 : 0 ≤ neoHookeanStress Em lam2 lam1) :
    neoHookeanUniaxial Em lam1 ≤ neoHookeanStress Em lam1 lam2 := by
  dsimp only [neoHookeanStress, neoHookeanUniaxial] at *
  have hlam1_pos : 0 < lam1 := by linarith
  have hEm3_pos : 0 < Em / 3 := by linarith
  have hterm : 0 ≤ lam2 ^ 2 - (lam2 ^ 2 * lam1 ^ 2)⁻¹ := by
    nlinarith only [hsig2, hEm3_pos]
  have hprod_pos : 0 < lam1 ^ 2 * lam2 ^ 2 := by positivity
  have hprod_ne : lam1 ^ 2 * lam2 ^ 2 ≠ 0 := ne_of_gt hprod_pos
  have hsq_ge_one : 1 ≤ (lam1 * lam2 ^ 2) ^ 2 := by
    have hmul : 0 ≤ (lam2 ^ 2 - (lam2 ^ 2 * lam1 ^ 2)⁻¹) * (lam1 ^ 2 * lam2 ^ 2) :=
      mul_nonneg hterm (le_of_lt hprod_pos)
    have hid : (lam2 ^ 2 - (lam2 ^ 2 * lam1 ^ 2)⁻¹) * (lam1 ^ 2 * lam2 ^ 2) =
        (lam1 * lam2 ^ 2) ^ 2 - 1 := by
      field_simp [hprod_ne]
      ring
    linarith
  have hx_pos : 0 < lam1 * lam2 ^ 2 := by positivity
  have hx_ge_one : 1 ≤ lam1 * lam2 ^ 2 := by nlinarith only [hsq_ge_one, hx_pos]
  have hden_ge : lam1 ≤ lam1 ^ 2 * lam2 ^ 2 := by nlinarith only [hx_ge_one, hlam1_pos]
  have hinv_le : (lam1 ^ 2 * lam2 ^ 2)⁻¹ ≤ lam1⁻¹ := by
    have h1 : (lam1 ^ 2 * lam2 ^ 2)⁻¹ * (lam1 ^ 2 * lam2 ^ 2) = 1 :=
      inv_mul_cancel₀ hprod_ne
    have h3 : (lam1 ^ 2 * lam2 ^ 2)⁻¹ * lam1 ≤ 1 := by
      have hinv_nonneg : 0 ≤ (lam1 ^ 2 * lam2 ^ 2)⁻¹ := inv_nonneg.mpr (le_of_lt hprod_pos)
      nlinarith only [h1, hden_ge, hinv_nonneg]
    have h4 : (lam1 ^ 2 * lam2 ^ 2)⁻¹ * lam1 * lam1⁻¹ ≤ 1 * lam1⁻¹ :=
      mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (le_of_lt hlam1_pos))
    have h5 : (lam1 ^ 2 * lam2 ^ 2)⁻¹ * (lam1 * lam1⁻¹) = (lam1 ^ 2 * lam2 ^ 2)⁻¹ := by
      rw [mul_inv_cancel₀ (ne_of_gt hlam1_pos), mul_one]
    linarith [mul_assoc (lam1 ^ 2 * lam2 ^ 2)⁻¹ lam1 lam1⁻¹]
  nlinarith only [hinv_le, hEm3_pos]

/-- Universal Buckingham-Π Neo-Hookean finite-strain rupture obstruction theorem:
    for ALL `E_m > 0`, `σ_ult > 0`, `λ > 1`, `σ₂ ≥ 0`, whenever `σ₁ ≥ (E_m/3)(λ² - λ⁻¹)`
    and the dimensionless modulus-to-strength group exceeds the stretch ceiling
    `E_m / σ_ult > 3 / (λ² - λ⁻¹)`, matrix rupture `σ₁ > σ_ult` is mathematically inevitable. -/
theorem neohookean_rupture_obstruction
    (Em sigma_ult lam sigma1 sigma2 : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sigma_ult) (hlam : 1 < lam)
    (hsig2 : 0 ≤ sigma2)
    (hbound : (Em / 3) * (lam ^ 2 - lam⁻¹) ≤ sigma1)
    (hpi : Em / sigma_ult > 3 / (lam ^ 2 - lam⁻¹)) :
    sigma1 > sigma_ult := by
  have _ := hEm
  have _ := hsig2
  have hfac : 0 < lam ^ 2 - lam⁻¹ := neohookean_stretch_factor_pos lam hlam
  have hmul : Em * (lam ^ 2 - lam⁻¹) > 3 * sigma_ult := by
    have h1 : (Em / sigma_ult) * (sigma_ult * (lam ^ 2 - lam⁻¹)) >
        (3 / (lam ^ 2 - lam⁻¹)) * (sigma_ult * (lam ^ 2 - lam⁻¹)) :=
      mul_lt_mul_of_pos_right hpi (mul_pos hsig hfac)
    have hne1 : sigma_ult ≠ 0 := ne_of_gt hsig
    have hne2 : lam ^ 2 - lam⁻¹ ≠ 0 := ne_of_gt hfac
    have hlhs : (Em / sigma_ult) * (sigma_ult * (lam ^ 2 - lam⁻¹)) = Em * (lam ^ 2 - lam⁻¹) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hne1]
    have hrhs : (3 / (lam ^ 2 - lam⁻¹)) * (sigma_ult * (lam ^ 2 - lam⁻¹)) = 3 * sigma_ult := by
      rw [mul_comm sigma_ult, ← mul_assoc, div_mul_cancel₀ _ hne2]
    linarith only [h1, hlhs, hrhs]
  linarith only [hmul, hbound]

/-- Formal refutation of MIT FormalGen's Pass-4 SMP composite (`E_m = 44.7 MPa`, `σ_ult = 7.9 MPa`)
    at the exact onset of rupture `c = 0.66` (`λ₁ = 1.187`), proving `σ₁ > 7.9 MPa`. -/
theorem neohookean_formalgen_smp_refuted
    (sigma1 sigma2 : ℝ) (hsig2 : 0 ≤ sigma2)
    (hbound : ((447 / 10 : ℝ) / 3) * ((1187 / 1000 : ℝ) ^ 2 - (1187 / 1000 : ℝ)⁻¹) ≤ sigma1) :
    sigma1 > (79 / 10 : ℝ) := by
  apply neohookean_rupture_obstruction (447 / 10) (79 / 10) (1187 / 1000) sigma1 sigma2
  · norm_num
  · norm_num
  · norm_num
  · exact hsig2
  · exact hbound
  · norm_num

/-- Universal Buckingham-Π redesign safe-regime theorem:
    if `E_m / σ_ult ≤ 3 / (λ² - λ⁻¹)` and actual principal stress is bounded by the uniaxial
    envelope, then `σ₁ ≤ σ_ult` holds universally across all materials and geometries. -/
theorem neohookean_redesign_safe_regime
    (Em sigma_ult lam sigma1 : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sigma_ult) (hlam : 1 < lam)
    (hupper : sigma1 ≤ (Em / 3) * (lam ^ 2 - lam⁻¹))
    (hpi : Em / sigma_ult ≤ 3 / (lam ^ 2 - lam⁻¹)) :
    sigma1 ≤ sigma_ult := by
  have _ := hEm
  have hfac : 0 < lam ^ 2 - lam⁻¹ := neohookean_stretch_factor_pos lam hlam
  have hmul : Em * (lam ^ 2 - lam⁻¹) ≤ 3 * sigma_ult := by
    have h1 : (Em / sigma_ult) * (sigma_ult * (lam ^ 2 - lam⁻¹)) ≤
        (3 / (lam ^ 2 - lam⁻¹)) * (sigma_ult * (lam ^ 2 - lam⁻¹)) :=
      mul_le_mul_of_nonneg_right hpi (le_of_lt (mul_pos hsig hfac))
    have hne1 : sigma_ult ≠ 0 := ne_of_gt hsig
    have hne2 : lam ^ 2 - lam⁻¹ ≠ 0 := ne_of_gt hfac
    have hlhs : (Em / sigma_ult) * (sigma_ult * (lam ^ 2 - lam⁻¹)) = Em * (lam ^ 2 - lam⁻¹) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hne1]
    have hrhs : (3 / (lam ^ 2 - lam⁻¹)) * (sigma_ult * (lam ^ 2 - lam⁻¹)) = 3 * sigma_ult := by
      rw [mul_comm sigma_ult, ← mul_assoc, div_mul_cancel₀ _ hne2]
    linarith only [h1, hlhs, hrhs]
  linarith only [hmul, hupper]

/-- Pure algebraic core of radical elimination for Neo-Hookean simple shear
    (keeps `Real.sqrt` abstracted behind `r^2 = 1 + γ^2 / 4` for millisecond kernel checking). -/
lemma neohookean_chord_poly_iff_of_sq
    (mu gamma sig_lim r : ℝ)
    (hmu : 0 < mu) (hgamma : 0 ≤ gamma) (hsig : 0 < sig_lim)
    (hr_nonneg : 0 ≤ r) (hr_sq : r ^ 2 = 1 + gamma ^ 2 / 4) :
    mu * (gamma ^ 2 / 2 + gamma * r) ≤ sig_lim ↔
      mu * gamma ^ 2 * (mu + sig_lim) ≤ sig_lim ^ 2 := by
  set s := gamma ^ 2 / 2 + gamma * r
  have hs_nonneg : 0 ≤ s := by positivity
  have hmus_nonneg : 0 ≤ mu * s := mul_nonneg (le_of_lt hmu) hs_nonneg
  have hs_poly : s ^ 2 = gamma ^ 2 * (1 + s) := by
    have h1 : (s - gamma ^ 2 / 2) ^ 2 = gamma ^ 2 * (1 + gamma ^ 2 / 4) := by
      calc (s - gamma ^ 2 / 2) ^ 2 = gamma ^ 2 * r ^ 2 := by dsimp only [s]; ring
        _ = gamma ^ 2 * (1 + gamma ^ 2 / 4) := by rw [hr_sq]
    calc s ^ 2 = (s - gamma ^ 2 / 2) ^ 2 + gamma ^ 2 * s - gamma ^ 4 / 4 := by ring
      _ = gamma ^ 2 * (1 + gamma ^ 2 / 4) + gamma ^ 2 * s - gamma ^ 4 / 4 := by rw [h1]
      _ = gamma ^ 2 * (1 + s) := by ring
  have hsig1_poly : (mu * s) ^ 2 = mu * gamma ^ 2 * (mu + mu * s) := by
    calc (mu * s) ^ 2 = mu ^ 2 * s ^ 2 := by ring
      _ = mu ^ 2 * (gamma ^ 2 * (1 + s)) := by rw [hs_poly]
      _ = mu * gamma ^ 2 * (mu + mu * s) := by ring
  have hdiff : (mu + mu * s) * (sig_lim ^ 2 - mu * gamma ^ 2 * (mu + sig_lim)) =
      (sig_lim - mu * s) * (sig_lim * (mu * s) + mu * (sig_lim + mu * s)) := by
    calc (mu + mu * s) * (sig_lim ^ 2 - mu * gamma ^ 2 * (mu + sig_lim))
        = (mu + mu * s) * sig_lim ^ 2 - (mu * gamma ^ 2 * (mu + mu * s)) * (mu + sig_lim) := by ring
      _ = (mu + mu * s) * sig_lim ^ 2 - (mu * s) ^ 2 * (mu + sig_lim) := by rw [← hsig1_poly]
      _ = (sig_lim - mu * s) * (sig_lim * (mu * s) + mu * (sig_lim + mu * s)) := by ring
  have hpos_lhs : 0 < mu + mu * s := by linarith only [hmu, hmus_nonneg]
  have hpos_fac : 0 < sig_lim * (mu * s) + mu * (sig_lim + mu * s) := by
    have h1 : 0 ≤ sig_lim * (mu * s) := mul_nonneg (le_of_lt hsig) hmus_nonneg
    have h2 : 0 < mu * (sig_lim + mu * s) := mul_pos hmu (by linarith only [hsig, hmus_nonneg])
    linarith only [h1, h2]
  constructor
  · intro hle
    have hnonneg_rhs : 0 ≤ (sig_lim - mu * s) * (sig_lim * (mu * s) + mu * (sig_lim + mu * s)) :=
      mul_nonneg (by linarith only [hle]) (le_of_lt hpos_fac)
    nlinarith only [hdiff, hpos_lhs, hnonneg_rhs]
  · intro hpoly
    by_contra hgt
    push_neg at hgt
    have hneg_rhs : (sig_lim - mu * s) * (sig_lim * (mu * s) + mu * (sig_lim + mu * s)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith only [hgt]) hpos_fac
    nlinarith only [hdiff, hpos_lhs, hneg_rhs, hpoly]

/-- Exact radical-elimination equivalence for incompressible Neo-Hookean simple shear:
    `σ₁ = μ (γ²/2 + γ √(1 + γ²/4))` satisfies `σ₁ ≤ σ_lim` IF AND ONLY IF the degree-4
    rational chord-polynomial certificate `μ γ² (μ + σ_lim) ≤ σ_lim²` holds! -/
theorem neohookean_radical_to_chord_polynomial_iff
    (mu gamma sig_lim : ℝ)
    (hmu : 0 < mu) (hgamma : 0 ≤ gamma) (hsig : 0 < sig_lim) :
    mu * (gamma ^ 2 / 2 + gamma * Real.sqrt (1 + gamma ^ 2 / 4)) ≤ sig_lim ↔
      mu * gamma ^ 2 * (mu + sig_lim) ≤ sig_lim ^ 2 :=
  neohookean_chord_poly_iff_of_sq mu gamma sig_lim (Real.sqrt (1 + gamma ^ 2 / 4))
    hmu hgamma hsig (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))

/-- Cleared-denominator degree-4 chord-polynomial rupture certificate parameterized directly
    over rational fiber orientations `(c0, s0) → (ct, st)` and pitch gap `ph - w > 0`. -/
theorem neohookean_chord_polynomial_certificate
    (Em sig_lim l ph w c0 s0 ct st K_sq : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sig_lim) (hgap : 0 < ph - w)
    (hK : 0 < K_sq) (hl : 0 < l)
    (h_obstr : (Em / 3) * (K_sq * l * ((s0 - st) ^ 2 + (ct - c0) ^ 2)) * (Em / 3 + sig_lim) ≤
      sig_lim ^ 2 * (ph - w)) :
    let mu := Em / 3
    let g_sq := K_sq * (l / (ph - w)) * ((s0 - st) ^ 2 + (ct - c0) ^ 2)
    mu * g_sq * (mu + sig_lim) ≤ sig_lim ^ 2 := by
  have _ := hEm
  have _ := hsig
  have _ := hK
  have _ := hl
  dsimp only
  have hne : ph - w ≠ 0 := ne_of_gt hgap
  have hmul : (Em / 3 * (K_sq * (l / (ph - w)) * ((s0 - st) ^ 2 + (ct - c0) ^ 2)) *
      (Em / 3 + sig_lim)) * (ph - w) ≤ sig_lim ^ 2 * (ph - w) := by
    have hid : (Em / 3 * (K_sq * (l / (ph - w)) * ((s0 - st) ^ 2 + (ct - c0) ^ 2)) *
        (Em / 3 + sig_lim)) * (ph - w) =
        (Em / 3) * (K_sq * l * ((s0 - st) ^ 2 + (ct - c0) ^ 2)) * (Em / 3 + sig_lim) := by
      field_simp [hne]
      ring
    linarith only [h_obstr, hid]
  nlinarith only [hmul, hgap]

/-! ## Part C: Timoshenko Transverse-Shear Cantilever Shortfall & Grading Inversion (F1) -/

/-- Euler-Bernoulli cantilever tip stiffness `S_EB = 3 B / L³`. -/
noncomputable def eulerBernoulliStiffness (B L : ℝ) : ℝ :=
  3 * B / L ^ 3

/-- Timoshenko cantilever tip stiffness including transverse shear compliance `L / (κ_s G A)`. -/
noncomputable def timoshenkoStiffness (B L ksGA : ℝ) : ℝ :=
  (L ^ 3 / (3 * B) + L / ksGA)⁻¹

/-- Dimensionless shear-flexure Buckingham-Π group `Π_shear = 3 B / (κ_s G A L²)`.
    For a tube of outer radius `r_o` with `B = E_eff * I_tube` and `I_tube / A = c_sec * r_o²`,
    `Π_shear = (3 c_sec E_eff / (κ_s G_eff)) * (r_o / L)²`. -/
noncomputable def piShear (B L ksGA : ℝ) : ℝ :=
  3 * B / (ksGA * L ^ 2)

/-- Exact dimensionless Timoshenko-to-Euler-Bernoulli stiffness ratio identity:
    `S_Timo / S_EB = 1 / (1 + Π_shear)` for all positive `B, L, κ_s G A`. -/
theorem timoshenko_stiffness_ratio_exact
    (B L ksGA : ℝ) (hB : 0 < B) (hL : 0 < L) (hG : 0 < ksGA) :
    timoshenkoStiffness B L ksGA / eulerBernoulliStiffness B L =
      1 / (1 + piShear B L ksGA) := by
  dsimp only [timoshenkoStiffness, eulerBernoulliStiffness, piShear]
  have hBne : B ≠ 0 := ne_of_gt hB
  have hLne : L ≠ 0 := ne_of_gt hL
  have hGne : ksGA ≠ 0 := ne_of_gt hG
  have hden1 : 0 < L ^ 3 / (3 * B) + L / ksGA := by positivity
  have hden2 : 0 < 1 + 3 * B / (ksGA * L ^ 2) := by positivity
  field_simp [hBne, hLne, hGne, ne_of_gt hden1, ne_of_gt hden2]
  ring

/-- Universal Timoshenko transverse-shear shortfall obstruction theorem:
    for ANY relative tolerance `0 < ε < 1`, whenever `Π_shear > ε / (1 - ε)`, the true
    Timoshenko cantilever stiffness falls strictly below `(1 - ε) * S_EB` (explaining
    FormalGen F1's `-27.5%` drop at `L / r_o = 5`). -/
theorem timoshenko_shortfall_obstruction
    (B L ksGA eps : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hG : 0 < ksGA)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hpi : piShear B L ksGA > eps / (1 - eps)) :
    timoshenkoStiffness B L ksGA / eulerBernoulliStiffness B L < 1 - eps := by
  have _ := heps0
  rw [timoshenko_stiffness_ratio_exact B L ksGA hB hL hG]
  have h1me : 0 < 1 - eps := by linarith
  have hpi_pos : 0 < piShear B L ksGA := by
    dsimp only [piShear]; positivity
  have hden : 0 < 1 + piShear B L ksGA := by linarith
  have hmul : piShear B L ksGA * (1 - eps) > eps := by
    have h1 := mul_lt_mul_of_pos_right hpi h1me
    have hne : 1 - eps ≠ 0 := ne_of_gt h1me
    have hrhs : eps / (1 - eps) * (1 - eps) = eps := by field_simp [hne]
    linarith
  apply real_div_lt_of_lt_mul hden
  nlinarith only [hmul]

/-- Universal Timoshenko grading-inversion obstruction theorem:
    even when Euler-Bernoulli predicts a positive radial-grading advantage `χ_EB = B_g / B_h > 1`,
    whenever the graded tube's transverse shear group satisfies
    `1 + Π_shear_g > (B_g / B_h) * (1 + Π_shear_h)`, the true Timoshenko grading ratio
    INVERTS to `χ_Timo = S_Timo_g / S_Timo_h < 1` (explaining FormalGen F1's `χ_A = 0.958 < 1`
    at `L / r_o = 5` despite `χ_EB = 1.167 > 1`!). -/
theorem timoshenko_grading_inversion_obstruction
    (B_g B_h L ksGA_g ksGA_h : ℝ)
    (hBg : 0 < B_g) (hBh : 0 < B_h) (hL : 0 < L) (hGg : 0 < ksGA_g) (hGh : 0 < ksGA_h)
    (hchi_EB : 1 < B_g / B_h)
    (hInv : (B_g / B_h) * (1 + piShear B_h L ksGA_h) < 1 + piShear B_g L ksGA_g) :
    timoshenkoStiffness B_g L ksGA_g / timoshenkoStiffness B_h L ksGA_h < 1 := by
  have _ := hchi_EB
  have hEBg_pos : 0 < eulerBernoulliStiffness B_g L := by
    dsimp only [eulerBernoulliStiffness]; positivity
  have hEBh_pos : 0 < eulerBernoulliStiffness B_h L := by
    dsimp only [eulerBernoulliStiffness]; positivity
  have hTg_eq : timoshenkoStiffness B_g L ksGA_g =
      eulerBernoulliStiffness B_g L / (1 + piShear B_g L ksGA_g) := by
    have h := timoshenko_stiffness_ratio_exact B_g L ksGA_g hBg hL hGg
    have hne := ne_of_gt hEBg_pos
    field_simp [hne] at h ⊢
    linarith
  have hTh_eq : timoshenkoStiffness B_h L ksGA_h =
      eulerBernoulliStiffness B_h L / (1 + piShear B_h L ksGA_h) := by
    have h := timoshenko_stiffness_ratio_exact B_h L ksGA_h hBh hL hGh
    have hne := ne_of_gt hEBh_pos
    field_simp [hne] at h ⊢
    linarith
  have hpi_g : 0 < 1 + piShear B_g L ksGA_g := by dsimp only [piShear]; positivity
  have hpi_h : 0 < 1 + piShear B_h L ksGA_h := by dsimp only [piShear]; positivity
  have hTh_pos : 0 < timoshenkoStiffness B_h L ksGA_h := by
    rw [hTh_eq]; positivity
  rw [div_lt_one hTh_pos, hTg_eq, hTh_eq]
  dsimp only [eulerBernoulliStiffness]
  have hBh_ne : B_h ≠ 0 := ne_of_gt hBh
  have hmul : B_g * (1 + piShear B_h L ksGA_h) < B_h * (1 + piShear B_g L ksGA_g) := by
    have h1 := mul_lt_mul_of_pos_left hInv hBh
    have hlhs : B_h * (B_g / B_h * (1 + piShear B_h L ksGA_h)) =
        B_g * (1 + piShear B_h L ksGA_h) := by
      field_simp [hBh_ne]
    linarith
  apply real_div_lt_div_of_mul_lt hpi_g hpi_h
  have hl : 3 * B_g / L ^ 3 * (1 + piShear B_h L ksGA_h) =
      (3 / L ^ 3) * (B_g * (1 + piShear B_h L ksGA_h)) := by ring
  have hr : 3 * B_h / L ^ 3 * (1 + piShear B_g L ksGA_g) =
      (3 / L ^ 3) * (B_h * (1 + piShear B_g L ksGA_g)) := by ring
  rw [hl, hr]
  exact mul_lt_mul_of_pos_left hmul (by positivity)

/-- Universal Timoshenko safe-slenderness regime theorem:
    when `Π_shear ≤ ε_tol / (1 - ε_tol)` (equivalently `(L / r_o)² ≥ c_sec_ratio / ε_tol`),
    the Timoshenko cantilever retains at least `(1 - ε_tol)` of its Euler-Bernoulli stiffness. -/
theorem timoshenko_slenderness_safe_regime
    (B L ksGA eps_tol : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hG : 0 < ksGA)
    (heps0 : 0 < eps_tol) (heps1 : eps_tol < 1)
    (hpi : piShear B L ksGA ≤ eps_tol / (1 - eps_tol)) :
    1 - eps_tol ≤ timoshenkoStiffness B L ksGA / eulerBernoulliStiffness B L := by
  have _ := heps0
  rw [timoshenko_stiffness_ratio_exact B L ksGA hB hL hG]
  have h1me : 0 < 1 - eps_tol := by linarith
  have hpi_pos : 0 < piShear B L ksGA := by dsimp only [piShear]; positivity
  have hden : 0 < 1 + piShear B L ksGA := by linarith
  have hmul : piShear B L ksGA * (1 - eps_tol) ≤ eps_tol := by
    have h1 := mul_le_mul_of_nonneg_right hpi (le_of_lt h1me)
    have hne : 1 - eps_tol ≠ 0 := ne_of_gt h1me
    have hrhs : eps_tol / (1 - eps_tol) * (1 - eps_tol) = eps_tol := by field_simp [hne]
    linarith
  apply real_le_div_of_mul_le hden
  nlinarith only [hmul]

/-! ## Part D: Compositional Zero-Search Chain Assembly Theorem -/

/-- Full design parameter record for a graded adaptive composite stem. -/
structure GradedStemDesign where
  Em : ℝ
  E_D : ℝ
  E_A : ℝ
  I_inner : ℝ
  I_outer : ℝ
  sigma_ult : ℝ
  lam : ℝ
  sigma1 : ℝ
  B_g : ℝ
  L : ℝ
  ksGA : ℝ
  eps_tol : ℝ

/-- Base FormalGen Euler-Bernoulli stiffening law packaged as a `PhysicalLaw`. -/
def formalGenBaseLaw : PhysicalLaw GradedStemDesign where
  admissible := fun d =>
    0 < d.Em ∧ 0 < d.E_D ∧ d.E_D < d.E_A ∧ 0 < d.I_inner ∧ 0 < d.I_outer
  property := fun d =>
    let B_D := d.Em * d.I_inner + d.E_D * d.I_outer
    let B_A := d.Em * d.I_inner + d.E_A * d.I_outer
    1 < B_A / B_D
  sound := fun d ⟨hEm, hED, hEA, hIi, hIo⟩ =>
    (graded_tube_stiffening_monotone d.Em d.E_D d.E_A d.I_inner d.I_outer
      hEm hED hEA hIi hIo).2.2

/-- Physical domain guard for the Neo-Hookean finite-strain rupture manifold. -/
def neoHookeanDomain (d : GradedStemDesign) : Prop :=
  0 < d.Em ∧ 0 < d.sigma_ult ∧ 1 < d.lam ∧ d.sigma1 = neoHookeanUniaxial d.Em d.lam

/-- Synthesized Neo-Hookean finite-strain rupture obstruction certificate (F3).
    `safe_sound` dispatches to `neohookean_redesign_safe_regime` (`σ₁ ≤ σ_ult`), and
    `obstructs` genuinely dispatches to `neohookean_rupture_obstruction` (`σ₁ > σ_ult`). -/
def neoHookeanObstruction : ObstructionCertificate GradedStemDesign where
  safePrecondition := fun d =>
    neoHookeanDomain d ∧ d.Em / d.sigma_ult ≤ 3 / (d.lam ^ 2 - d.lam⁻¹)
  safeProperty := fun d => d.sigma1 ≤ d.sigma_ult
  continuumFailure := fun d => ¬ neoHookeanDomain d ∨ d.sigma1 > d.sigma_ult
  safe_sound := fun d ⟨⟨hEm, hsig, hlam, heq⟩, hpi⟩ =>
    neohookean_redesign_safe_regime d.Em d.sigma_ult d.lam d.sigma1
      hEm hsig hlam (le_of_eq heq) hpi
  obstructs := fun d hnot => by
    by_cases hdom : neoHookeanDomain d
    · right
      rcases hdom with ⟨hEm, hsig, hlam, heq⟩
      have hgt : d.Em / d.sigma_ult > 3 / (d.lam ^ 2 - d.lam⁻¹) :=
        lt_of_not_ge (fun hle => hnot ⟨⟨hEm, hsig, hlam, heq⟩, hle⟩)
      exact neohookean_rupture_obstruction d.Em d.sigma_ult d.lam d.sigma1 0
        hEm hsig hlam (le_refl 0) (le_of_eq heq.symm) hgt
    · left
      exact hdom

/-- Physical domain guard for the Timoshenko transverse-shear cantilever regime. -/
def timoshenkoDomain (d : GradedStemDesign) : Prop :=
  0 < d.B_g ∧ 0 < d.L ∧ 0 < d.ksGA ∧ 0 < d.eps_tol ∧ d.eps_tol < 1

/-- Synthesized Timoshenko transverse-shear slenderness obstruction certificate (F1).
    `safe_sound` dispatches to `timoshenko_slenderness_safe_regime`, and `obstructs`
    genuinely dispatches to `timoshenko_shortfall_obstruction` (`S_Timo / S_EB < 1 - ε_tol`). -/
def timoshenkoObstruction : ObstructionCertificate GradedStemDesign where
  safePrecondition := fun d =>
    timoshenkoDomain d ∧ piShear d.B_g d.L d.ksGA ≤ d.eps_tol / (1 - d.eps_tol)
  safeProperty := fun d =>
    1 - d.eps_tol ≤ timoshenkoStiffness d.B_g d.L d.ksGA / eulerBernoulliStiffness d.B_g d.L
  continuumFailure := fun d =>
    ¬ timoshenkoDomain d ∨
      timoshenkoStiffness d.B_g d.L d.ksGA / eulerBernoulliStiffness d.B_g d.L < 1 - d.eps_tol
  safe_sound := fun d ⟨⟨hB, hL, hG, he0, he1⟩, hpi⟩ =>
    timoshenko_slenderness_safe_regime d.B_g d.L d.ksGA d.eps_tol hB hL hG he0 he1 hpi
  obstructs := fun d hnot => by
    by_cases hdom : timoshenkoDomain d
    · right
      rcases hdom with ⟨hB, hL, hG, he0, he1⟩
      have hgt : piShear d.B_g d.L d.ksGA > d.eps_tol / (1 - d.eps_tol) :=
        lt_of_not_ge (fun hle => hnot ⟨⟨hB, hL, hG, he0, he1⟩, hle⟩)
      exact timoshenko_shortfall_obstruction d.B_g d.L d.ksGA d.eps_tol hB hL hG he0 he1 hgt
    · left
      exact hdom

/-- Compositional zero-search assembly theorem: combining FormalGen's base stiffening law
    with BOTH synthesized continuum obstruction certificates (F3 Neo-Hookean + F1 Timoshenko)
    produces a certified coupled safe-design certificate with ZERO new proof search. -/
def solidMechanicsCoupledCertificate : CoupledCertificate GradedStemDesign :=
  composeLawWithObstruction formalGenBaseLaw
    (combineObstructions neoHookeanObstruction timoshenkoObstruction)

theorem solid_mechanics_coupled_safe_certificate
    (d : GradedStemDesign)
    (hdom : solidMechanicsCoupledCertificate.refinedDomain d) :
    solidMechanicsCoupledCertificate.baseProperty d ∧
      solidMechanicsCoupledCertificate.safeProperty d :=
  solidMechanicsCoupledCertificate.sound d hdom

end SeamForge.SolidMechanics
