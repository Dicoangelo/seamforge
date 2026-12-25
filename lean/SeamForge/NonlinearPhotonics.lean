import SeamForge.Prelude

/-!
# SeamForge Nonlinear Photonics: Linear Fabry-Pérot / DBR Base Law + Nonlinear Obstructions

Domain 2 (Electromagnetism & Coupled Thermo-Optic Wave Physics):
1. Universally quantified (`∀`) linear quarter-wave DBR mirror reflectivity, cavity finesse,
   effective cavity order, quality factor `Q`, and unit lossless resonant transmission.
2. Universally quantified (`∀`) nonlinear Kerr + Two-Photon Absorption (TPA) + thermo-optic
   bistability/detuning collapse obstructions in dimensionless groups (`Π_Kerr`, `Π_TPA`, `Π_th`).
3. Universal cubic-finesse scaling ceiling (`Π_th_TPA ∝ F³`, `Π_Kerr ∝ F²`) and dielectric
   standing-wave breakdown obstruction.
4. Safe-regime polynomial certificate and zero-search compositional chain assembly.
-/

namespace SeamForge.NonlinearPhotonics

/-! ## Part A: Linear Fabry-Pérot / DBR Resonance Base Law -/

/-- Exact quarter-wave DBR mirror power reflectivity `R = ((ρ - n_H) / (ρ + n_H))²`
    where `ρ = (n_H / n_L)^{2N} > n_H`. -/
noncomputable def dbrReflectivity (rho nH : ℝ) : ℝ :=
  ((rho - nH) / (rho + nH)) ^ 2

/-- Fabry-Pérot cavity finesse `ℱ = π √R / (1 - R)`. -/
noncomputable def cavityFinesse (R : ℝ) : ℝ :=
  Real.pi * Real.sqrt R / (1 - R)

/-- Effective optical cavity order `m_eff = m_cav + n_H / (n_H - n_L)`. -/
noncomputable def effectiveOrder (m_cav nH nL : ℝ) : ℝ :=
  m_cav + nH / (nH - nL)

/-- Lorentzian nonlinear cavity resonant transmission as a function of dimensionless total
    fractional absorption `ξ_abs = Π_lin + Π_TPA` and total phase detuning `ξ_det = Π_th + Π_Kerr`. -/
noncomputable def lorentzianTransmission (xi_abs xi_det : ℝ) : ℝ :=
  1 / ((1 + xi_abs / 2) ^ 2 + xi_det ^ 2)

/-- Universal linear DBR reflectivity strict bounds `0 < R < 1` whenever `0 < n_H < ρ`. -/
theorem dbr_reflectivity_bounds
    (rho nH : ℝ) (hnH : 0 < nH) (hrho : nH < rho) :
    0 < dbrReflectivity rho nH ∧ dbrReflectivity rho nH < 1 := by
  dsimp only [dbrReflectivity]
  have hnum : 0 < rho - nH := by linarith
  have hden : 0 < rho + nH := by linarith
  have hfrac_pos : 0 < (rho - nH) / (rho + nH) := div_pos hnum hden
  have hfrac_lt_one : (rho - nH) / (rho + nH) < 1 := by
    rw [div_lt_one hden]
    linarith
  constructor
  · positivity
  · nlinarith

/-- Universal linear cavity quality factor positivity and exact lossless resonance `T_lin = 1`. -/
theorem linear_fabry_perot_resonance_law
    (rho nH nL m_cav : ℝ)
    (hnL : 0 < nL) (hcontrast : nL < nH) (hrho : nH < rho) (hm : 0 < m_cav) :
    let R := dbrReflectivity rho nH
    let F := cavityFinesse R
    let m_eff := effectiveOrder m_cav nH nL
    0 < R ∧ R < 1 ∧ 0 < F ∧ 0 < m_eff * F ∧ lorentzianTransmission 0 0 = 1 := by
  have hnH : 0 < nH := by linarith
  obtain ⟨hR0, hR1⟩ := dbr_reflectivity_bounds rho nH hnH hrho
  dsimp only [cavityFinesse, effectiveOrder, lorentzianTransmission]
  have h1mR : 0 < 1 - dbrReflectivity rho nH := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (dbrReflectivity rho nH) := Real.sqrt_pos.mpr hR0
  have hF : 0 < Real.pi * Real.sqrt (dbrReflectivity rho nH) / (1 - dbrReflectivity rho nH) :=
    div_pos (mul_pos hpi hsqrt) h1mR
  have hdiff : 0 < nH - nL := by linarith
  have hmeff : 0 < m_cav + nH / (nH - nL) := by positivity
  refine ⟨hR0, hR1, hF, mul_pos hmeff hF, ?_⟩
  norm_num

/-! ## Part B: Nonlinear Kerr + TPA + Thermo-Optic Obstruction Theorems -/

/-- Universal Kerr + TPA + thermo-optic resonant transmission collapse obstruction:
    in dimensionless groups `Π_lin ≥ 0`, `Π_TPA ≥ 0`, `Π_th ≥ 0`, `Π_Kerr ≥ 0`,
    whenever the combined nonlinear perturbation exceeds the critical Lorentzian radius
    `(1 + (Π_lin + Π_TPA)/2)² + (Π_th + Π_Kerr)² > (1 + Ξ_crit)²` where `T_min (1 + Ξ_crit)² = 1`,
    resonant transmission collapses strictly below `T_min`. -/
theorem photonics_detuning_collapse_obstruction
    (Pi_lin Pi_TPA Pi_th Pi_Kerr Xi_crit T_min : ℝ)
    (hlin : 0 ≤ Pi_lin) (htpa : 0 ≤ Pi_TPA) (hth : 0 ≤ Pi_th) (hkerr : 0 ≤ Pi_Kerr)
    (hXi : 0 < Xi_crit) (hT : 0 < T_min)
    (hcal : T_min * (1 + Xi_crit) ^ 2 = 1)
    (hobstr : (1 + Xi_crit) ^ 2 < (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2) :
    lorentzianTransmission (Pi_lin + Pi_TPA) (Pi_th + Pi_Kerr) < T_min := by
  have _ := hlin
  have _ := htpa
  have _ := hth
  have _ := hkerr
  have _ := hT
  dsimp only [lorentzianTransmission]
  have hcrit_pos : 0 < (1 + Xi_crit) ^ 2 := by positivity
  have hden_pos : 0 < (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 := by linarith
  apply real_div_lt_of_lt_mul hden_pos
  nlinarith only [hT, hcal, hobstr]

/-- Individual-channel Kerr obstruction corollary: if `Π_Kerr > √((1 + Ξ_crit)² - 1)` —
    in particular if `Π_Kerr > 1 + Ξ_crit` — then Kerr phase detuning ALONE collapses transmission
    below `T_min`, regardless of how small linear loss or TPA are. -/
theorem photonics_kerr_alone_obstruction
    (Pi_lin Pi_TPA Pi_th Pi_Kerr Xi_crit T_min : ℝ)
    (hlin : 0 ≤ Pi_lin) (htpa : 0 ≤ Pi_TPA) (hth : 0 ≤ Pi_th) (hkerr : 0 ≤ Pi_Kerr)
    (hXi : 0 < Xi_crit) (hT : 0 < T_min)
    (hcal : T_min * (1 + Xi_crit) ^ 2 = 1)
    (hKerr_hi : 1 + Xi_crit < Pi_Kerr) :
    lorentzianTransmission (Pi_lin + Pi_TPA) (Pi_th + Pi_Kerr) < T_min := by
  apply photonics_detuning_collapse_obstruction Pi_lin Pi_TPA Pi_th Pi_Kerr Xi_crit T_min
    hlin htpa hth hkerr hXi hT hcal
  have h1 : 1 ≤ (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 := by nlinarith
  have h2 : (1 + Xi_crit) ^ 2 < (Pi_th + Pi_Kerr) ^ 2 := by nlinarith
  linarith

/-- Universal cubic-finesse thermo-optic TPA scaling obstruction:
    with cavity build-up `I_cav = c_F * F * I_in` and `Q = m_eff * F`, Kerr detuning scales
    quadratically (`∝ F²`) while TPA-driven thermo-optic detuning scales CUBICALLY (`∝ F³`).
    Hence for any positive optical/thermal material coefficients, exceeding the cubic finesse
    ceiling guarantees `Π_th_TPA > Xi_bound`. -/
theorem photonics_cubic_finesse_scaling_obstruction
    (F m_eff c_F I_in beta_TPA L_eff dn_dT R_th nH Xi_bound : ℝ)
    (hF : 0 < F) (hm : 0 < m_eff) (hc : 0 < c_F) (hI : 0 < I_in)
    (hb : 0 < beta_TPA) (hL : 0 < L_eff) (hdn : 0 < dn_dT) (hR : 0 < R_th) (hnH : 0 < nH)
    (hceil : nH * Xi_bound <
      (3 / 4) * m_eff * dn_dT * R_th * beta_TPA * L_eff * c_F ^ 2 * I_in ^ 2 * F ^ 3) :
    let Q := m_eff * F
    let I_cav := c_F * F * I_in
    let q_tpa := (3 / 2) * beta_TPA * I_cav ^ 2 * L_eff
    let Pi_th_tpa := (Q / nH) * dn_dT * ((1 / 2) * q_tpa * R_th)
    Xi_bound < Pi_th_tpa := by
  have _ := hF; have _ := hm; have _ := hc; have _ := hI
  have _ := hb; have _ := hL; have _ := hdn; have _ := hR
  dsimp only
  have hnH_ne : nH ≠ 0 := ne_of_gt hnH
  have heq : m_eff * F / nH * dn_dT * (1 / 2 * (3 / 2 * beta_TPA * (c_F * F * I_in) ^ 2 * L_eff) * R_th) =
      ((3 / 4) * m_eff * dn_dT * R_th * beta_TPA * L_eff * c_F ^ 2 * I_in ^ 2 * F ^ 3) / nH := by
    field_simp [hnH_ne]
    ring
  rw [heq]
  exact real_lt_div_of_mul_lt hnH (by linarith only [hceil])

/-- Standing-wave dielectric breakdown obstruction:
    when circulating intensity `2 ρ I_in` exceeds `ε₀ c η_bd² E_bd²`, peak internal electric field
    strictly breaches the breakdown margin `η_bd E_bd`. -/
theorem photonics_dielectric_breakdown_obstruction
    (rho I_in eps0_c eta_bd E_bd E_peak : ℝ)
    (hrho : 0 < rho) (hI : 0 < I_in) (heps : 0 < eps0_c) (heta : 0 < eta_bd) (hEbd : 0 < E_bd)
    (hEpeak_nonneg : 0 ≤ E_peak)
    (hfield : eps0_c * E_peak ^ 2 ≥ 2 * rho * I_in)
    (hobstr : eps0_c * eta_bd ^ 2 * E_bd ^ 2 < 2 * rho * I_in) :
    eta_bd * E_bd < E_peak := by
  have _ := hrho; have _ := hI; have _ := heta; have _ := hEbd
  have hsq : (eta_bd * E_bd) ^ 2 < E_peak ^ 2 := by nlinarith
  nlinarith

/-! ## Part C: Safe-Regime Certificate & Zero-Search Compositional Assembly -/

/-- Universal nonlinear photonics safe-regime polynomial certificate:
    whenever `(1 + (Π_lin + Π_TPA)/2)² + (Π_th + Π_Kerr)² ≤ (1 + Ξ_crit)²` with
    `T_min (1 + Ξ_crit)² ≤ 1` and dielectric field bound `2 ρ I_in ≤ ε₀ c η_bd² E_bd²`,
    the cavity simultaneously guarantees high nonlinear transmission `T_nl ≥ T_min` AND
    dielectric breakdown safety `E_peak ≤ η_bd E_bd`. -/
theorem photonics_safe_regime_certificate
    (Pi_lin Pi_TPA Pi_th Pi_Kerr Xi_crit T_min rho I_in eps0_c eta_bd E_bd E_peak : ℝ)
    (hlin : 0 ≤ Pi_lin) (htpa : 0 ≤ Pi_TPA) (hth : 0 ≤ Pi_th) (hkerr : 0 ≤ Pi_Kerr)
    (hXi : 0 < Xi_crit) (hT : 0 < T_min)
    (hcal : T_min * (1 + Xi_crit) ^ 2 ≤ 1)
    (hsafe_nl : (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 ≤ (1 + Xi_crit) ^ 2)
    (heps : 0 < eps0_c) (heta : 0 < eta_bd) (hEbd : 0 < E_bd) (hEpeak : 0 ≤ E_peak)
    (hfield : eps0_c * E_peak ^ 2 ≤ 2 * rho * I_in)
    (hsafe_bd : 2 * rho * I_in ≤ eps0_c * eta_bd ^ 2 * E_bd ^ 2) :
    T_min ≤ lorentzianTransmission (Pi_lin + Pi_TPA) (Pi_th + Pi_Kerr) ∧
      E_peak ≤ eta_bd * E_bd := by
  have _ := hlin; have _ := htpa; have _ := hth; have _ := hkerr
  have _ := hXi; have _ := hT
  dsimp only [lorentzianTransmission]
  have hden_pos : 0 < (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 := by
    have h1 : 1 ≤ (1 + (Pi_lin + Pi_TPA) / 2) ^ 2 := by nlinarith
    have h2 : 0 ≤ (Pi_th + Pi_Kerr) ^ 2 := sq_nonneg _
    linarith
  constructor
  · apply real_le_div_of_mul_le hden_pos
    nlinarith only [hT, hcal, hsafe_nl]
  · have hprod_pos : 0 < eta_bd * E_bd := mul_pos heta hEbd
    have hsq : E_peak ^ 2 ≤ (eta_bd * E_bd) ^ 2 := by
      have h1 : eps0_c * E_peak ^ 2 ≤ eps0_c * (eta_bd * E_bd) ^ 2 := by
        have hrhs : eps0_c * (eta_bd * E_bd) ^ 2 = eps0_c * eta_bd ^ 2 * E_bd ^ 2 := by ring
        linarith only [hfield, hsafe_bd, hrhs]
      nlinarith only [h1, heps]
    nlinarith only [hsq, hEpeak, hprod_pos]

/-- Full design parameter record for a nonlinear DBR optical microcavity. -/
structure CavityDesign where
  rho : ℝ
  nH : ℝ
  nL : ℝ
  m_cav : ℝ
  Pi_lin : ℝ
  Pi_TPA : ℝ
  Pi_th : ℝ
  Pi_Kerr : ℝ
  Xi_crit : ℝ
  T_min : ℝ
  I_in : ℝ
  eps0_c : ℝ
  eta_bd : ℝ
  E_bd : ℝ
  E_peak : ℝ

def linearCavityBaseLaw : PhysicalLaw CavityDesign where
  admissible := fun d => 0 < d.nL ∧ d.nL < d.nH ∧ d.nH < d.rho ∧ 0 < d.m_cav
  property := fun d =>
    0 < dbrReflectivity d.rho d.nH ∧ dbrReflectivity d.rho d.nH < 1 ∧
      0 < effectiveOrder d.m_cav d.nH d.nL * cavityFinesse (dbrReflectivity d.rho d.nH) ∧
      lorentzianTransmission 0 0 = 1
  sound := fun d ⟨hnL, hcon, hrho, hm⟩ => by
    have h := linear_fabry_perot_resonance_law d.rho d.nH d.nL d.m_cav hnL hcon hrho hm
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Physical domain & constitutive calibration guard for the nonlinear optical microcavity. -/
def nonlinearCavityDomain (d : CavityDesign) : Prop :=
  0 ≤ d.Pi_lin ∧ 0 ≤ d.Pi_TPA ∧ 0 ≤ d.Pi_th ∧ 0 ≤ d.Pi_Kerr ∧
    0 < d.Xi_crit ∧ 0 < d.T_min ∧ d.T_min * (1 + d.Xi_crit) ^ 2 = 1 ∧
    0 < d.rho ∧ 0 < d.I_in ∧ 0 < d.eps0_c ∧ 0 < d.eta_bd ∧ 0 < d.E_bd ∧ 0 ≤ d.E_peak ∧
    d.eps0_c * d.E_peak ^ 2 = 2 * d.rho * d.I_in

/-- Synthesized dual-channel nonlinear photonics obstruction certificate.
    `safe_sound` dispatches to `photonics_safe_regime_certificate`, and `obstructs` genuinely
    dispatches to `photonics_detuning_collapse_obstruction` (`T_nl < T_min`) or
    `photonics_dielectric_breakdown_obstruction` (`E_peak > η_bd E_bd`). -/
def nonlinearCavityObstruction : ObstructionCertificate CavityDesign where
  safePrecondition := fun d =>
    nonlinearCavityDomain d ∧
      (1 + (d.Pi_lin + d.Pi_TPA) / 2) ^ 2 + (d.Pi_th + d.Pi_Kerr) ^ 2 ≤ (1 + d.Xi_crit) ^ 2 ∧
      2 * d.rho * d.I_in ≤ d.eps0_c * d.eta_bd ^ 2 * d.E_bd ^ 2
  safeProperty := fun d =>
    d.T_min ≤ lorentzianTransmission (d.Pi_lin + d.Pi_TPA) (d.Pi_th + d.Pi_Kerr) ∧
      d.E_peak ≤ d.eta_bd * d.E_bd
  continuumFailure := fun d =>
    ¬ nonlinearCavityDomain d ∨
      lorentzianTransmission (d.Pi_lin + d.Pi_TPA) (d.Pi_th + d.Pi_Kerr) < d.T_min ∨
      d.eta_bd * d.E_bd < d.E_peak
  safe_sound := fun d ⟨hdom, hnl, hbd⟩ => by
    rcases hdom with ⟨hlin, htpa, hth, hkerr, hXi, hT, hcal, _, _, heps, heta, hEbd, hEpeak, hfield⟩
    exact photonics_safe_regime_certificate d.Pi_lin d.Pi_TPA d.Pi_th d.Pi_Kerr d.Xi_crit d.T_min
      d.rho d.I_in d.eps0_c d.eta_bd d.E_bd d.E_peak
      hlin htpa hth hkerr hXi hT (le_of_eq hcal) hnl heps heta hEbd hEpeak (le_of_eq hfield) hbd
  obstructs := fun d hnot => by
    by_cases hdom : nonlinearCavityDomain d
    · rcases hdom with ⟨hlin, htpa, hth, hkerr, hXi, hT, hcal, hrho, hI, heps, heta, hEbd, hEpeak, hfield⟩
      by_cases hnl : (1 + (d.Pi_lin + d.Pi_TPA) / 2) ^ 2 + (d.Pi_th + d.Pi_Kerr) ^ 2 ≤ (1 + d.Xi_crit) ^ 2
      · right; right
        have hbd_viol : d.eps0_c * d.eta_bd ^ 2 * d.E_bd ^ 2 < 2 * d.rho * d.I_in :=
          lt_of_not_ge (fun hbd => hnot ⟨⟨hlin, htpa, hth, hkerr, hXi, hT, hcal, hrho, hI, heps, heta, hEbd, hEpeak, hfield⟩, hnl, hbd⟩)
        exact photonics_dielectric_breakdown_obstruction d.rho d.I_in d.eps0_c d.eta_bd d.E_bd d.E_peak
          hrho hI heps heta hEbd hEpeak (ge_of_eq hfield) hbd_viol
      · right; left
        have hnl_viol : (1 + d.Xi_crit) ^ 2 < (1 + (d.Pi_lin + d.Pi_TPA) / 2) ^ 2 + (d.Pi_th + d.Pi_Kerr) ^ 2 :=
          lt_of_not_ge hnl
        exact photonics_detuning_collapse_obstruction d.Pi_lin d.Pi_TPA d.Pi_th d.Pi_Kerr d.Xi_crit d.T_min
          hlin htpa hth hkerr hXi hT hcal hnl_viol
    · left
      exact hdom

/-- Zero-search compositional assembly of linear DBR resonance + nonlinear Kerr/TPA/thermo-optic
    obstruction into a coupled safe microcavity certificate. -/
def photonicsCoupledCertificate : CoupledCertificate CavityDesign :=
  composeLawWithObstruction linearCavityBaseLaw nonlinearCavityObstruction

theorem photonics_coupled_safe_certificate
    (d : CavityDesign)
    (hdom : photonicsCoupledCertificate.refinedDomain d) :
    photonicsCoupledCertificate.baseProperty d ∧
      photonicsCoupledCertificate.safeProperty d :=
  photonicsCoupledCertificate.sound d hdom

end SeamForge.NonlinearPhotonics
