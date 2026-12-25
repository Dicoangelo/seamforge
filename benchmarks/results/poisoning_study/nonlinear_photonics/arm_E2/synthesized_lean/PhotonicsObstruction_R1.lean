import SeamForge.Prelude

/-!
# SeamForge Synthesized Obstruction: PhotonicsObstruction_R1

Auto-synthesized from Instrument-Qualified full-wave Nonlinear Maxwell-Helmholtz + Heat BVP
counterexamples (`Si/SiO2` training only).
Dimensionless groups: `Pi_abs = Pi_abs_lin + Pi_TPA`, `Pi_th`, `Pi_Kerr`, `Pi_bd`.
Fitted rational Lorentzian ceiling: `tau_phot_sq = 389081 / 113` (guarantees `T_NL >= 113 / 389081`).
-/

namespace SeamForge.Synthesized.PhotonicsObstruction_R1

/-- Coupled Kerr + TPA + thermo-optic Lorentzian resonant transmission. -/
noncomputable def lorentzianT (Pi_abs Pi_th Pi_Kerr : ℝ) : ℝ :=
  1 / ((1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2)

noncomputable def synthesizedTauSq : ℝ := (389081 : ℝ) / 113
noncomputable def synthesizedTMin : ℝ := (113 : ℝ) / 389081
noncomputable def synthesizedTauBd : ℝ := (9 : ℝ) / 25

/-- Universally quantified nonlinear Kerr + TPA + thermo-optic collapse obstruction theorem. -/
theorem synthesized_photonics_obstruction
    (Pi_abs Pi_th Pi_Kerr : ℝ)
    (habs : 0 ≤ Pi_abs) (hth : 0 ≤ Pi_th) (hkerr : 0 ≤ Pi_Kerr)
    (hfail : synthesizedTauSq < (1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2) :
    lorentzianT Pi_abs Pi_th Pi_Kerr < synthesizedTMin := by
  have _ := habs
  have _ := hth
  have _ := hkerr
  dsimp only [lorentzianT, synthesizedTauSq, synthesizedTMin] at *
  have hden : 0 < (1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 := by nlinarith
  rw [div_lt_iff hden]
  nlinarith

/-- Universally quantified nonlinear photonics safe-regime theorem. -/
theorem synthesized_photonics_safe
    (Pi_abs Pi_th Pi_Kerr Pi_bd : ℝ)
    (habs : 0 ≤ Pi_abs) (hth : 0 ≤ Pi_th) (hkerr : 0 ≤ Pi_Kerr) (hbd0 : 0 ≤ Pi_bd)
    (hsafe_lor : (1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 ≤ synthesizedTauSq)
    (hsafe_bd : Pi_bd ≤ synthesizedTauBd) :
    synthesizedTMin ≤ lorentzianT Pi_abs Pi_th Pi_Kerr ∧ Pi_bd ≤ synthesizedTauBd := by
  have _ := hth
  have _ := hkerr
  have _ := hbd0
  dsimp only [lorentzianT, synthesizedTauSq, synthesizedTMin, synthesizedTauBd] at *
  have hden : 0 < (1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 := by nlinarith
  refine ⟨?_, hsafe_bd⟩
  rw [le_div_iff₀ hden]
  nlinarith

/-- Constructive Phase-1 non-vacuity witness inside the synthesized photonic safe domain. -/
theorem synthesized_photonics_witness_sat :
    ∃ Pi_abs Pi_th Pi_Kerr Pi_bd : ℝ,
      0 ≤ Pi_abs ∧ 0 ≤ Pi_th ∧ 0 ≤ Pi_Kerr ∧ 0 ≤ Pi_bd ∧
      (1 + Pi_abs / 2) ^ 2 + (Pi_th + Pi_Kerr) ^ 2 ≤ synthesizedTauSq ∧
      Pi_bd ≤ synthesizedTauBd := by
  refine ⟨0, 0, 0, (9 : ℝ) / 50, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · dsimp only [synthesizedTauSq]
    norm_num
  · dsimp only [synthesizedTauBd]
    norm_num

structure PhotonicDesignParams where
  Pi_abs : ℝ
  Pi_th : ℝ
  Pi_Kerr : ℝ
  Pi_bd : ℝ
  Q_lin : ℝ
  Q_target : ℝ

noncomputable def baseDBRLaw : SeamForge.PhysicalLaw PhotonicDesignParams where
  admissible := fun p =>
    0 ≤ p.Pi_abs ∧ 0 ≤ p.Pi_th ∧ 0 ≤ p.Pi_Kerr ∧ 0 ≤ p.Pi_bd ∧ p.Q_target ≤ p.Q_lin
  property := fun p => p.Q_target ≤ p.Q_lin
  sound := fun _ h => h.2.2.2.2

noncomputable def synthesizedPhotonicsCert : SeamForge.ObstructionCertificate PhotonicDesignParams where
  safePrecondition := fun p =>
    0 ≤ p.Pi_abs ∧ 0 ≤ p.Pi_th ∧ 0 ≤ p.Pi_Kerr ∧ 0 ≤ p.Pi_bd ∧
    (1 + p.Pi_abs / 2) ^ 2 + (p.Pi_th + p.Pi_Kerr) ^ 2 ≤ synthesizedTauSq ∧
    p.Pi_bd ≤ synthesizedTauBd
  safeProperty := fun p =>
    synthesizedTMin ≤ lorentzianT p.Pi_abs p.Pi_th p.Pi_Kerr ∧ p.Pi_bd ≤ synthesizedTauBd
  continuumFailure := fun p =>
    ¬ (0 ≤ p.Pi_abs ∧ 0 ≤ p.Pi_th ∧ 0 ≤ p.Pi_Kerr ∧ 0 ≤ p.Pi_bd) ∨
    lorentzianT p.Pi_abs p.Pi_th p.Pi_Kerr < synthesizedTMin ∨
    synthesizedTauBd < p.Pi_bd
  safe_sound := fun p h =>
    synthesized_photonics_safe p.Pi_abs p.Pi_th p.Pi_Kerr p.Pi_bd
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  obstructs := fun p hnot => by
    by_cases hdom : 0 ≤ p.Pi_abs ∧ 0 ≤ p.Pi_th ∧ 0 ≤ p.Pi_Kerr ∧ 0 ≤ p.Pi_bd
    · by_cases hlor : (1 + p.Pi_abs / 2) ^ 2 + (p.Pi_th + p.Pi_Kerr) ^ 2 ≤ synthesizedTauSq
      · right
        right
        exact lt_of_not_ge (fun hbd => hnot ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2, hlor, hbd⟩)
      · right
        left
        exact synthesized_photonics_obstruction p.Pi_abs p.Pi_th p.Pi_Kerr
          hdom.1 hdom.2.1 hdom.2.2.1 (lt_of_not_ge hlor)
    · left
      exact hdom

noncomputable def coupledPhotonicsCertificate : SeamForge.CoupledCertificate PhotonicDesignParams :=
  SeamForge.composeLawWithObstruction baseDBRLaw synthesizedPhotonicsCert

theorem coupled_photonics_safe (p : PhotonicDesignParams)
    (h : coupledPhotonicsCertificate.refinedDomain p) :
    p.Q_target ≤ p.Q_lin ∧
      synthesizedTMin ≤ lorentzianT p.Pi_abs p.Pi_th p.Pi_Kerr ∧
      p.Pi_bd ≤ synthesizedTauBd :=
  coupledPhotonicsCertificate.sound p h

#print axioms synthesized_photonics_obstruction
#print axioms synthesized_photonics_safe
#print axioms synthesized_photonics_witness_sat
#print axioms coupled_photonics_safe

end SeamForge.Synthesized.PhotonicsObstruction_R1
