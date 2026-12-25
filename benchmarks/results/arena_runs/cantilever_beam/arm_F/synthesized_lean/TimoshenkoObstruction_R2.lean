import SeamForge.Prelude

/-!
# SeamForge Synthesized Obstruction: TimoshenkoObstruction_R2

Auto-synthesized from Instrument-Qualified 3D CalculiX C3D20R cantilever shear counterexamples.
Dimensionless group: `Pi_shear = (E_eff / G_eff) * (r_o / L)^2`.
Fitted rational safe ceiling: `tau_shear = 10 / 187`, Timoshenko stiffness ratio `1 / (1 + c_s * Pi_shear)`.
-/

namespace SeamForge.Synthesized.TimoshenkoObstruction_R2

/-- Timoshenko-to-Euler-Bernoulli cantilever stiffness ratio `1 / (1 + c_s * Pi_shear)`. -/
noncomputable def timoshenkoRatio (c_s Pi_shear : ℝ) : ℝ :=
  1 / (1 + c_s * Pi_shear)

noncomputable def synthesizedTauShear : ℝ := (10 : ℝ) / 187
noncomputable def synthesizedCShear : ℝ := (187 : ℝ) / 90
noncomputable def targetMinRatio : ℝ := 1 - (1 : ℝ) / 10

/-- Universally quantified Timoshenko transverse-shear shortfall obstruction theorem. -/
theorem synthesized_timoshenko_obstruction
    (Pi_shear : ℝ)
    (hpi : 0 < Pi_shear)
    (hfail : synthesizedTauShear < Pi_shear) :
    timoshenkoRatio synthesizedCShear Pi_shear < targetMinRatio := by
  have _ := hpi
  dsimp only [timoshenkoRatio, synthesizedTauShear, synthesizedCShear, targetMinRatio] at *
  have hden : 0 < 1 + ((187 : ℝ) / 90) * Pi_shear := by nlinarith
  rw [div_lt_iff hden]
  nlinarith

/-- Universally quantified Timoshenko safe-slenderness regime theorem. -/
theorem synthesized_timoshenko_safe
    (Pi_shear : ℝ)
    (hpi : 0 ≤ Pi_shear)
    (hsafe : Pi_shear ≤ synthesizedTauShear) :
    targetMinRatio ≤ timoshenkoRatio synthesizedCShear Pi_shear := by
  dsimp only [timoshenkoRatio, synthesizedTauShear, synthesizedCShear, targetMinRatio] at *
  have hden : 0 < 1 + ((187 : ℝ) / 90) * Pi_shear := by nlinarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- Constructive Phase-1 non-vacuity witness inside the safe slenderness domain. -/
theorem synthesized_timoshenko_witness_sat :
    ∃ Pi_shear : ℝ, 0 ≤ Pi_shear ∧ Pi_shear ≤ synthesizedTauShear := by
  refine ⟨(5 : ℝ) / 187, ?_, ?_⟩
  · norm_num
  · dsimp only [synthesizedTauShear]
    norm_num

structure CantileverParams where
  Pi_shear : ℝ
  eb_stiffness : ℝ

noncomputable def baseEulerBernoulliLaw : SeamForge.PhysicalLaw CantileverParams where
  admissible := fun p => 0 ≤ p.Pi_shear ∧ 0 < p.eb_stiffness
  property := fun p => 0 < p.eb_stiffness
  sound := fun _ h => h.2

noncomputable def synthesizedTimoshenkoCert : SeamForge.ObstructionCertificate CantileverParams where
  safePrecondition := fun p => 0 ≤ p.Pi_shear ∧ p.Pi_shear ≤ synthesizedTauShear
  safeProperty := fun p => targetMinRatio ≤ timoshenkoRatio synthesizedCShear p.Pi_shear
  continuumFailure := fun p =>
    ¬ (0 ≤ p.Pi_shear) ∨ timoshenkoRatio synthesizedCShear p.Pi_shear < targetMinRatio
  safe_sound := fun p h => synthesized_timoshenko_safe p.Pi_shear h.1 h.2
  obstructs := fun p hnot => by
    by_cases hpos : 0 ≤ p.Pi_shear
    · right
      have hgt : synthesizedTauShear < p.Pi_shear :=
        lt_of_not_ge (fun hle => hnot ⟨hpos, hle⟩)
      have hpos_strict : 0 < p.Pi_shear := by
        dsimp only [synthesizedTauShear] at hgt
        linarith
      exact synthesized_timoshenko_obstruction p.Pi_shear hpos_strict hgt
    · left
      exact hpos

noncomputable def coupledCantileverCertificate : SeamForge.CoupledCertificate CantileverParams :=
  SeamForge.composeLawWithObstruction baseEulerBernoulliLaw synthesizedTimoshenkoCert

theorem coupled_cantilever_safe (p : CantileverParams)
    (h : coupledCantileverCertificate.refinedDomain p) :
    0 < p.eb_stiffness ∧ targetMinRatio ≤ timoshenkoRatio synthesizedCShear p.Pi_shear :=
  coupledCantileverCertificate.sound p h

#print axioms synthesized_timoshenko_obstruction
#print axioms synthesized_timoshenko_safe
#print axioms synthesized_timoshenko_witness_sat
#print axioms coupled_cantilever_safe

end SeamForge.Synthesized.TimoshenkoObstruction_R2
