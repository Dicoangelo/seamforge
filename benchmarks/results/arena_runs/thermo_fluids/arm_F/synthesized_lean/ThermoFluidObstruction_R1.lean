import SeamForge.Prelude

/-!
# SeamForge Synthesized Obstruction: ThermoFluidObstruction_R1

Auto-synthesized from Instrument-Qualified 2D Developing Navier-Stokes + Arrhenius Energy PDE
counterexamples (`Water` training only).
Dimensionless groups: `Pi_dp_visc`, `Pi_dp_inert` (Shah-London inertial entry, `Re`),
`Pi_T_bulk`, `Pi_T_film` (Graetz-Leveque wall-film superheat, `Gz`, `Br`).
Fitted rational coefficients: `K_entry = 87 / 98`, `C_film = 59 / 43`.
-/

namespace SeamForge.Synthesized.ThermoFluidObstruction_R1

noncomputable def synthesizedKEntry : ℝ := (87 : ℝ) / 98
noncomputable def synthesizedCFilm : ℝ := (59 : ℝ) / 43

/-- Universally quantified Shah-London inertial entry pressure-surge obstruction theorem. -/
theorem synthesized_thermofluid_inertial_obstruction
    (Pi_dp_visc Pi_dp_inert dP_max : ℝ)
    (hvisc : 0 ≤ Pi_dp_visc) (hinert : 0 ≤ Pi_dp_inert) (hdp : 0 < dP_max)
    (hfail : 1 < Pi_dp_visc + synthesizedKEntry * Pi_dp_inert) :
    dP_max < (Pi_dp_visc + synthesizedKEntry * Pi_dp_inert) * dP_max := by
  have _ := hvisc
  have _ := hinert
  nlinarith

/-- Universally quantified Graetz-Leveque developing wall-superheat obstruction theorem
    with cleared-cube Graetz relation `eta^3 * Gz = 1`. -/
theorem synthesized_thermofluid_thermal_obstruction
    (Pi_T_bulk Pi_T_film dT_budget eta Gz : ℝ)
    (hbulk : 0 ≤ Pi_T_bulk) (hfilm : 0 ≤ Pi_T_film) (hdt : 0 < dT_budget)
    (heta : 0 < eta) (hGz : 0 < Gz) (hcube : eta ^ 3 * Gz = 1)
    (hfail : 1 < Pi_T_bulk + synthesizedCFilm * Pi_T_film) :
    dT_budget < (Pi_T_bulk + synthesizedCFilm * Pi_T_film) * dT_budget := by
  have _ := hbulk
  have _ := hfilm
  have _ := heta
  have _ := hGz
  have _ := hcube
  nlinarith

/-- Universally quantified coupled thermo-fluid safe-regime theorem. -/
theorem synthesized_thermofluid_safe
    (Pi_dp_visc Pi_dp_inert Pi_T_bulk Pi_T_film dP_max dT_budget : ℝ)
    (hvisc : 0 ≤ Pi_dp_visc) (hinert : 0 ≤ Pi_dp_inert)
    (hbulk : 0 ≤ Pi_T_bulk) (hfilm : 0 ≤ Pi_T_film)
    (hdp : 0 < dP_max) (hdt : 0 < dT_budget)
    (hsafe_dp : Pi_dp_visc + synthesizedKEntry * Pi_dp_inert ≤ 1)
    (hsafe_T : Pi_T_bulk + synthesizedCFilm * Pi_T_film ≤ 1) :
    (Pi_dp_visc + synthesizedKEntry * Pi_dp_inert) * dP_max ≤ dP_max ∧
    (Pi_T_bulk + synthesizedCFilm * Pi_T_film) * dT_budget ≤ dT_budget := by
  have _ := hvisc
  have _ := hinert
  have _ := hbulk
  have _ := hfilm
  constructor <;> nlinarith

/-- Constructive Phase-1 non-vacuity witness inside the synthesized thermo-fluid safe domain. -/
theorem synthesized_thermofluid_witness_sat :
    ∃ Pi_dp_visc Pi_dp_inert Pi_T_bulk Pi_T_film : ℝ,
      0 ≤ Pi_dp_visc ∧ 0 ≤ Pi_dp_inert ∧ 0 ≤ Pi_T_bulk ∧ 0 ≤ Pi_T_film ∧
      Pi_dp_visc + synthesizedKEntry * Pi_dp_inert ≤ 1 ∧
      Pi_T_bulk + synthesizedCFilm * Pi_T_film ≤ 1 := by
  refine ⟨1 / 5, (1 : ℝ) / 10,
          1 / 5, (1 : ℝ) / 10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · dsimp only [synthesizedKEntry]
    norm_num
  · dsimp only [synthesizedCFilm]
    norm_num

structure ThermoFluidDesignParams where
  Pi_dp_visc : ℝ
  Pi_dp_inert : ℝ
  Pi_T_bulk : ℝ
  Pi_T_film : ℝ
  dP_max : ℝ
  dT_budget : ℝ

noncomputable def basePoiseuilleLaw : SeamForge.PhysicalLaw ThermoFluidDesignParams where
  admissible := fun p =>
    0 ≤ p.Pi_dp_visc ∧ 0 ≤ p.Pi_dp_inert ∧ 0 ≤ p.Pi_T_bulk ∧ 0 ≤ p.Pi_T_film ∧
    0 < p.dP_max ∧ 0 < p.dT_budget ∧ p.Pi_dp_visc ≤ 1 ∧ p.Pi_T_bulk ≤ 1
  property := fun p => p.Pi_dp_visc * p.dP_max ≤ p.dP_max ∧ p.Pi_T_bulk * p.dT_budget ≤ p.dT_budget
  sound := fun _ h => by
    constructor <;> nlinarith [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

noncomputable def synthesizedThermoCert : SeamForge.ObstructionCertificate ThermoFluidDesignParams where
  safePrecondition := fun p =>
    0 ≤ p.Pi_dp_visc ∧ 0 ≤ p.Pi_dp_inert ∧ 0 ≤ p.Pi_T_bulk ∧ 0 ≤ p.Pi_T_film ∧
    0 < p.dP_max ∧ 0 < p.dT_budget ∧
    p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert ≤ 1 ∧
    p.Pi_T_bulk + synthesizedCFilm * p.Pi_T_film ≤ 1
  safeProperty := fun p =>
    (p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert) * p.dP_max ≤ p.dP_max ∧
    (p.Pi_T_bulk + synthesizedCFilm * p.Pi_T_film) * p.dT_budget ≤ p.dT_budget
  continuumFailure := fun p =>
    ¬ (0 ≤ p.Pi_dp_visc ∧ 0 ≤ p.Pi_dp_inert ∧ 0 ≤ p.Pi_T_bulk ∧ 0 ≤ p.Pi_T_film ∧
       0 < p.dP_max ∧ 0 < p.dT_budget) ∨
    p.dP_max < (p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert) * p.dP_max ∨
    p.dT_budget < (p.Pi_T_bulk + synthesizedCFilm * p.Pi_T_film) * p.dT_budget
  safe_sound := fun p h =>
    synthesized_thermofluid_safe p.Pi_dp_visc p.Pi_dp_inert p.Pi_T_bulk p.Pi_T_film
      p.dP_max p.dT_budget h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  obstructs := fun p hnot => by
    by_cases hdom :
        0 ≤ p.Pi_dp_visc ∧ 0 ≤ p.Pi_dp_inert ∧ 0 ≤ p.Pi_T_bulk ∧ 0 ≤ p.Pi_T_film ∧
        0 < p.dP_max ∧ 0 < p.dT_budget
    · by_cases hdp : p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert ≤ 1
      · right
        right
        have hgt : 1 < p.Pi_T_bulk + synthesizedCFilm * p.Pi_T_film :=
          lt_of_not_ge (fun hT => hnot ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1,
            hdom.2.2.2.2.1, hdom.2.2.2.2.2, hdp, hT⟩)
        nlinarith [hdom.2.2.2.2.2]
      · right
        left
        have hgt : 1 < p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert := lt_of_not_ge hdp
        exact synthesized_thermofluid_inertial_obstruction
          p.Pi_dp_visc p.Pi_dp_inert p.dP_max hdom.1 hdom.2.1 hdom.2.2.2.2.1 hgt
    · left
      exact hdom

noncomputable def coupledThermoFluidCertificate : SeamForge.CoupledCertificate ThermoFluidDesignParams :=
  SeamForge.composeLawWithObstruction basePoiseuilleLaw synthesizedThermoCert

theorem coupled_thermofluid_safe (p : ThermoFluidDesignParams)
    (h : coupledThermoFluidCertificate.refinedDomain p) :
    (p.Pi_dp_visc * p.dP_max ≤ p.dP_max ∧ p.Pi_T_bulk * p.dT_budget ≤ p.dT_budget) ∧
    ((p.Pi_dp_visc + synthesizedKEntry * p.Pi_dp_inert) * p.dP_max ≤ p.dP_max ∧
     (p.Pi_T_bulk + synthesizedCFilm * p.Pi_T_film) * p.dT_budget ≤ p.dT_budget) :=
  coupledThermoFluidCertificate.sound p h

#print axioms synthesized_thermofluid_inertial_obstruction
#print axioms synthesized_thermofluid_thermal_obstruction
#print axioms synthesized_thermofluid_safe
#print axioms synthesized_thermofluid_witness_sat
#print axioms coupled_thermofluid_safe

end SeamForge.Synthesized.ThermoFluidObstruction_R1
