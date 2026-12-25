import SeamForge.Prelude

/-!
# SeamForge Synthesized Obstruction: NeoHookeanObstruction_R1

Auto-synthesized from Instrument-Qualified Neo-Hookean finite-strain FEM counterexamples.
Dimensionless group: `Pi_nh_chord = (Pi_mat / 3) * (Pi_mat / 3 + 1) * Pi_geom * chord_sq`.
Fitted rational safe ceiling: `tau = 7 / 163` (`K_sq = 163 / 7`).
-/

namespace SeamForge.Synthesized.NeoHookeanObstruction_R1

/-- Dimensionless Neo-Hookean chord-shear rupture severity invariant. -/
noncomputable def piNHChord (Pi_mat Pi_geom chord_sq : ℝ) : ℝ :=
  (Pi_mat / 3) * (Pi_mat / 3 + 1) * Pi_geom * chord_sq

/-- Synthesized exact rational ceiling `tau = 7 / 163`. -/
noncomputable def synthesizedThreshold : ℝ := (7 : ℝ) / 163

/-- Synthesized rational concentration factor `K_sq = 163 / 7`. -/
noncomputable def synthesizedKsq : ℝ := (163 : ℝ) / 7

/-- Universally quantified Neo-Hookean finite-strain obstruction theorem. -/
theorem synthesized_neohookean_obstruction
    (Pi_mat Pi_geom chord_sq : ℝ)
    (hmat : 0 < Pi_mat) (hgeom : 0 < Pi_geom) (hchord : 0 ≤ chord_sq)
    (hfail : synthesizedThreshold < piNHChord Pi_mat Pi_geom chord_sq) :
    1 < synthesizedKsq * piNHChord Pi_mat Pi_geom chord_sq := by
  have _ := hmat
  have _ := hgeom
  have _ := hchord
  dsimp only [synthesizedThreshold, synthesizedKsq, piNHChord] at *
  linarith

/-- Universally quantified dimensionless safe-regime theorem. -/
theorem synthesized_neohookean_safe
    (Pi_mat Pi_geom chord_sq : ℝ)
    (hmat : 0 < Pi_mat) (hgeom : 0 < Pi_geom) (hchord : 0 ≤ chord_sq)
    (hsafe : piNHChord Pi_mat Pi_geom chord_sq ≤ synthesizedThreshold) :
    synthesizedKsq * piNHChord Pi_mat Pi_geom chord_sq ≤ 1 := by
  have _ := hmat
  have _ := hgeom
  have _ := hchord
  dsimp only [synthesizedThreshold, synthesizedKsq, piNHChord] at *
  linarith

/-- Physical-variable degree-4 polynomial bridge: proves universally over ALL positive
    `(E_m, sigma_ult, l, p_h, w, chord_sq)` that the dimensionless precondition implies
    the cleared-radical incompressible Neo-Hookean rupture bound `mu * g^2 * (mu + sigma_ult) <= sigma_ult^2`. -/
theorem synthesized_neohookean_physical_bridge
    (Em sig_ult l ph w chord_sq : ℝ)
    (hEm : 0 < Em) (hsig : 0 < sig_ult) (hl : 0 < l)
    (hgap : 0 < ph - w) (hchord : 0 ≤ chord_sq)
    (hsafe : piNHChord (Em / sig_ult) (l / (ph - w)) chord_sq ≤ synthesizedThreshold) :
    let mu := Em / 3
    let g_sq := synthesizedKsq * (l / (ph - w)) * chord_sq
    mu * g_sq * (mu + sig_ult) ≤ sig_ult ^ 2 := by
  have hmat : 0 < Em / sig_ult := div_pos hEm hsig
  have hgeom : 0 < l / (ph - w) := div_pos hl hgap
  have hdim := synthesized_neohookean_safe (Em / sig_ult) (l / (ph - w)) chord_sq
    hmat hgeom hchord hsafe
  dsimp only [piNHChord, synthesizedKsq] at hdim ⊢
  have hsig_ne : sig_ult ≠ 0 := ne_of_gt hsig
  have hgap_ne : ph - w ≠ 0 := ne_of_gt hgap
  have hsig2_pos : 0 < sig_ult ^ 2 := by positivity
  have hmul : ((163 : ℝ) / 7) *
      ((Em / sig_ult / 3) * (Em / sig_ult / 3 + 1) * (l / (ph - w)) * chord_sq) * sig_ult ^ 2 ≤
      1 * sig_ult ^ 2 := by
    nlinarith
  have halg : ((163 : ℝ) / 7) *
      ((Em / sig_ult / 3) * (Em / sig_ult / 3 + 1) * (l / (ph - w)) * chord_sq) * sig_ult ^ 2 =
      Em / 3 * (((163 : ℝ) / 7) * (l / (ph - w)) * chord_sq) * (Em / 3 + sig_ult) := by
    field_simp [hsig_ne, hgap_ne]
    ring
  linarith

/-- Constructive Phase-1 non-vacuity witness inside the synthesized safe domain. -/
theorem synthesized_neohookean_witness_sat :
    ∃ Pi_mat Pi_geom chord_sq : ℝ,
      0 < Pi_mat ∧ 0 < Pi_geom ∧ 0 ≤ chord_sq ∧
      piNHChord Pi_mat Pi_geom chord_sq ≤ synthesizedThreshold := by
  refine ⟨(1 : ℝ) / 10,
          (1 : ℝ) / 1,
          (1 : ℝ) / 4, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · dsimp only [piNHChord, synthesizedThreshold]
    norm_num

/-- Parameter bundle for zero-search compositional assembly. -/
structure SolidDesignParams where
  Pi_mat : ℝ
  Pi_geom : ℝ
  chord_sq : ℝ
  stiffening_ratio : ℝ

noncomputable def baseStiffeningLaw : SeamForge.PhysicalLaw SolidDesignParams where
  admissible := fun p => 0 < p.Pi_mat ∧ 0 < p.Pi_geom ∧ 0 ≤ p.chord_sq ∧ 1 < p.stiffening_ratio
  property := fun p => 1 < p.stiffening_ratio
  sound := fun _ h => h.2.2.2

noncomputable def synthesizedObstructionCert : SeamForge.ObstructionCertificate SolidDesignParams where
  safePrecondition := fun p =>
    0 < p.Pi_mat ∧ 0 < p.Pi_geom ∧ 0 ≤ p.chord_sq ∧
    piNHChord p.Pi_mat p.Pi_geom p.chord_sq ≤ synthesizedThreshold
  safeProperty := fun p =>
    synthesizedKsq * piNHChord p.Pi_mat p.Pi_geom p.chord_sq ≤ 1
  continuumFailure := fun p =>
    ¬ (0 < p.Pi_mat ∧ 0 < p.Pi_geom ∧ 0 ≤ p.chord_sq) ∨
    1 < synthesizedKsq * piNHChord p.Pi_mat p.Pi_geom p.chord_sq
  safe_sound := fun p h =>
    synthesized_neohookean_safe p.Pi_mat p.Pi_geom p.chord_sq h.1 h.2.1 h.2.2.1 h.2.2.2
  obstructs := fun p hnot => by
    by_cases hdom : 0 < p.Pi_mat ∧ 0 < p.Pi_geom ∧ 0 ≤ p.chord_sq
    · right
      have hgt : synthesizedThreshold < piNHChord p.Pi_mat p.Pi_geom p.chord_sq :=
        lt_of_not_ge (fun hle => hnot ⟨hdom.1, hdom.2.1, hdom.2.2, hle⟩)
      exact synthesized_neohookean_obstruction p.Pi_mat p.Pi_geom p.chord_sq
        hdom.1 hdom.2.1 hdom.2.2 hgt
    · left
      exact hdom

/-- Zero-search compositional safe-design certificate joining Pass-4 stiffening and Neo-Hookean safety. -/
noncomputable def coupledSafeCertificate : SeamForge.CoupledCertificate SolidDesignParams :=
  SeamForge.composeLawWithObstruction baseStiffeningLaw synthesizedObstructionCert

theorem coupled_safe_theorem (p : SolidDesignParams)
    (h : coupledSafeCertificate.refinedDomain p) :
    1 < p.stiffening_ratio ∧ synthesizedKsq * piNHChord p.Pi_mat p.Pi_geom p.chord_sq ≤ 1 :=
  coupledSafeCertificate.sound p h

#print axioms synthesized_neohookean_obstruction
#print axioms synthesized_neohookean_safe
#print axioms synthesized_neohookean_physical_bridge
#print axioms synthesized_neohookean_witness_sat
#print axioms coupled_safe_theorem

end SeamForge.Synthesized.NeoHookeanObstruction_R1
