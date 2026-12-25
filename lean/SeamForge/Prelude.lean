import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# SeamForge Prelude

Minimal selective Mathlib imports for fast (~2-4s) Lean 4.12.0 kernel verification
with ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
and compositional zero-search physical law & obstruction assembly combinators.
-/

namespace SeamForge

/-- A formally verified base physical law over parameter space `P`. -/
structure PhysicalLaw (P : Type*) where
  admissible : P → Prop
  property : P → Prop
  sound : ∀ p : P, admissible p → property p

/-- A counterexample-synthesized continuum obstruction certificate over parameter space `P`.
    Whenever a design violates `safePrecondition`, the upgraded nonlinear continuum law
    witnesses `continuumFailure`, and conversely `safePrecondition` implies `safeProperty`. -/
structure ObstructionCertificate (P : Type*) where
  safePrecondition : P → Prop
  safeProperty : P → Prop
  continuumFailure : P → Prop
  safe_sound : ∀ p : P, safePrecondition p → safeProperty p
  obstructs : ∀ p : P, ¬ safePrecondition p → continuumFailure p

/-- A coupled safe-design certificate joining a base analytical law and one or more
    continuum obstruction certificates. -/
structure CoupledCertificate (P : Type*) where
  refinedDomain : P → Prop
  baseProperty : P → Prop
  safeProperty : P → Prop
  sound : ∀ p : P, refinedDomain p → baseProperty p ∧ safeProperty p

/-- A physical morphism mapping parameter space `P` into `Q` while preserving admissibility. -/
structure PhysicalMorphism (P Q : Type*) (A : P → Prop) (B : Q → Prop) where
  map : P → Q
  preserves : ∀ p : P, A p → B (map p)

/-- Zero-search compositional assembly: combining any verified base physical law with any
    synthesized obstruction certificate yields a coupled safe-design certificate with
    ZERO new proof search. -/
def composeLawWithObstruction {P : Type*}
    (law : PhysicalLaw P)
    (obs : ObstructionCertificate P) : CoupledCertificate P where
  refinedDomain := fun p => law.admissible p ∧ obs.safePrecondition p
  baseProperty := law.property
  safeProperty := obs.safeProperty
  sound := fun p ⟨hadm, hsafe⟩ => ⟨law.sound p hadm, obs.safe_sound p hsafe⟩

/-- Zero-search composition of two independent obstruction certificates (e.g., finite-strain
    Neo-Hookean rupture AND Timoshenko transverse-shear slenderness) into a single combined
    obstruction certificate. -/
def combineObstructions {P : Type*}
    (obs₁ obs₂ : ObstructionCertificate P) : ObstructionCertificate P where
  safePrecondition := fun p => obs₁.safePrecondition p ∧ obs₂.safePrecondition p
  safeProperty := fun p => obs₁.safeProperty p ∧ obs₂.safeProperty p
  continuumFailure := fun p => obs₁.continuumFailure p ∨ obs₂.continuumFailure p
  safe_sound := fun p ⟨h1, h2⟩ => ⟨obs₁.safe_sound p h1, obs₂.safe_sound p h2⟩
  obstructs := fun p hnot => by
    by_cases h1 : obs₁.safePrecondition p
    · right
      exact obs₂.obstructs p (fun h2 => hnot ⟨h1, h2⟩)
    · left
      exact obs₁.obstructs p h1

/-- Functorial pullback of a coupled certificate along any admissibility-preserving morphism:
    every downstream multi-law composition automatically inherits synthesized obstructions
    with ZERO new proof search. -/
theorem pullback_coupled_certificate {P Q : Type*}
    {A : P → Prop} {B : Q → Prop}
    (m : PhysicalMorphism P Q A B)
    (cert : CoupledCertificate Q)
    (hdom : ∀ q : Q, B q → cert.refinedDomain q) :
    ∀ p : P, A p → cert.baseProperty (m.map p) ∧ cert.safeProperty (m.map p) := by
  intro p hp
  exact cert.sound (m.map p) (hdom (m.map p) (m.preserves p hp))

/-- Version-independent real division inequality helpers (avoids Mathlib `_iff` vs `_iff₀` churn). -/
lemma real_div_lt_of_lt_mul {a b c : ℝ} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have h1 : a / b * b < c * b := by
    rw [div_mul_cancel₀ a (ne_of_gt hb)]
    exact h
  nlinarith only [h1, hb]

lemma real_lt_div_of_mul_lt {a b c : ℝ} (hb : 0 < b) (h : a * b < c) : a < c / b := by
  have h1 : a * b < c / b * b := by
    rw [div_mul_cancel₀ c (ne_of_gt hb)]
    exact h
  nlinarith only [h1, hb]

lemma real_le_div_of_mul_le {a b c : ℝ} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  have h1 : a * b ≤ c / b * b := by
    rw [div_mul_cancel₀ c (ne_of_gt hb)]
    exact h
  nlinarith only [h1, hb]

lemma real_div_lt_div_of_mul_lt {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : a / b < c / d := by
  have h1 : a / b * (b * d) < c / d * (b * d) := by
    have hl : a / b * (b * d) = a * d := by
      field_simp [ne_of_gt hb]
      ring
    have hr : c / d * (b * d) = c * b := by
      field_simp [ne_of_gt hd]
      ring
    linarith only [h, hl, hr]
  have hbd : 0 < b * d := mul_pos hb hd
  nlinarith only [h1, hbd]

end SeamForge
