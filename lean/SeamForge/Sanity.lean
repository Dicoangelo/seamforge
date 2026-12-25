import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt

namespace SeamForge.Sanity

/-- Minimal kernel sanity check verifying Mathlib ℝ + ring + linarith + positivity + field_simp
with zero `sorry` and zero custom axioms. -/
theorem neohookean_algebra_sanity (μ γ s : ℝ) (hμ : 0 < μ) (hs : 0 < s)
    (h : μ * γ ^ 2 * (μ + s) ≤ s ^ 2) :
    0 ≤ s ^ 2 - μ * γ ^ 2 * (μ + s) ∧ 0 < μ * s := by
  exact ⟨by linarith, mul_pos hμ hs⟩

theorem positive_square_sum (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  positivity

theorem field_simp_sanity (a b : ℝ) (hb : b ≠ 0) : (a / b) * b = a := by
  field_simp

#print axioms neohookean_algebra_sanity
#print axioms positive_square_sum
#print axioms field_simp_sanity

end SeamForge.Sanity
