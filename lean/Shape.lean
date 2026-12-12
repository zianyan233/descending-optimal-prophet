import Mathlib
/-! Calculus certificates for the scale-family tests. -/
namespace Shape
open Set Real
noncomputable section

/-- Reciprocal Laplace transforms. B and E are the unnormalized first
and second moments, respectively. -/
theorem reciprocal_convex (A B E : ℝ) (h : 0 < A) (h2 : E*A ≤ 2*B^2) :
    0 ≤ 2*B^2/A^3-E/A^2 := by
  field_simp
  nlinarith

theorem moment_bound (A B E : ℝ) (ha : 0 < A) (h : A/2 ≤ B) (h' : E ≤ B) :
    E*A ≤ 2*B^2 := by nlinarith

/-- Partial sums of the upper and lower tail probabilities have the required
order when the signed comparison has a single crossing. -/
theorem crossing {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {g w : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hi : MeasureTheory.Integrable g μ) (hj : MeasureTheory.Integrable (fun x => w x * g x) μ)
    (zero : ∫ x, w x * g x ∂μ = 0) (hs : ∀ x, w x * g x ≤ m * g x) :
    0 ≤ ∫ x, g x ∂μ := by
  have h := MeasureTheory.integral_mono hj (hi.const_mul m) hs
  rw [zero,MeasureTheory.integral_const_mul] at h
  exact nonneg_of_mul_nonneg_right h hm
#print axioms reciprocal_convex
#print axioms moment_bound
#print axioms crossing
end
end Shape

namespace Shape
open MeasureTheory
theorem tilted_crossing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g w : Ω → ℝ} {m : ℝ} (hi : Integrable g μ) (hj : Integrable (fun x => w x * g x) μ)
    (zero : ∫ x, g x ∂μ = 0) (hs : ∀ x, w x * g x ≤ m * g x) :
    (∫ x, w x * g x ∂μ) ≤ 0 := by
  have h := integral_mono hj (hi.const_mul m) hs
  simpa [integral_const_mul, zero] using h

theorem ratio_shape {x y s : ℝ} (e : x ≤ y) (hs : 0 ≤ s) :
    (1+s+y)*(1+x) ≤ (1+s+x)*(1+y) ∧
    (1-s-y)*(1-x) ≤ (1-s-x)*(1-y) := by
  constructor <;> nlinarith

theorem moment_strict (A B E : ℝ) (ha : 0 < A) (h : A/2 ≤ B) (h' : E < B) :
    E*A < 2*B^2 := by nlinarith

theorem unnormalized {A B E : ℝ} (ha : 0 < A)
    (e : E/A < 2*(B/A)^2) : 0 < 2*B^2/A^3-E/A^2 := by
  field_simp at e ⊢
  linarith
#print axioms tilted_crossing
#print axioms ratio_shape
#print axioms moment_strict
#print axioms unnormalized
end Shape
