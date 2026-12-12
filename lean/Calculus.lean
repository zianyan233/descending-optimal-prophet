import Mathlib
/-! Differential identities used in the continuous tests. -/
namespace ContinuousLaw
open Real Set
noncomputable section
def h (C f : ℝ → ℝ) (v : ℝ) := v*f v/C v
def H (M f : ℝ → ℝ) (v : ℝ) := v^2*f v/M v
def K (C M f : ℝ → ℝ) (v : ℝ) := 1 + h C f v + H M f v
theorem power_sign {r v y z k : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (hz : y ≤ z) (hk : 0 < k) :
    (y/r)^k*v^k-z^k*(v/r)^k ≤ 0 := by
  rw [Real.div_rpow hy hr.le, Real.div_rpow hv hr.le]
  have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy hz hk.le)
    (Real.rpow_nonneg hv k)
  have d := div_le_div_of_nonneg_right h (Real.rpow_nonneg hr.le k)
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact sub_nonpos.mpr d

theorem power_end (D : ℝ → ℝ) {v w : ℝ} (hv : v < w)
    (e : 0 ≤ D w) (hc : ContinuousOn D (Icc v w))
    (hd : ∀ x ∈ Ioo v w, ∃ z, HasDerivAt D z x ∧ z ≤ 0) : 0 ≤ D v := by
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope D hv hc (fun u hu => by
    obtain ⟨_,h,_⟩ := hd u hu
    exact h.differentiableAt.differentiableWithinAt)
  obtain ⟨z,d,l⟩ := hd x hx
  rw [d.deriv] at eq
  have h := (div_le_iff₀ (sub_pos.mpr hv)).mp (eq ▸ l : (D w-D v)/(w-v) ≤ 0)
  linarith

theorem pareto_fixed (a b u m : ℝ) (hb : 0 < b) (e : b ≤ a) (hm : 0 ≤ m) :
    b * (m * max 1 (u/b)) ≤ a * (m * max 1 (u/a)) := by
  have eq : ∀ c : ℝ, 0 < c → c * (m * max 1 (u/c)) = m * max c u := by
    intro c hc
    rw [mul_left_comm, mul_max_of_nonneg _ _ hc.le, mul_one, mul_div_cancel₀ _ hc.ne']
  rw [eq _ hb, eq _ (hb.trans_le e)]
  exact mul_le_mul_of_nonneg_left (max_le_max e le_rfl) hm

def pareto2 (v : ℝ) := if v ≤ 1 then 2 else v+1/v
theorem pareto_two : 2 * pareto2 (2/2) = 4 ∧ pareto2 (2*2) = 17/4 ∧
    2 * pareto2 (2/2) < pareto2 (2*2) := by norm_num [pareto2]

#print axioms power_sign
#print axioms power_end
#print axioms pareto_fixed
#print axioms pareto_two
end
end ContinuousLaw

namespace ContinuousLaw
open Real
noncomputable section

theorem dL (F C M : ℝ → ℝ) (x : ℝ)
    (d : HasDerivAt F (C (exp x)) (exp x)) (h : F (exp x) = exp x*C (exp x)+M (exp x))
    (hp : 0 < F (exp x)) :
    HasDerivAt (fun u => log (F (exp u)) - u) (-(M (exp x) / F (exp x))) x := by
  have hh := ((d.comp x (Real.hasDerivAt_exp x)).log hp.ne').sub (hasDerivAt_id' x)
  convert hh using 1 <;> try rfl
  simp only [Function.comp_apply]
  field_simp
  linarith

theorem dB (F C M f : ℝ → ℝ) (x : ℝ)
    (d : HasDerivAt F (C (exp x)) (exp x))
    (e : HasDerivAt M (-(exp x*f (exp x))) (exp x))
    (h : F (exp x) = exp x*C (exp x)+M (exp x))
    (hp : 0 < F (exp x)) (hc : 0 < C (exp x)) (hm : 0 < M (exp x)) :
    HasDerivAt (fun u => M (exp u)/F (exp u))
      (-(K C M f (exp x)*(M (exp x)/F (exp x))*(1-M (exp x)/F (exp x)))) x := by
  have eq : 1-M (exp x)/F (exp x) = exp x*C (exp x)/F (exp x) := by
    field_simp; linarith
  rw [eq]
  have hh := (e.comp x (Real.hasDerivAt_exp x)).div (d.comp x (Real.hasDerivAt_exp x)) hp.ne'
  convert hh using 1 <;> try rfl
  simp only [Function.comp_apply]
  unfold K ContinuousLaw.h H
  field_simp
  rw [h]
  ring

/-- Conversion of the normalized log ratio to P(x,y). -/
theorem log_ratio (F : ℝ → ℝ) (x y : ℝ) (hf : ∀ v, 0 < v → 0 < F v) :
    let L := fun u => log (F (exp u)) - u
    let b := exp (x-y)
    log (F (b * F (exp x / b))) - log (b * F (F (exp x)/b)) =
      L y + L (x+L y) - L x - L (y+L x) := by
  have ex := hf _ (exp_pos x)
  have ey := hf _ (exp_pos y)
  have e1 : exp x / exp (x-y) = exp y := by
    rw [← exp_sub]; congr 1; ring
  have e2 : exp (x+(log (F (exp y))-y)) = exp (x-y)*F (exp y) := by
    rw [show x+(log (F (exp y))-y) = x-y+log (F (exp y)) by ring,exp_add,exp_log ey]
  have e3 : exp (y+(log (F (exp x))-x)) = F (exp x)/exp (x-y) := by
    rw [show y+(log (F (exp x))-x) = log (F (exp x))-(x-y) by ring,exp_sub,exp_log ex]
  dsimp only
  rw [e1,e2,e3,log_mul (exp_pos (x-y)).ne' (hf _ (div_pos ex (exp_pos _))).ne',log_exp]
  ring

theorem tilt (x y r : ℝ) (hr : 1 ≤ r) (hx : 1 < x) (he : x ≤ y) :
    max (x-r) 0/(x-1) ≤ max (y-r) 0/(y-1) := by
  by_cases h : x ≤ r
  · rw [max_eq_right (sub_nonpos.mpr h),zero_div]
    exact div_nonneg (le_max_right ..) (by linarith)
  · rw [max_eq_left (by linarith : 0 ≤ x-r),max_eq_left (by linarith : 0 ≤ y-r)]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

theorem mean_balance (z u w : ℝ) :
    (exp z-1)*(u-exp (-z)*w) = (exp z-1)*u+(exp (-z)-1)*w := by
  rw [exp_neg]
  field_simp
  ring

theorem paired_put (z r : ℝ) :
    max (exp z-r) 0 * exp (-z) = max (1-r*exp (-z)) 0 := by
  rw [mul_comm,mul_max_of_nonneg _ _ (exp_pos _).le,mul_zero,mul_sub,
    ← exp_add,neg_add_cancel,exp_zero,mul_comm]

#print axioms dL
#print axioms dB
#print axioms log_ratio
#print axioms tilt
#print axioms mean_balance
#print axioms paired_put
end
end ContinuousLaw

namespace ContinuousLaw
open Real Set

/-- In the absence of interior atoms, the log-concavity condition is
equivalent to the fixed-threshold ratio test in log cut coordinates. -/
theorem log_concavity (d S : ℝ → ℝ) (I : Set ℝ) (cv : Convex ℝ I)
    (hd : ∀ x ∈ I, 0 < d (exp x)) (hs : ∀ x ∈ I, 0 < S (exp x))
    (dd : ∀ x ∈ I, HasDerivAt d (-S (exp x)) (exp x)) :
    ConcaveOn ℝ I (fun x => log (d (exp x))) ↔
    AntitoneOn (fun x => 1+d (exp x)/(exp x*S (exp x))) I := by
  let F := fun x => log (d (exp x))
  have df : ∀ x ∈ I, HasDerivAt F (-(exp x*S (exp x)/d (exp x))) x := by
    intro x hx
    have h := ((dd x hx).comp x (Real.hasDerivAt_exp x)).log (hd x hx).ne'
    convert h using 1 <;> try rfl
    simp only [Function.comp_apply]
    ring
  have iff : ∀ x ∈ I, ∀ y ∈ I, deriv F y ≤ deriv F x ↔
      1+d (exp y)/(exp y*S (exp y)) ≤ 1+d (exp x)/(exp x*S (exp x)) := by
    intro x hx y hy
    rw [(df y hy).deriv,(df x hx).deriv,neg_le_neg_iff,add_le_add_iff_left,
      div_le_div_iff₀ (hd x hx) (hd y hy),
      div_le_div_iff₀ (mul_pos (exp_pos y) (hs y hy)) (mul_pos (exp_pos x) (hs x hx))]
    constructor <;> intro <;> linarith
  constructor
  · intro hc x hx y hy e
    exact (iff x hx y hy).mp (hc.antitoneOn_deriv
      (fun t ht => (df t ht).differentiableAt) hx hy e)
  · intro hr
    have ha : AntitoneOn (deriv F) I :=
      fun x hx y hy e => (iff x hx y hy).mpr (hr hx hy e)
    exact (ha.mono interior_subset).concaveOn_of_deriv cv
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt)

#print axioms log_concavity
end ContinuousLaw
