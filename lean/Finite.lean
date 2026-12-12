import Mathlib
/-! Algebra of the finite-law boundary. -/
namespace FiniteLaw
noncomputable section

def accept (m z : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => m*a + z*accept m z l

def unitVal (m z : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => m + z*unitVal m z n

theorem geo (m z : ℝ) (n : ℕ) :
    (1-z)*unitVal m z n = m*(1-z^n) := by
  induction n with
  | zero => simp [unitVal]
  | succ n ih =>
    rw [unitVal, pow_succ]
    linear_combination z * ih

theorem mono_unit {m z : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z) :
    Monotone (unitVal m z) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa [unitVal] using hm
  | succ n ih =>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hz)

lemma tail_le {m z c : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z) (r : List ℝ)
    (hr : ∀ a ∈ r, a ≤ c) : accept m z r ≤ c * unitVal m z r.length := by
  induction r with
  | nil => simp [accept,unitVal]
  | cons a r ih =>
    have e := ih (fun x h => hr x (by simp [h]))
    rw [accept,List.length_cons,unitVal]
    linarith [mul_le_mul_of_nonneg_left (hr a (by simp)) hm, mul_le_mul_of_nonneg_left e hz]

/-- Removing a scale from a decreasing list. Compare an arbitrary first
action with taking positives in descending order. -/
theorem remove_one {m z c q w : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z) (hq : z ≤ q) (hq1 : q ≤ 1)
    (l r : List ℝ) (hl : ∀ a ∈ l, c ≤ a) (hr : ∀ a ∈ r, a ≤ c) :
    c * (unitVal m z ((l++r).length+1) - q*unitVal m z (l++r).length - w) ≤
      accept m z (l++c::r) - q*accept m z (l++r) - w*c := by
  induction l with
  | nil =>
    simp only [List.nil_append,accept,unitVal]
    linarith [mul_le_mul_of_nonneg_left (tail_le hm hz r hr) (sub_nonneg.mpr hq)]
  | cons a l ih =>
    have e := ih (fun x h => hl x (by simp [h]))
    have u := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hq1))
      (sub_nonneg.mpr (hl a (by simp)))
    simp only [List.cons_append,List.length_cons,accept,unitVal]
    rw [unitVal] at e
    linarith [mul_le_mul_of_nonneg_left e hz]

theorem horizon_bound {m z c q w t : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z)
    (hq : z ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c)
    (l r : List ℝ) (hl : ∀ a ∈ l, c ≤ a) (hr : ∀ a ∈ r, a ≤ c)
    (cost : w ≤ m-(q-z)*t) (horizon : unitVal m z (l++r).length ≤ t) :
    w*c + q*accept m z (l++r) ≤ accept m z (l++c::r) := by
  have e := remove_one (w := w) hm hz hq hq1 l r hl hr
  have h : 0 ≤ unitVal m z ((l++r).length+1) - q*unitVal m z (l++r).length - w := by
    rw [unitVal]
    nlinarith
  linarith [mul_nonneg hc h]

/-- At a common cut the only decision affected is acceptance at one atom.
The value of accepting at that atom in an initial segment is bounded by
one of the two constant decisions. -/
theorem prefix_max (B : ℕ → ℝ) (n : ℕ) (p t : ℝ) (z : ℝ)
    (hp : 0 ≤ p) (hz : 0 ≤ z) (U : ℕ → ℝ) (hu : Monotone U)
    (diff : ∀ i, i < n → B (i+1) - B i = z^i*p*(t-U (n-1-i))) (k : ℕ) (hk : k ≤ n) :
    B k ≤ max (B 0) (B n) := by
  rcases le_total t (U (n-1-k)) with he|he
  · apply le_trans _ (le_max_left ..)
    have d : ∀ j ≤ k, B j ≤ B 0 := by
      intro j
      induction j with
      | zero => exact fun _ => le_rfl
      | succ j ih =>
        intro hj
        have e := he.trans (hu (show n-1-k ≤ n-1-j by omega))
        have d := diff j (by omega)
        have e' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hz j) hp)
          (sub_nonpos.mpr e)
        exact (sub_nonpos.mp (d.trans_le e')).trans (ih (by omega))
    exact d k le_rfl
  · apply le_trans _ (le_max_right ..)
    have d : ∀ j, k ≤ j → j ≤ n → B k ≤ B j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih =>
        intro e
        have h := (hu (show n-1-j ≤ n-1-k by omega)).trans he
        have e' := mul_nonneg (mul_nonneg (pow_nonneg hz j) hp) (sub_nonneg.mpr h)
        exact (ih (by omega)).trans (sub_nonneg.mp (e'.trans_eq (diff j (by omega)).symm))
    exact d n hk le_rfl

theorem insert_low (w z p t v : ℝ) :
    (w+p*t+(z-p)*v) - (w+z*v) = p*(t-v) := by ring

theorem last_gain (p t z : ℝ) (hp : 0 < p) (ht : 0 < t) (hz : 0 < z) (n : ℕ) :
    0 < z^n * (p*t) := by positivity

theorem first_gain (p t v : ℝ) (hp : 0 < p) (ht : t < v) :
    0 < p*(v-t) := mul_pos hp (sub_pos.mpr ht)

/-- Finite DP affine piece tests and the adjacent active levels. -/
theorem line_diff (a b v u r w s : ℝ) :
    a*u+r*(b*w+s*v)-(b*u+r*(a*w+s*v)) = (a-b)*(u-r*w) := by ring

theorem active_iff {a b v u r w s : ℝ} (e : b < a) :
    b*u+r*(a*w+s*v) ≤ a*u+r*(b*w+s*v) ↔ r*w ≤ u := by
  rw [← sub_nonneg,line_diff]
  exact ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr e)),
    fun h => mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr h)⟩

theorem middle_dominates {u r w h q m : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hi : h ≤ u) (hr : r ≤ q) (hj : w ≤ m) (e : q*m ≤ h) : r*w ≤ u :=
  (mul_le_mul hr hj hw hq).trans (e.trans hi)

theorem binary_boundary (p x y : ℝ) :
    (1-p)*(p*y+(1-p)*x) ≤ p*y ↔ (1-p)^2*x ≤ p^2*y := by
  constructor <;> intro <;> linarith

theorem tie_interp (m q u p v w : ℝ) :
    m+w*p*u+(q-w*p)*v = (1-w)*(m+q*v) + w*(m+p*u+(q-p)*v) := by ring

theorem tie_max (x y w : ℝ) (h : 0 ≤ w) (e : w ≤ 1) :
    (1-w)*x+w*y ≤ max x y := by
  rcases le_total x y with l|l
  · rw [max_eq_right l]; nlinarith
  · rw [max_eq_left l]; nlinarith

theorem atom_jump {t p b d : ℝ} (ht : 0 < t) (hp : 0 < p) (hb : 0 < b) (hd : 0 < d) :
    1+d/(t*(p+b)) < 1+d/(t*p) := by
  gcongr
  linarith

theorem inversion_small {x y : ℝ} (h : (49:ℝ)/100/(2/1000) ≤ x)
    (e : y ≤ 1/(5/1000)) : y < x := by linarith

theorem raise_cut {b c u m d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hu : u < 5/1000*b) (hm : 49/100 ≤ m) (hd : m*b ≤ d) :
    0 < (b/20-2*u)*(d*m-b/20)/c-2*(b/20)^2/c := by
  have h1 : b*(1/20-1/100) ≤ b/20-2*u := by linarith
  have h2 : b*((49/100)^2-1/20) ≤ d*m-b/20 := by
    have h3 : (49/100)^2 ≤ m^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h3 hb.le,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ m by linarith)]
  have h3 := mul_le_mul h1 h2 (show 0 ≤ b*((49/100)^2-1/20) by linarith)
    (by linarith)
  rw [← sub_div]
  exact div_pos (by nlinarith [sq_pos_of_pos hb]) hc

#print axioms geo
#print axioms mono_unit
#print axioms horizon_bound
#print axioms prefix_max
#print axioms insert_low
#print axioms first_gain
#print axioms last_gain
#print axioms line_diff
#print axioms active_iff
#print axioms middle_dominates
#print axioms binary_boundary
#print axioms tie_interp
#print axioms tie_max
#print axioms atom_jump
#print axioms inversion_small
#print axioms raise_cut
end
end FiniteLaw

namespace FiniteLaw
noncomputable section

/-- For each continuation the affine families need only have attained
maxima. The auxiliary scalar is a lower bound on all pairwise differences. -/
theorem lp_reduction {ι κ : Type*} (D : ℝ → ℝ → Prop)
    (U V : ℝ → ℝ → ℝ) (A : ι → ℝ → ℝ → ℝ) (B : κ → ℝ → ℝ → ℝ)
    (hU : ∀ r v, D r v → (∀ i, A i r v ≤ U r v) ∧ ∃ i, A i r v = U r v)
    (hV : ∀ r v, D r v → (∀ j, B j r v ≤ V r v) ∧ ∃ j, B j r v = V r v) :
    (∀ r v, D r v → V r v ≤ U r v) ↔
    ∀ j r v t, D r v → (∀ i, t ≤ B j r v - A i r v) → t ≤ 0 := by
  constructor
  · intro h j r v t e lin
    obtain ⟨i,hi⟩ := (hU r v e).2
    linarith [h r v e,lin i,(hV r v e).1 j]
  · intro h r v e
    obtain ⟨j,hj⟩ := (hV r v e).2
    apply sub_nonpos.mp
    exact h j _ _ _ e (fun i => by rw [hj]; linarith [(hU r v e).1 i])

theorem compose_affine (a b v u r w s : ℝ) :
    a*u+r*(b*w+s*v) = a*u+r*w*b+r*s*v := by ring

theorem prefix_diff (p t q u v w z : ℝ) (i : ℕ) :
    (z+q^i*((w+p*t)+(u-p)*v))-(z+q^i*(w+u*v)) = q^i*p*(t-v) := by ring

theorem normalize_ratio (m d p t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (e : m = t*p+d) : (m/p)/t = 1+d/(t*p) := by
  rw [e]
  field_simp

theorem st_loss (p t d : ℝ) (hp : 0 < p) :
    p*(t+d/p) = p*t+d := by field_simp

theorem uniform_atom :
    let e : ℝ := 1/1000
    let m := (1-e^2)/2
    49/100 < m ∧ (1/2-e^2)/(1-e)/e < ((1+2*e)/2)/(e*(1+e/4)) := by
  norm_num
#print axioms lp_reduction
#print axioms compose_affine
#print axioms prefix_diff
#print axioms normalize_ratio
#print axioms st_loss
#print axioms uniform_atom
end
end FiniteLaw

#print axioms FiniteLaw.tail_le
#print axioms FiniteLaw.remove_one

namespace FiniteLaw
noncomputable section

/-- Under (8) the common low threshold beats the DP of every competitor.
Use the DP extension which skips zeros for every continuation.
Each feasible action is charged at least t per missed positive atom. -/
theorem horizon_all {m z t : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z)
    (f : ℝ → ℝ → ℝ)
    (action : ∀ c v, 0 < c → ∃ q w, z ≤ q ∧ q ≤ 1 ∧
      w ≤ m-(q-z)*t ∧ f c v ≤ w*c+q*v)
    (l r : List ℝ) (pr : l.Perm r) (down : l.Pairwise (· ≥ ·))
    (pos : ∀ a ∈ l, 0 < a) (hor : unitVal m z (r.length-1) ≤ t) :
    r.foldr f 0 ≤ accept m z l := by
  induction r generalizing l with
  | nil =>
    rw [pr.eq_nil]
    exact le_rfl
  | cons c r ih =>
    obtain ⟨s,u,rfl⟩ := List.mem_iff_append.mp (pr.mem_iff.mpr (List.mem_cons_self ..))
    have e : (s++u).Perm r := (List.perm_middle.symm.trans pr).cons_inv
    have hc := pos c (by simp)
    have p' : ∀ a ∈ s++u, 0 < a := by
      intro a ha
      apply pos a
      simp only [List.mem_append,List.mem_cons] at ha ⊢
      tauto
    rw [List.pairwise_append,List.pairwise_cons] at down
    have ds : (s++u).Pairwise (· ≥ ·) := List.pairwise_append.mpr
      ⟨down.1,down.2.1.2,fun a ha b hb => down.2.2 a ha b (by simp [hb])⟩
    simp only [List.length_cons,Nat.add_sub_cancel] at hor
    have ih' := ih _ e ds p' ((mono_unit hm hz (Nat.sub_le _ _)).trans hor)
    obtain ⟨q,w,hq,hq',cost,est⟩ := action c (r.foldr f 0) hc
    apply est.trans
    apply (add_le_add (le_refl (w*c)) (mul_le_mul_of_nonneg_left ih' (hz.trans hq))).trans
    exact horizon_bound hm hz hq hq' hc.le s u
      (fun a ha => down.2.2 a ha c (by simp)) down.2.1.1 cost (by rw [e.length_eq]; exact hor)

#print axioms horizon_all
end
end FiniteLaw
