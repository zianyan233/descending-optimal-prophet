import Mathlib

/-! Order interchange for DP and threshold stopping. Scales and continuation values
are real. The proofs work directly with the one-step expected reward operators. -/
namespace Prophet
noncomputable section

abbrev Step := ℝ → ℝ → ℝ
def val (f : Step) (xs : List ℝ) := xs.foldr f 0
def Pos (xs : List ℝ) := ∀ x ∈ xs, 0 < x
def Down (xs : List ℝ) := xs.Pairwise (· ≥ ·)
def Wins (f : Step) := ∀ l r, Pos l → Down l → l.Perm r → val f r ≤ val f l

structure Regular (f : Step) : Prop where
  nonneg : ∀ {a x}, 0 < a → 0 ≤ x → 0 ≤ f a x
  mono : ∀ {a x y}, 0 < a → 0 ≤ x → x ≤ y → f a x ≤ f a y

theorem val_nn {f} (hf : Regular f) {l} (h : Pos l) : 0 ≤ val f l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact hf.nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem lift_front {f} (hf : Regular f) (a : ℝ) (l r : List ℝ)
    (ha : 0 < a) (hp : Pos (l ++ r))
    (hs : ∀ b ∈ l, ∀ v : ℝ, 0 ≤ v → f b (f a v) ≤ f a (f b v)) :
    val f (l ++ a :: r) ≤ f a (val f (l ++ r)) := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    have hb := hp b (by simp)
    have h : Pos (l ++ r) := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hu : Pos (l ++ a :: r) := by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact h x (by simp [hx])
      · exact ha
      · exact h x (by simp [hx])
    exact (hf.mono hb (val_nn hf hu) (ih h (fun x hx => hs x (by simp [hx])))).trans
      (hs b (by simp) _ (val_nn hf h))

theorem sorted_wins {f} (hf : Regular f) {l r : List ℝ} (hp : Pos l) (pr : l.Perm r)
    (hs : l.Pairwise (fun a b => ∀ v, 0 ≤ v → f b (f a v) ≤ f a (f b v))) :
    val f r ≤ val f l := by
  induction l generalizing r with
  | nil => rw [List.Perm.nil_eq pr]
  | cons a l ih =>
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (pr.mem_iff.mp (List.mem_cons_self ..))
    have e : l.Perm (s ++ t) := (pr.trans List.perm_middle).cons_inv
    have h : Pos l := fun x hx => hp x (by simp [hx])
    have h' : Pos (s ++ t) := fun x hx => h x (e.mem_iff.mpr hx)
    have ha := hp a (by simp)
    rw [List.pairwise_cons] at hs
    exact (lift_front hf a s t ha h' (fun b hb => hs.1 b
      (e.mem_iff.mpr (by simp [hb])))).trans (hf.mono ha (val_nn hf h') (ih h e hs.2))

def Swap (f : Step) := ∀ a b v, 0 < b → b ≤ a → 0 ≤ v →
  f b (f a v) ≤ f a (f b v)

theorem suff {f} (hf : Regular f) (hs : Swap f) : Wins f := by
  intro l r hp hd pr
  apply sorted_wins hf hp pr
  rw [List.pairwise_iff_get]
  intro i j hij
  exact fun v hv => hs _ _ v (hp _ (List.get_mem ..))
    (List.pairwise_iff_get.mp hd i j hij) hv

/-- DP properties. The excess is the stop-loss transform at the given scale. -/
structure Bellman (f : Step) : Prop extends Regular f where
  above : ∀ {a x}, 0 < a → 0 ≤ x → x ≤ f a x
  scale : ∀ {a k x}, 0 < a → 0 < k → 0 ≤ x → f (k*a) (k*x) = k*f a x
  grow : ∀ {a b x}, 0 < b → b ≤ a → 0 ≤ x → f b x ≤ f a x
  excess : ∀ {a x y}, 0 < a → 0 ≤ x → x ≤ y → f a y - y ≤ f a x - x

lemma repeat_scale {f} (hf : Bellman f) {k b} (hk : 0 < k) (hb : 0 < b) (n : ℕ) :
    val f (List.replicate n (k*b)) = k * val f (List.replicate n b) := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    simp only [List.replicate_succ]
    change f _ (val _ _) = k * f _ (val _ _)
    rw [ih, hf.scale hb hk (val_nn hf.toRegular (by
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact hb))]

theorem attainable {f} (hf : Bellman f) {b v} (hb : 0 < b) (hv : 0 < v)
    (h : v < f b v) : ∃ c : ℝ, 0 < c ∧ c ≤ b ∧ ∃ n, val f (List.replicate n c) = v := by
  let u := fun n => val f (List.replicate n b)
  have un : ∀ n, 0 ≤ u n := fun n => val_nn hf.toRegular (by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hb)
  have reach : ∃ n, v ≤ u n := by
    by_contra! ht
    have inc : ∀ n : ℕ, (n : ℝ) * (f b v - v) ≤ u n := by
      intro n
      induction n with
      | zero => simp [u, val]
      | succ n ih =>
        have eq : u (n+1) = f b (u n) := by simp [u, val, List.replicate_succ]
        rw [eq, Nat.cast_succ, add_mul, one_mul]
        linarith [hf.excess hb (un n) (ht n).le]
    obtain ⟨n,hn⟩ := exists_nat_gt (v / (f b v - v))
    exact (ht n).not_ge (((div_lt_iff₀ (sub_pos.mpr h)).mp hn).le.trans (inc n))
  obtain ⟨n,hn⟩ := reach
  have hu := hv.trans_le hn
  refine ⟨v / u n * b, by positivity, ?_, n, ?_⟩
  · exact mul_le_of_le_one_left hb.le ((div_le_one hu).mpr hn)
  · rw [repeat_scale hf (div_pos hv hu) hb]
    exact div_mul_cancel₀ _ hu.ne'

theorem dp_iff {f} (hf : Bellman f) : Wins f ↔ Swap f := by
  refine ⟨?_, suff hf.toRegular⟩
  intro win a b v hb hab hv
  have ha := hb.trans_le hab
  rcases hv.eq_or_lt with h | h
  · subst v
    exact win [a,b] [b,a] (by simp [Pos, ha, hb]) (by simp [Down, hab]) (List.Perm.swap ..)
  by_cases ht : v < f b v
  · obtain ⟨c,hc,hcb,n,he⟩ := attainable hf hb h ht
    have hd : Down (a :: b :: List.replicate n c) := by
      simp only [Down, List.pairwise_cons]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · rw [(List.mem_replicate.mp hx).2]; exact hcb.trans hab
      · intro x hx
        rw [(List.mem_replicate.mp hx).2]; exact hcb
      · simp [List.pairwise_replicate]
    have hp : Pos (a :: b :: List.replicate n c) := by
      intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_,rfl⟩ <;> assumption
    rw [← he]
    exact win _ _ hp hd (List.Perm.swap ..)
  · have he := hf.above hb hv
    have e : f b v = v := le_antisymm (le_of_not_gt ht) he
    have hh := hf.excess hb hv (hf.above ha hv)
    rw [e] at hh ⊢
    linarith

theorem stopLoss_swap (f : Step) (a b v : ℝ) (d : Step)
    (hd : ∀ c x, f c x = x + d c x) :
    f b (f a v) ≤ f a (f b v) ↔
    d a v - d a (v + d b v) ≤ d b v - d b (v + d a v) := by
  simp only [hd]
  constructor <;> intro <;> linarith

#print axioms sorted_wins
#print axioms attainable
#print axioms dp_iff
#print axioms stopLoss_swap
end
end Prophet

namespace Prophet
noncomputable section
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def dp (μ : Measure Ω) (X : Ω → ℝ) (a v : ℝ) := ∫ w, max (a * X w) v ∂μ

theorem dp_bellman {X : Ω → ℝ} (h : Integrable X μ) (hx : ∀ᵐ w ∂μ, 0 ≤ X w) :
    Bellman (dp μ X) := by
  have hi : ∀ a v : ℝ, Integrable (fun w => max (a * X w) v) μ :=
    fun a v => (h.const_mul a).sup (integrable_const v)
  have above : ∀ a v, v ≤ dp μ X a v := by
    intro a v
    simpa [dp] using (integral_mono (integrable_const (μ := μ) v) (hi a v)
      (fun _ => le_max_right _ _))
  refine ⟨⟨fun {_ _} _ hv => hv.trans (above _ _), ?_⟩, fun {_ _} _ _ => above _ _, ?_, ?_, ?_⟩
  · intro a x y _ _ e
    exact integral_mono (hi a x) (hi a y) (fun _ => max_le_max le_rfl e)
  · intro a k x _ hk _
    unfold dp
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp [mul_max_of_nonneg _ _ hk.le, mul_assoc]
  · intro a b x _ e _
    apply integral_mono_ae (hi b x) (hi a x)
    filter_upwards [hx] with w hw
    exact max_le_max (mul_le_mul_of_nonneg_right e hw) le_rfl
  · intro a x y _ _ e
    have s : ∀ v, dp μ X a v - v = ∫ w, max (a * X w) v - v ∂μ := by
      intro v
      simp [integral_sub (hi a v) (integrable_const v), dp]
    rw [s,s]
    apply integral_mono ((hi a y).sub (integrable_const y)) ((hi a x).sub (integrable_const x))
    intro w
    change max (a * X w) y - y ≤ max (a * X w) x - x
    rw [← max_sub_sub_right, ← max_sub_sub_right, sub_self, sub_self]
    exact max_le_max (by linarith) le_rfl

theorem dp_characterization {X : Ω → ℝ} (h : Integrable X μ) (hx : ∀ᵐ w ∂μ, 0 ≤ X w) :
    Wins (dp μ X) ↔ Swap (dp μ X) := dp_iff (dp_bellman h hx)

/-- The two-scale check needs just the zero continuation. -/
theorem n2_test (f : Step) (m a b : ℝ) (h : ∀ c, f c 0 = c*m) :
    val f [b,a] ≤ val f [a,b] ↔ f b (a*m) ≤ f a (b*m) := by
  simp [val, h]

def affine (p m : ℝ → ℝ) (c v : ℝ) := p c * m c + (1-p c)*v

theorem st_swap (p m : ℝ → ℝ) (a b v : ℝ) :
    affine p m a (affine p m b v) - affine p m b (affine p m a v) =
      p a * p b * (m a - m b) := by unfold affine; ring

theorem st_regular {p m : ℝ → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hm : ∀ a, 0 ≤ m a) : Regular (affine p m) := by
  constructor
  · intro a x _ hx
    exact add_nonneg (mul_nonneg (hp a).1 (hm a)) (mul_nonneg (sub_nonneg.mpr (hp a).2) hx)
  · intro a x y _ _ e
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (hp a).2))

theorem fixed_threshold {p m : ℝ → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hm : ∀ a, 0 ≤ m a) : Wins (affine p m) ↔
    ∀ a b, 0 < b → b ≤ a → 0 < p a → 0 < p b → m b ≤ m a := by
  constructor
  · intro h a b hb e ha' hb'
    have ha := hb.trans_le e
    have sw := h [a,b] [b,a] (by simp [Pos, ha, hb]) (by simp [Down, e]) (List.Perm.swap ..)
    change affine p m b (affine p m a 0) ≤ affine p m a (affine p m b 0) at sw
    have pos := sub_nonneg.mpr sw
    rw [st_swap] at pos
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos (mul_pos ha' hb'))
  · intro h
    apply suff (st_regular hp hm)
    intro a b v hb e _
    rw [← sub_nonneg, st_swap]
    rcases (hp a).1.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    rcases (hp b).1.eq_or_lt with h2 | h2
    · rw [← h2]; simp
    exact mul_nonneg (mul_pos h1 h2).le (sub_nonneg.mpr (h a b hb e h1 h2))

theorem fixed_ratio (m : ℝ → ℝ) (a b t : ℝ) (_ha : 0 < a) (_hb : 0 < b) (ht : 0 < t) :
    b*m (t/b) ≤ a*m (t/a) ↔ m (t/b)/(t/b) ≤ m (t/a)/(t/a) := by
  field_simp

def rank (m : ℝ → ℝ) (l : List ℝ) := l.mergeSort (fun a b => decide (m b ≤ m a))

theorem rank_best {p m : ℝ → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hm : ∀ a, 0 ≤ m a) {l r} (h : Pos l) (e : l.Perm r) :
    val (affine p m) r ≤ val (affine p m) (rank m l) := by
  have pr : (rank m l).Perm l := List.mergeSort_perm .. 
  apply sorted_wins (st_regular hp hm) (fun x hx => h x (pr.mem_iff.mp hx)) (pr.trans e)
  have s : (rank m l).Pairwise (fun a b => decide (m b ≤ m a) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (m b ≤ m a))
      (by simp; grind) (by simp; grind) l
  apply s.imp
  intro a b hab v _
  rw [← sub_nonneg, st_swap]
  exact mul_nonneg (mul_nonneg (hp a).1 (hp b).1) (sub_nonneg.mpr (of_decide_eq_true hab))

/-- Tests the envelope against the scale-sorted return. I indexes thresholds
and, if desired, the common tie probability. -/
def best {I : Type*} (F : I → Step) (l : List ℝ) := ⨆ i, val (F i) l

theorem envelope_iff {I : Type*} [Nonempty I] (p m : I → ℝ → ℝ)
    (hp : ∀ i a, 0 ≤ p i a ∧ p i a ≤ 1) (hm : ∀ i a, 0 ≤ m i a)
    (bd : ∀ l, Pos l → BddAbove (Set.range (fun i => val (affine (p i) (m i)) l))) :
    (∀ l r, Pos l → Down l → l.Perm r →
      best (fun i => affine (p i) (m i)) r ≤ best (fun i => affine (p i) (m i)) l) ↔
    ∀ l, Pos l → Down l → ∀ i, val (affine (p i) (m i)) (rank (m i) l)
      ≤ best (fun j => affine (p j) (m j)) l := by
  constructor
  · intro win l h d i
    have pr : l.Perm (rank (m i) l) := (List.mergeSort_perm ..).symm
    exact (le_ciSup (bd _ (fun x hx => h _ (pr.mem_iff.mpr hx))) i).trans (win l _ h d pr)
  · intro test l r h d pr
    exact ciSup_le fun i => (rank_best (hp i) (hm i) h pr).trans (test l h d i)

#print axioms dp_characterization
#print axioms n2_test
#print axioms st_swap
#print axioms fixed_threshold
#print axioms fixed_ratio
#print axioms rank_best
#print axioms envelope_iff
end
end Prophet

namespace Prophet
open MeasureTheory Set
noncomputable section

def fail (p m : ℝ → ℝ) (z a : ℝ) := if 0 < z ∧ z < m a then 1-p a else 1
def layer (p m : ℝ → ℝ) (l : List ℝ) (z : ℝ) := 1-(l.map (fail p m z)).prod

lemma no_hit (p m : ℝ → ℝ) (l : List ℝ) (z : ℝ)
    (hs : ∀ a ∈ l, ¬(0 < z ∧ z < m a)) : (l.map (fail p m z)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := hs a (by simp)
    have eq := ih (fun b hb => hs b (by simp [hb]))
    simp only [List.map_cons,List.prod_cons,eq,fail,if_neg h,mul_one]

lemma split_layer (p m : ℝ → ℝ) (a : ℝ) (l : List ℝ) (hs : ∀ b ∈ l, m b ≤ m a) :
    layer p m (a::l) = fun z =>
      p a * (Ioo 0 (m a)).indicator (1 : ℝ → ℝ) z + (1-p a)*layer p m l z := by
  funext z
  by_cases h : 0 < z ∧ z < m a
  · rw [indicator_of_mem (show z ∈ Ioo 0 (m a) from h)]
    simp only [layer,List.map_cons,List.prod_cons,Pi.one_apply]
    rw [show fail p m z a = 1-p a from if_pos h]
    ring
  · have e := no_hit p m l z (fun b hb t => h ⟨t.1,t.2.trans_le (hs b hb)⟩)
    rw [indicator_of_notMem (show z ∉ Ioo 0 (m a) from h)]
    simp only [layer,List.map_cons,List.prod_cons,e]
    rw [show fail p m z a = 1 from if_neg h]
    ring

theorem layer_sorted (p m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) {l : List ℝ}
    (hs : l.Pairwise (fun a b => m b ≤ m a)) :
    Integrable (layer p m l) ∧ (∫ z, layer p m l z) = val (affine p m) l := by
  induction l with
  | nil =>
    have h0 : layer p m [] = 0 := by funext; simp [layer]
    rw [h0]; simp [val]
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hint,he⟩ := ih hs.2
    have h : Integrable ((Ioo 0 (m a)).indicator (1 : ℝ → ℝ)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const measure_Ioo_lt_top.ne)
    rw [split_layer p m a l hs.1]
    refine ⟨(h.const_mul _).add (hint.const_mul _), ?_⟩
    rw [integral_add (h.const_mul _) (hint.const_mul _), integral_const_mul,
      integral_indicator_one measurableSet_Ioo, Real.volume_real_Ioo, sub_zero,
      max_eq_left (hm a), integral_const_mul, he]
    rfl

theorem layer_formula (p m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) (l : List ℝ) :
    (∫ z, layer p m l z) = val (affine p m) (rank m l) := by
  have pr : (rank m l).Perm l := List.mergeSort_perm ..
  have hs : (rank m l).Pairwise (fun a b => decide (m b ≤ m a) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (m b ≤ m a))
      (by simp; grind) (by simp; grind) l
  have e : layer p m l = layer p m (rank m l) := by
    funext z
    exact congrArg (fun x : ℝ => 1-x) (pr.symm.map (fail p m z)).prod_eq
  rw [e]
  exact (layer_sorted p m hm (hs.imp (fun h => of_decide_eq_true h))).2

theorem threshold_characterization {I : Type*} [Nonempty I] (p m : I → ℝ → ℝ)
    (hp : ∀ i a, 0 ≤ p i a ∧ p i a ≤ 1) (hm : ∀ i a, 0 ≤ m i a)
    (bd : ∀ l, Pos l → BddAbove (Set.range (fun i => val (affine (p i) (m i)) l))) :
    (∀ l r, Pos l → Down l → l.Perm r →
      best (fun i => affine (p i) (m i)) r ≤ best (fun i => affine (p i) (m i)) l) ↔
    ∀ l, Pos l → Down l → ∀ i, (∫ z, layer (p i) (m i) l z)
      ≤ best (fun j => affine (p j) (m j)) l := by
  simp_rw [fun i l => layer_formula (p i) (m i) (hm i) l]
  exact envelope_iff p m hp hm bd

#print axioms layer_formula
#print axioms threshold_characterization
end
end Prophet

namespace Prophet
noncomputable section
/-- Normalize the smaller scale, to obtain exactly the two-parameter test. -/
theorem normalized_iff {f} (hf : Bellman f) :
    Wins f ↔ ∀ r v, 1 ≤ r → 0 ≤ v → f 1 (f r v) ≤ f r (f 1 v) := by
  rw [dp_iff hf]
  constructor
  · exact fun h r v e hv => h _ _ _ one_pos e hv
  intro test a b v hb he hv
  have ha := hb.trans_le he
  have hr := div_pos ha hb
  have ht := div_nonneg hv hb.le
  have h := mul_le_mul_of_nonneg_left
    (test (a/b) (v/b) ((one_le_div hb).mpr he) ht) hb.le
  rw [← hf.scale one_pos hb (hf.nonneg hr ht), ← hf.scale hr hb (hf.nonneg one_pos ht),
    ← hf.scale hr hb ht, ← hf.scale one_pos hb ht, mul_one, mul_div_cancel₀ a hb.ne',
    mul_div_cancel₀ v hb.ne'] at h
  exact h

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def excess (μ : Measure Ω) (X : Ω → ℝ) (a v : ℝ) :=
  ∫ w, max (a*X w-v) 0 ∂μ

theorem dp_loss {X : Ω → ℝ} (h : Integrable X μ) (a v : ℝ) :
    dp μ X a v = v + excess μ X a v := by
  have e : Integrable (fun w => max (a * X w) v) μ :=
    (h.const_mul a).sup (integrable_const v)
  have d : excess μ X a v = dp μ X a v - v := by
    unfold excess dp
    have eq : (fun w => max (a * X w - v) 0) = fun w => max (a * X w) v - v := by
      funext w
      rw [← max_sub_sub_right,sub_self]
    rw [eq,integral_sub e (integrable_const v)]
    simp
  rw [d]; ring

theorem exact_test {X : Ω → ℝ} (h : Integrable X μ) (hx : ∀ᵐ w ∂μ, 0 ≤ X w) :
    Wins (dp μ X) ↔ ∀ r v, 1 ≤ r → 0 ≤ v →
      excess μ X r v - excess μ X r (v + excess μ X 1 v) ≤
      excess μ X 1 v - excess μ X 1 (v + excess μ X r v) := by
  rw [normalized_iff (dp_bellman h hx)]
  simp_rw [fun r v => stopLoss_swap (dp μ X) r 1 v (excess μ X) (dp_loss h)]

theorem fixed_all_scales (m p : ℝ → ℝ) :
    (∀ t a b : ℝ, 0 < t → 0 < b → b ≤ a → 0 < p (t/a) → 0 < p (t/b) →
      b*m (t/b) ≤ a*m (t/a)) ↔
    ∀ x y, 0 < x → x ≤ y → 0 < p x → 0 < p y → m y/y ≤ m x/x := by
  constructor
  · intro h x y hx e px py
    have hy := hx.trans_le e
    have le : 1/y ≤ 1/x := one_div_le_one_div_of_le hx e
    have l : 0 < 1/y := by positivity
    have r := h 1 (1/x) (1/y) one_pos l le (by simpa using px) (by simpa using py)
    simpa using (fixed_ratio m (1/x) (1/y) 1 (l.trans_le le) l one_pos).mp r
  · intro h t a b ht hb e ha' hb'
    have ha := hb.trans_le e
    rw [fixed_ratio m a b t ha hb ht]
    exact h _ _ (div_pos ht ha) (div_le_div_of_nonneg_left ht.le hb e) ha' hb'

#print axioms normalized_iff
#print axioms dp_loss
#print axioms exact_test
#print axioms fixed_all_scales
end
end Prophet

#print axioms Prophet.val_nn
#print axioms Prophet.lift_front
#print axioms Prophet.suff
#print axioms Prophet.repeat_scale
#print axioms Prophet.dp_bellman
#print axioms Prophet.st_regular
#print axioms Prophet.no_hit
#print axioms Prophet.split_layer
#print axioms Prophet.layer_sorted
