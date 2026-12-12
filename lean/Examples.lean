import Mathlib
/-! Exact real-valued certificates for the separations.
All threshold upper bounds allow an arbitrary decision at each tie. -/
namespace Witness
noncomputable section

/-- Atoms 0,1,3 with weights 4/8,3/8,1/8 respectively.
Continuation values in all the following formulas are nonnegative. -/
def f (c v : ℝ) := v/2 + 3/8 * max c v + 1/8 * max (3*c) v

theorem mean (c : ℝ) (hc : 0 < c) : f c 0 = 3*c/4 := by
  unfold f
  rw [max_eq_left hc.le, max_eq_left (by linarith : 0 ≤ 3*c)]
  ring

theorem two (a b : ℝ) (hb : 0 < b) (h : b ≤ a) :
    f b (f a 0) ≤ f a (f b 0) ∧ f a (f b 0) = 3*a/4+3*b/8 := by
  rw [mean a (by linarith), mean b hb]
  unfold f
  rw [max_eq_left (by linarith : 3*b/4 ≤ a), max_eq_left (by linarith : 3*b/4 ≤ 3*a)]
  constructor
  · rcases le_total (3*a/4) b with e|e
    · rw [max_eq_left e, max_eq_left (by linarith : 3*a/4 ≤ 3*b)]
      linarith
    · rw [max_eq_right e]
      rcases le_total (3*a/4) (3*b) with u|u
      · rw [max_eq_left u]; linarith
      · rw [max_eq_right u]; linarith
  · ring

def a : ℝ := 101/100
theorem dp_three :
    f a (f 1 (f 1 0)) = 2181/1600 ∧ f 1 (f a (f 1 0)) = 4371/3200 ∧
    f a (f 1 (f 1 0)) < f 1 (f a (f 1 0)) := by norm_num [a, f, max_def]

/-- A stop or a continuation at an atom. p can depend on the index. -/
def pick (x v p : ℝ) := p*x+(1-p)*v
def Tie (t x p : ℝ) := 0 ≤ p ∧ p ≤ 1 ∧ (t < x → p = 1) ∧ (x < t → p = 0)
theorem pick_le {x v p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    pick x v p ≤ max x v := by
  unfold pick
  rcases le_total x v with hx|hx
  · rw [max_eq_right hx]; nlinarith
  · rw [max_eq_left hx]; nlinarith
theorem pick_upper {x v p w : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hx : x ≤ w) (hv : v ≤ w) :
    pick x v p ≤ w := (pick_le hp hq).trans (max_le hx hv)
theorem pick_lower {x v p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    0 ≤ pick x v p := add_nonneg (mul_nonneg hp hx) (mul_nonneg (by linarith) hv)

/-- Event probabilities at the three atoms in increasing order. -/
structure Rule where
  z : ℝ
  l : ℝ
  h : ℝ
def legal (t c : ℝ) (s : Rule) := Tie t 0 s.z ∧ Tie t c s.l ∧ Tie t (3*c) s.h
def st (c : ℝ) (s : Rule) (v : ℝ) :=
  pick 0 v s.z / 2 + 3/8 * pick c v s.l + 1/8 * pick (3*c) v s.h
def allPos : Rule := ⟨0,1,1⟩
def high : Rule := ⟨0,0,1⟩

theorem st_bound {c t v w : ℝ} {s : Rule} (e : legal t c s) (hv : v ≤ w) (hw : 0 ≤ w) :
    st c s v ≤ f c w := by
  rcases e with ⟨⟨e1,e2,_⟩,⟨e3,e4,_⟩,⟨e5,e6,_⟩⟩
  unfold st f
  linarith [pick_upper e1 e2 hw hv, (pick_le (x := c) (v := v) e3 e4).trans
    (max_le_max le_rfl hv), (pick_le (x := 3*c) (v := v) e5 e6).trans (max_le_max le_rfl hv)]

theorem st_two (x y : ℝ) (hy : 0 < y) (hh : y ≤ x) (t : ℝ) (i j : Rule)
    (hi : legal t y i) (hj : legal t x j) :
    st y i (st x j 0) ≤ st x allPos (st y allPos 0) ∧
    legal (y/2) x allPos ∧ legal (y/2) y allPos := by
  have h0 : 0 ≤ f x 0 := by rw [mean x (by linarith)]; linarith
  refine ⟨(st_bound hi (st_bound hj le_rfl le_rfl) h0).trans ((two x y hy hh).1.trans ?_), ?_⟩
  · rw [(two x y hy hh).2]
    unfold st pick allPos
    norm_num; linarith
  · simp [legal, allPos, Tie]; grind

theorem st_three (t : ℝ) (i j k : Rule) (hi : legal t a i) (hj : legal t a j)
    (hk : legal t 1 k) : st a i (st a j (st 1 k 0)) ≤ 1059/800 := by
  have last : st 1 k 0 ≤ 3/4 := by
    exact (st_bound hk (le_refl 0) le_rfl).trans (by norm_num [f,max_def])
  rcases lt_or_ge t a with ht|ht
  · have eq : ∀ {s : Rule} {v w : ℝ}, legal t a s → v ≤ w → 0 ≤ w →
        st a s v ≤ w/2+3*a/4 := by
      intro s v w hs hv hw
      have en := pick_upper hs.1.1 hs.1.2.1 hw hv
      unfold st
      rw [hs.2.1.2.2.1 ht, hs.2.2.2.2.1 (by unfold a at *; linarith)]
      unfold pick at *
      linarith
    have h1 := eq hj last (by norm_num)
    have h2 := eq hi h1 (by unfold a; norm_num)
    unfold a at *
    linarith
  · have ll : st 1 k 0 ≤ 3/8 := by
      unfold st
      rw [hk.2.1.2.2.2 (by unfold a at ht; linarith)]
      unfold pick; linarith [hk.2.2.2.1]
    have e1 := st_bound hj ll (by norm_num)
    have e2 := st_bound hi e1 (by norm_num [a,f,max_def])
    apply e2.trans
    norm_num [a, f, max_def]

theorem st_three_witness :
    legal (201/200) 1 high ∧ legal (201/200) a allPos ∧
    st 1 high (st a allPos (st a allPos 0)) = 8763/6400 ∧
    (1059:ℝ)/800 < 8763/6400 := by
  norm_num [a, legal, Tie, high, allPos, st, pick]

/-- General DP proof for two positive levels with optional zero.
M is the mean, H is the upper atom's contribution, z is the mass at zero
and q is the probability below the upper atom. -/
def line (m z c x : ℝ) := m*c+z*x
def tri (m z h q c v : ℝ) := max v (max (line m z c v) (line h q c v))

theorem tri_swap (m z h q x y v : ℝ) (_hy : 0 < y) (he : y ≤ x)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hz' : z ≤ 1) (hq' : q ≤ 1)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hmh : h ≤ m) (cond : q*m ≤ h) :
    tri m z h q y (tri m z h q x v) ≤ tri m z h q x (tri m z h q y v) := by
  have swap : ∀ u r w s : ℝ, 0 ≤ r → r*w ≤ u →
      line u r y (line w s x v) ≤ line u r x (line w s y v) := by
    intro u r w s _ h1
    unfold line
    linarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h1)]
  have step : ∀ u r : ℝ, 0 ≤ u → 0 ≤ r → r ≤ 1 → r*m ≤ u → r*h ≤ u →
      line u r y (tri m z h q x v) ≤ line u r x (tri m z h q y v) := by
    intro u r hu hr _ hm' hh'
    have ym : line m z y v ≤ tri m z h q y v :=
      (le_max_left ..).trans (le_max_right ..)
    have yh : line h q y v ≤ tri m z h q y v :=
      (le_max_right ..).trans (le_max_right ..)
    have yv : v ≤ tri m z h q y v := le_max_left ..
    rcases max_choice v (max (line m z x v) (line h q x v)) with e|e
    · change line u r y (max _ _) ≤ _
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left he hu) (mul_le_mul_of_nonneg_left yv hr)
    · change line u r y (max _ _) ≤ _
      rw [e]
      rcases max_choice (line m z x v) (line h q x v) with e'|e'
      · rw [e']
        exact (swap _ _ _ _ hr hm').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ym hr))
      · rw [e']
        exact (swap _ _ _ _ hr hh').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left yh hr))
  have yv : v ≤ tri m z h q y v := le_max_left ..
  have u : tri m z h q x v ≤ tri m z h q x (tri m z h q y v) :=
    max_le_max yv (max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left yv hz))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left yv hq)))
  exact max_le u ((max_le_max (step m z hm hz hz' (by nlinarith) (by nlinarith))
    (step h q hh hq hq' cond (by nlinarith))).trans (le_max_right ..))

def g (c v : ℝ) := (max c v + max (3*c) v)/2
theorem g_line {c v : ℝ} (hc : 0 < c) : g c v = tri 2 0 (3/2) (1/2) c v := by
  unfold g tri line
  grind

theorem dp_yes {x y : ℝ} (v : ℝ) (hy : 0 < y) (he : y ≤ x) :
    g y (g x v) ≤ g x (g y v) := by
  have hx := hy.trans_le he
  simp only [g_line hy, g_line hx]
  exact tri_swap _ _ _ _ _ _ _ hy he (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def stg (c : ℝ) (s : Rule) (v : ℝ) := (pick c v s.l + pick (3*c) v s.h)/2
theorem st_no (t : ℝ) (i j : Rule) (hi : legal t a i) (hj : legal t 1 j) :
    stg a i (stg 1 j 0) ≤ 453/200 ∧
    legal (201/200) 1 high ∧ legal (201/200) a allPos ∧
    stg 1 high (stg a allPos 0) = 251/100 ∧ (453:ℝ)/200 < 251/100 := by
  refine ⟨?_, by norm_num [legal, Tie, a, high, allPos, stg, pick]⟩
  rcases lt_or_ge t a with ht|ht
  · unfold stg
    rw [hi.2.1.2.2.1 ht, hi.2.2.2.2.1 (by unfold a at *; linarith)]
    norm_num [a,pick]
  · have h : stg 1 j 0 ≤ 3/2 := by
      unfold stg
      rw [hj.2.1.2.2.2 (by unfold a at ht; linarith)]
      unfold pick; linarith [hj.2.2.2.1]
    have e := pick_upper hi.2.1.1 hi.2.1.2.1 (by norm_num [a] : a ≤ 3/2) h
    have d := pick_upper hi.2.2.1 hi.2.2.2.1 le_rfl (h.trans (by norm_num [a] : (3:ℝ)/2 ≤ 3*a))
    unfold stg a at *
    linarith

#print axioms two
#print axioms dp_three
#print axioms st_two
#print axioms st_three
#print axioms st_three_witness
#print axioms tri_swap
#print axioms dp_yes
#print axioms st_no
end
end Witness

#print axioms Witness.mean
#print axioms Witness.pick_le
#print axioms Witness.pick_upper
#print axioms Witness.pick_lower
#print axioms Witness.st_bound
#print axioms Witness.g_line
