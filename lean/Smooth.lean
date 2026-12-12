import Mathlib
/-! Smooth DP criterion. We work in log coordinates and rule out interior
minima. The one-sided boundary at zero continuation is the two-item test. -/
namespace Interior
open Real Set Filter Topology
noncomputable section

lemma second {G d : ℝ → ℝ} {h : ℝ} (hg : IsLocalMin G 0)
    (hd : ∀ x, HasDerivAt G (d x) x) (hh : HasDerivAt d h 0) : 0 ≤ h := by
  by_contra! bad
  have he := hg.hasDerivAt_eq_zero (hd 0)
  have ev := (hh.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds bad)
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), G 0 ≤ G x :=
    (show ∀ᶠ x in 𝓝 (0:ℝ), G 0 ≤ G x from hg).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ev.and hl)
  change 0 < b at hb
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope G d hb
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hi : G 0 ≤ G b := (hb' ⟨hb,le_rfl⟩).2
  have hw : x⁻¹ • (d (0+x)-d 0) < 0 := (hb' ⟨hx.1,hx.2.le⟩).1
  rw [zero_add, he, sub_zero, ex, smul_eq_mul] at hw
  exact hw.not_ge (mul_nonneg (inv_nonneg.mpr hx.1.le)
    (div_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hb.le)))

structure Data (L B k : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < L x
  bp : ∀ x, 0 < B x
  bl : ∀ x, B x < 1
  dl : ∀ x, HasDerivAt L (-B x) x
  db : ∀ x, HasDerivAt B (-(k x*B x*(1-B x))) x
  shape : ∀ a b c, a < b → b < c → k b < max (k a) (k c)

variable {L B k : ℝ → ℝ}

def W (B : ℝ → ℝ) (x : ℝ) := log (1-B x)-log (B x)

lemma logit (a : Data L B k) (x : ℝ) : HasDerivAt (W B) (k x) x := by
  have u := sub_pos.mpr (a.bl x)
  have v := a.bp x
  have h := (((a.db x).const_sub 1).log u.ne').sub ((a.db x).log v.ne')
  convert h using 1 <;> try rfl
  field_simp
  ring

lemma station (a : Data L B k) {x y s t : ℝ}
    (hs : B s = B x*(1-B t)) (ht : B t = B y*(1-B s)) :
    W B s - W B x - log (1-B x) = W B t - W B y - log (1-B y) := by
  have ex : 1-B x = (1-B x*B y)*(1-B s) := by
    linear_combination hs - B x * ht
  have ey : 1-B y = (1-B x*B y)*(1-B t) := by
    linear_combination ht - B y * hs
  have h : 0 < 1-B x*B y := by nlinarith [a.bp x,a.bl x,a.bl y]
  have l : ∀ u, 0 < 1-B u := fun u => sub_pos.mpr (a.bl u)
  have e1 := congrArg log ex
  have e2 := congrArg log ey
  have e3 := congrArg log hs
  have e4 := congrArg log ht
  rw [log_mul h.ne' (l _).ne'] at e1 e2
  rw [log_mul (a.bp _).ne' (l _).ne'] at e3 e4
  unfold W
  linarith

theorem compare_K (a : Data L B k) {x y : ℝ} (xy : x < y)
    (hs : B (x+L y) = B x*(1-B (y+L x))) (ht : B (y+L x) = B y*(1-B (x+L y))) :
    k (x+L y) < k x ∧ k y < k (y+L x) := by
  let Z := fun u => u+L x+L y-L u
  let G := fun u => W B (Z u)-W B u-log (1-B u)
  have dx : Z x = x+L y := by unfold Z; ring
  have dy : Z y = y+L x := by unfold Z; ring
  have anti : StrictAnti L := strictAnti_of_deriv_neg fun u => by
    rw [(a.dl u).deriv]; exact neg_neg_of_pos (a.bp u)
  have hd : ∀ u, HasDerivAt G ((1+B u)*(k (Z u)-k u)) u := by
    intro u
    have dz : HasDerivAt Z (1+B u) u := by
      simpa [Z,sub_neg_eq_add] using
        ((((hasDerivAt_id' u).add_const (L x)).add_const (L y)).fun_sub (a.dl u))
    have pos := sub_pos.mpr (a.bl u)
    have d := (((logit a (Z u)).comp u dz).sub (logit a u)).sub
      (((a.db u).const_sub 1).log pos.ne')
    convert d using 1 <;> try rfl
    field_simp
    ring
  have eq : G x = G y := by
    unfold G
    rw [dx,dy]
    exact station a hs ht
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero xy
    (fun v _ => (hd v).continuousAt.continuousWithinAt) eq (fun v _ => hd v)
  have same : k (Z u) = k u :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by linarith [a.bp u]))
  have p : u < Z u := by unfold Z; linarith [anti hu.1,a.pos y]
  have p1 : x+L y < Z u := by unfold Z; linarith [anti hu.1,hu.1]
  have p2 : Z u < y+L x := by unfold Z; linarith [anti hu.2,hu.2]
  have e1 := a.shape _ _ _ hu.1 p
  have e2 := a.shape _ _ _ p p2
  have e3 := a.shape _ _ _ (show x < x + L y by linarith [a.pos y]) p1
  have e4 := a.shape _ _ _ hu.2 (show y < y+L x by linarith [a.pos x])
  grind

def P (L : ℝ → ℝ) (x y : ℝ) := L y + L (x+L y)-L x-L (y+L x)
def V (L B : ℝ → ℝ) (x y d e : ℝ) :=
  -B y*e + -B (x+L y)*(d-B y*e) - -B x*d - -B (y+L x)*(e-B x*d)

def Q (X Y S T i j m n d e : ℝ) :=
  -i*X*(1-X)*(1-T)*d^2 + j*Y*(1-Y)*(1-S)*e^2 +
    m*S*(1-S)*(d-Y*e)^2 - n*T*(1-T)*(e-X*d)^2

theorem curvature (X Y S T i j m n : ℝ)
    (xp : 0 < X) (_yp : 0 < Y) (xl : X < 1) (yl : Y < 1)
    (sp : 0 < S) (tp : 0 < T) (hs : S = X*(1-T)) (ht : T = Y*(1-S))
    (hi : m < i) (hj : j < n) :
    Q X Y S T i j m n 1 0 < 0 ∨ Q X Y S T i j m n 1 1 < 0 := by
  have xx : Q X Y S T i j m n 1 0 =
      S*(-(1-X)*(i-m)+X*T*(m-n)) := by
    unfold Q
    linear_combination (i*(1-X)-m*S+n*T*X)*hs
  have yy : Q X Y S T i j m n 0 1 =
      T*(-(1-Y)*(n-j)+Y*S*(m-n)) := by
    unfold Q
    linear_combination -(j*(1-Y)-n*T+m*S*Y)*ht
  have diag : Q X Y S T i j m n 1 1 =
      Q X Y S T i j m n 1 0 + Q X Y S T i j m n 0 1 - 2*S*T*(m-n) := by
    unfold Q
    linear_combination -2*n*T*hs + 2*m*S*ht
  have e1 := mul_pos (mul_pos sp (sub_pos.mpr xl)) (sub_pos.mpr hi)
  have e2 := mul_pos (mul_pos tp (sub_pos.mpr yl)) (sub_pos.mpr hj)
  rcases le_total m n with h|h
  · left
    rw [xx]
    linarith [mul_nonneg (mul_pos (mul_pos sp xp) tp).le (sub_nonneg.mpr h)]
  · right
    rw [diag, xx, yy]
    linarith [mul_nonneg (mul_pos (mul_pos sp tp)
      (show 0 < 2-X-Y by linarith)).le (sub_nonneg.mpr h)]


def path (x d u : ℝ) := x + d*u
lemma path_d (x d u : ℝ) : HasDerivAt (path x d) d u := by
  have h := ((hasDerivAt_id' u).const_mul d).const_add x
  rw [mul_one] at h
  exact h

lemma path_first (a : Data L B k) (x y d e u : ℝ) :
    HasDerivAt (fun v => P L (path x d v) (path y e v))
      (V L B (path x d u) (path y e u) d e) u := by
  have dx := path_d x d u
  have dy := path_d y e u
  have dlx := (a.dl _).comp u dx
  have dly := (a.dl _).comp u dy
  have ds := dx.fun_add dly
  have dt := dy.fun_add dlx
  have h := ((dly.fun_add ((a.dl _).comp u ds)).fun_sub dlx).fun_sub ((a.dl _).comp u dt)
  unfold V
  simp only [sub_eq_add_neg, neg_mul] at h ⊢
  exact h

lemma path_second (a : Data L B k) (x y d e u : ℝ) :
    let X := path x d u
    let Y := path y e u
    let S := X+L Y
    let T := Y+L X
    HasDerivAt (fun v => V L B (path x d v) (path y e v) d e)
      (Q (B X) (B Y) (B S) (B T) (k X) (k Y) (k S) (k T) d e) u := by
  have dx := path_d x d u
  have dy := path_d y e u
  have ds := dx.fun_add ((a.dl _).comp u dy)
  have dt := dy.fun_add ((a.dl _).comp u dx)
  have bx := (a.db _).comp u dx
  have by' := (a.db _).comp u dy
  have bs := (a.db _).comp u ds
  have bt := (a.db _).comp u dt
  have z1 := by'.neg.mul_const e
  have z2 := bs.neg.fun_mul ((by'.mul_const e).const_sub d)
  have z3 := bx.neg.mul_const d
  have z4 := bt.neg.fun_mul ((bx.mul_const d).const_sub e)
  have dh := ((z1.fun_add z2).fun_sub z3).fun_sub z4
  dsimp only
  convert dh using 1 <;> try rfl
  unfold Q
  simp only [Pi.neg_apply,Function.comp_apply]
  ring

theorem no_minimum (a : Data L B k) {x y : ℝ} (xy : x < y)
    (bad : ∀ d e : ℝ, IsLocalMin (fun u => P L (path x d u) (path y e u)) 0) : False := by
  have first : ∀ d e, V L B x y d e = 0 := by
    intro d e
    simpa [path] using (bad d e).hasDerivAt_eq_zero (path_first a x y d e 0)
  have sx := first 1 0
  have sy := first 0 1
  unfold V at sx sy
  have hs : B (x+L y) = B x*(1-B (y+L x)) := by linarith
  have ht : B (y+L x) = B y*(1-B (x+L y)) := by linarith
  obtain ⟨hi,hj⟩ := compare_K a xy hs ht
  have neg := curvature _ _ _ _ _ _ _ _ (a.bp x) (a.bp y) (a.bl x) (a.bl y)
    (a.bp _) (a.bp _) hs ht hi hj
  have h2 : ∀ d e, 0 ≤ Q (B x) (B y) (B (x+L y)) (B (y+L x))
      (k x) (k y) (k (x+L y)) (k (y+L x)) d e := by
    intro d e
    simpa only [path, mul_zero, add_zero] using
      second (bad d e) (path_first a x y d e) (path_second a x y d e 0)
  exact neg.elim (not_lt_of_ge (h2 1 0)) (not_lt_of_ge (h2 1 1))

#print axioms compare_K
#print axioms curvature
#print axioms path_second
#print axioms no_minimum
end
end Interior

namespace Interior
open Real Set Filter Topology
noncomputable section

/-- Compactness and change of variables for the normalized swap. A uniform
tail bound is encoded in its epsilon form. -/
theorem smooth_swap {L B k : ℝ → ℝ} (a : Data L B k)
    (D : ℝ × ℝ → ℝ)
    (hc : ContinuousOn D (Icc 0 1 ×ˢ Ici 0))
    (edge : ∀ b v : ℝ, b ∈ Icc 0 1 → 0 ≤ v → b = 0 ∨ b = 1 ∨ v = 0 → 0 ≤ D (b,v))
    (tail : ∀ ε : ℝ, ε < 0 → ∃ R : ℝ, ∀ b v, b ∈ Icc (0:ℝ) 1 → R ≤ v → ε < D (b,v))
    (eq : ∀ x y : ℝ, x < y → D (exp (x-y),exp x) = P L x y)
    (b v : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (hv : 0 ≤ v) : 0 ≤ D (b,v) := by
  by_contra! bad
  obtain ⟨R,hR⟩ := tail _ bad
  let N := max R (v+1)
  let s := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) N
  have hm : (b,v) ∈ s := ⟨hb,hv,le_trans (by linarith) (le_max_right R (v+1))⟩
  have sub : s ⊆ Icc (0:ℝ) 1 ×ˢ Ici 0 := fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨⟨u,w⟩,hu,minim⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show s.Nonempty from ⟨_,hm⟩) (hc.mono sub)
  have low : D (u,w) < 0 := (minim hm).trans_lt bad
  obtain ⟨(hu' : u ∈ Icc (0:ℝ) 1),(hw : w ∈ Icc (0:ℝ) N)⟩ := hu
  have inn : ¬(u = 0 ∨ u = 1 ∨ w = 0) := fun e => low.not_ge (edge u w hu' hw.1 e)
  have pu : 0 < u := lt_of_le_of_ne hu'.1 (by grind)
  have eu : u < 1 := lt_of_le_of_ne hu'.2 (by grind)
  have pw : 0 < w := lt_of_le_of_ne hw.1 (by grind)
  have globalMin : ∀ z t, z ∈ Icc (0:ℝ) 1 → 0 ≤ t → D (u,w) ≤ D (z,t) := by
    intro z t hz ht
    rcases le_total t N with h|h
    · exact minim (show (z,t) ∈ s from ⟨hz,ht,h⟩)
    · exact (minim hm).trans (hR z t hz ((le_max_left ..).trans h)).le
  let x := log w
  let y := x - log u
  have xy : x < y := by unfold y; linarith [log_neg pu eu]
  have pe : P L x y = D (u,w) := by
    rw [← eq x y xy, show x-y=log u by unfold y; ring,exp_log pu]
    simp [x,exp_log pw]
  apply no_minimum a xy
  intro d e
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), path x d t < path y e t :=
    (path_d x d 0).continuousAt.eventually_lt (path_d y e 0).continuousAt
      (by simpa [path] using xy)
  change ∀ᶠ t in 𝓝 (0:ℝ), P L (path x d 0) (path y e 0) ≤ P L (path x d t) (path y e t)
  filter_upwards [hn] with t ht
  rw [show path x d 0 = x by simp [path], show path y e 0 = y by simp [path], pe, ← eq _ _ ht]
  exact globalMin _ _ ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr ht.le)⟩ (exp_pos _).le

#print axioms smooth_swap
end
end Interior

#print axioms Interior.second
#print axioms Interior.logit
#print axioms Interior.station
#print axioms Interior.path_d
#print axioms Interior.path_first
