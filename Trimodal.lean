import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sharp fixed-point counts for the trimodal random-field Ising equation

The original parameters and map are defined in `Valid` and `T`. The scaled residual
is `F`. Its derivative has the sign of a cubic evaluated in the coordinate `z`.
The final theorem `Trimodal.main` uses the original parameters.
-/

noncomputable section
open Real Set Filter Topology
set_option maxHeartbeats 800000

/-! ## Hyperbolic identities and the scaled residual -/

namespace Trimodal

theorem tanh_der (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  simp only [← tanh_eq_sinh_div_cosh] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']
  all_goals nlinarith [cosh_sq_sub_sinh_sq x]

theorem tanh_sq (x : ℝ) : tanh x ^ 2 < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_pow, div_lt_iff₀ (pow_pos (cosh_pos x) 2)]
  linarith [cosh_sq_sub_sinh_sq x]

theorem tanh_mono : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_der x).deriv]
  exact sub_pos.mpr (tanh_sq x)

theorem tanh_positive {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  simpa using tanh_mono hx

theorem tanh_lt (x : ℝ) : tanh x < 1 := by
  nlinarith [tanh_sq x, sq_nonneg (tanh x - 1)]

theorem tanh_cont : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (tanh_der x).continuousAt

theorem denom (x a : ℝ) : 0 < 1 - tanh a ^ 2 * tanh x ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (tanh_sq x).le (sq_nonneg (tanh a))
  linarith [tanh_sq a]

theorem add_tanh (x a : ℝ) :
    tanh (x+a) = (tanh x + tanh a) / (1 + tanh x * tanh a) := by
  have hd : 0 < 1 + tanh x * tanh a := by
    nlinarith [sq_nonneg (tanh x + tanh a), tanh_sq x, tanh_sq a]
  rw [eq_div_iff hd.ne']
  simp only [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne', (cosh_pos a).ne', (cosh_pos (x+a)).ne']
  rw [sinh_add, cosh_add]
  ring

def s (a : ℝ) := tanh a ^ 2
def z (a x : ℝ) := tanh x ^ 2 / (1 - s a * tanh x ^ 2)

theorem sp {a : ℝ} (ha : 0 < a) : 0 < s a := pow_pos (tanh_positive ha) 2
theorem sl (a : ℝ) : 0 < 1 - s a := sub_pos.mpr (tanh_sq a)

theorem z_zero (a : ℝ) : z a 0 = 0 := by simp [z]
theorem z_nonneg (a x : ℝ) : 0 ≤ z a x :=
  div_nonneg (sq_nonneg _) (denom x a).le

theorem z_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < z a x :=
  div_pos (pow_pos (tanh_positive hx) 2) (denom x a)

theorem z_mono (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) : z a x < z a y := by
  have h : 0 ≤ tanh x := by simpa using tanh_mono.monotone hx
  unfold z s
  rw [div_lt_div_iff₀ (denom x a) (denom y a)]
  nlinarith only [pow_lt_pow_left₀ (tanh_mono hy) h (by decide : (2:ℕ) ≠ 0)]

theorem z_cont (a : ℝ) : Continuous (z a) :=
  (tanh_cont.pow 2).div (continuous_const.sub (continuous_const.mul (tanh_cont.pow 2)))
    fun x => (denom x a).ne'

def F (a A B x : ℝ) : ℝ :=
  A * tanh x + B * ((tanh (x+a) + tanh (x-a)) / (2*(1-s a))) - x

theorem F_neg (a A B x : ℝ) : F a A B (-x) = - F a A B x := by
  unfold F
  rw [show -x+a = -(x-a) by ring, show -x-a = -(x+a) by ring,
    tanh_neg, tanh_neg, tanh_neg]
  ring

@[simp] theorem F_zero (a A B : ℝ) : F a A B 0 = 0 := by
  have h := F_neg a A B 0
  rw [neg_zero] at h
  linarith

theorem F_tail (a : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    ∃ w, v < w ∧ F a A B w < 0 := by
  obtain ⟨w,hw⟩ := exists_gt (max v (A + B * (2 / (2*(1-s a)))))
  refine ⟨w, (max_lt_iff.mp hw).1, sub_neg.mpr ?_⟩
  apply lt_trans _ (max_lt_iff.mp hw).2
  have hs := sl a
  exact add_lt_add (by simpa using mul_lt_mul_of_pos_left (tanh_lt w) hA)
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith [tanh_lt (w+a), tanh_lt (w-a)]) (by positivity)) hB)

theorem F_der_raw (a A B x : ℝ) :
    HasDerivAt (F a A B)
      (A * (1 - tanh x ^ 2) + B * (((1 - tanh (x+a) ^ 2) +
      (1 - tanh (x-a) ^ 2)) / (2*(1-s a))) - 1) x := by
  have hp := (tanh_der (x+a)).comp x ((hasDerivAt_id' x).add_const a)
  have hm := (tanh_der (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  simpa only [Function.comp_def, mul_one, F] using
    (((tanh_der x).const_mul A).add (((hp.add hm).div_const (2*(1-s a))).const_mul B)).sub
      (hasDerivAt_id' x)

theorem F_cont (a A B : ℝ) : Continuous (F a A B) :=
  continuous_iff_continuousAt.mpr fun x => (F_der_raw a A B x).continuousAt
end Trimodal

/-! ## The derivative cubic -/

namespace Trimodal

def cubic (d e f g u : ℝ) := d + e*u + f*u^2 - g*u^3

def lin (a A B : ℝ) := 3*s a*B - (1-s a)*(A+B) - s a
def quad (a B : ℝ) := B*s a*(5*s a-3)
def lead (a B : ℝ) := 2*B*(s a)^2*(1-s a)
def P (a A B : ℝ) := cubic (A+B-1) (lin a A B) (quad a B) (lead a B)
def D (a A B x : ℝ) := (1 - s a * tanh x ^ 2) * P a A B (z a x)

theorem lead_pos {a B : ℝ} (ha : 0 < a) (hB : 0 < B) : 0 < lead a B := by
  have := sp ha
  have := sl a
  unfold lead
  positivity

theorem pair_der (x a : ℝ) :
    ((1 - tanh (x+a)^2) + (1 - tanh (x-a)^2)) / (2*(1-s a)) =
    (1-tanh x^2) * (1+s a*tanh x^2) / (1-s a*tanh x^2)^2 := by
  have hp : 0 < 1 + tanh x * tanh a := by
    nlinarith [sq_nonneg (tanh x + tanh a), tanh_sq x, tanh_sq a]
  have hm : 0 < 1 - tanh x * tanh a := by
    nlinarith [sq_nonneg (tanh x - tanh a), tanh_sq x, tanh_sq a]
  rw [sub_eq_add_neg x a, add_tanh x a, add_tanh x (-a), tanh_neg, mul_neg]
  simp only [← sub_eq_add_neg]
  have hd : 1 - s a*tanh x^2 = (1 + tanh x * tanh a)*(1 - tanh x * tanh a) := by
    unfold s
    ring
  rw [hd]
  field_simp [hp.ne', hm.ne', (sl a).ne']
  unfold s
  ring

theorem rational_identity (S A B y : ℝ) (hd : 1-S*y ≠ 0) :
    A*(1-y) + B*((1-y)*(1+S*y)/(1-S*y)^2) - 1 =
    (1-S*y)*cubic (A+B-1) (3*S*B-(1-S)*(A+B)-S) (B*S*(5*S-3))
      (2*B*S^2*(1-S)) (y/(1-S*y)) := by
  unfold cubic
  field_simp
  ring

theorem F_der (a A B x : ℝ) : HasDerivAt (F a A B) (D a A B x) x := by
  have h := F_der_raw a A B x
  rw [pair_der, rational_identity (s a) A B (tanh x ^ 2) (denom x a).ne'] at h
  exact h

theorem cubic_factor {d e f g u v w : ℝ} (huv : u < v) (hvw : v < w)
    (hu : cubic d e f g u = 0) (hv : cubic d e f g v = 0) (hw : cubic d e f g w = 0) :
    f = g*(u+v+w) ∧ ∀ x, cubic d e f g x = g*(u-x)*(v-x)*(w-x) := by
  have ht : ∀ t, u < t → cubic d e f g t = 0 →
      e + f*(t+u) - g*(t^2+t*u+u^2) = 0 := by
    intro t h h0
    apply (mul_eq_zero.mp (show (t-u)*(e + f*(t+u) - g*(t^2+t*u+u^2)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr h.ne')
    unfold cubic at h0 hu
    linarith only [h0,hu]
  have hv' := ht v huv hv
  have hw' := ht w (huv.trans hvw) hw
  have hf : f = g*(u+v+w) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w-v)*(f-g*(u+v+w)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hvw.ne')
    linarith only [hv',hw']
  refine ⟨hf, fun x => ?_⟩
  have he : e = g*(v^2+v*u+u^2)-f*(v+u) := by linarith only [hv']
  unfold cubic at hu ⊢
  have hd : d = g*u^3-e*u-f*u^2 := by linarith only [hu]
  rw [hd,he,hf]
  ring
end Trimodal

/-! ## Rolle interlacing and critical-value tests -/

namespace Trimodal

def Three (f : ℝ → ℝ) : Prop :=
  ∃ r t v, 0 < r ∧ r < t ∧ t < v ∧ f r = 0 ∧ f t = 0 ∧ f v = 0

def Test (a A B : ℝ) : Prop :=
  0 < A+B-1 ∧ ∃ u v, 0 < u ∧ u < v ∧ F a A B u < 0 ∧ 0 < F a A B v

def Critical (a A B : ℝ) : Prop :=
  ∃ i j k, 0 < i ∧ i < j ∧ j < k ∧ P a A B (z a i) = 0 ∧
    P a A B (z a j) = 0 ∧ P a A B (z a k) = 0 ∧
    F a A B j < 0 ∧ 0 < F a A B k

variable {a A B r t v i j k x : ℝ}

theorem rolle_step (a A B : ℝ) (hrt : r < t) (hr : F a A B r = 0)
    (ht : F a A B t = 0) : ∃ i, r < i ∧ i < t ∧ P a A B (z a i) = 0 := by
  obtain ⟨i,hi,h⟩ := exists_hasDerivAt_eq_zero hrt (F_cont a A B).continuousOn
    (hr.trans ht.symm) (fun u _ => F_der a A B u)
  exact ⟨i,hi.1,hi.2,(mul_eq_zero.mp h).resolve_left (denom i a).ne'⟩

structure Turns (a A B i j k : ℝ) : Prop where
  hi : 0 < i
  ij : i < j
  jk : j < k
  pi : P a A B (z a i) = 0
  pj : P a A B (z a j) = 0
  pk : P a A B (z a k) = 0

theorem interlace (a A B : ℝ) (hr : 0 < r) (hrt : r < t) (htv : t < v)
    (fr : F a A B r = 0) (ft : F a A B t = 0) (fv : F a A B v = 0) :
    ∃ i j k, Turns a A B i j k ∧ i < r ∧ r < j ∧ j < t ∧ t < k ∧ k < v := by
  obtain ⟨i,hi,hir,pi⟩ := rolle_step a A B hr (F_zero ..) fr
  obtain ⟨j,hrj,hjt,pj⟩ := rolle_step a A B hrt fr ft
  obtain ⟨k,htk,hkv,pk⟩ := rolle_step a A B htv ft fv
  exact ⟨i,j,k,⟨hi,hir.trans hrj,hjt.trans htk,pi,pj,pk⟩,hir,hrj,hjt,htk,hkv⟩

theorem Turns.factor (H : Turns a A B i j k) :
    quad a B = lead a B * (z a i + z a j + z a k) ∧
    ∀ u, P a A B u = lead a B * (z a i-u)*(z a j-u)*(z a k-u) :=
  cubic_factor (z_mono a H.hi.le H.ij) (z_mono a (H.hi.trans H.ij).le H.jk)
    H.pi H.pj H.pk

theorem Turns.threshold (H : Turns a A B i j k) (ha : 0 < a) (hB : 0 < B) :
    3/5 < s a := by
  have hq : 0 < quad a B := by
    rw [H.factor.1]
    exact mul_pos (lead_pos ha hB) (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (z_pos a H.hi) (z_nonneg a j)) (z_nonneg a k))
  have := pos_of_mul_pos_right hq (mul_nonneg hB.le (sp ha).le)
  linarith

theorem Turns.start (H : Turns a A B i j k) (ha : 0 < a) (hB : 0 < B) :
    0 < A+B-1 := by
  have h : 0 < P a A B 0 := by
    rw [H.factor.2]
    simp only [sub_zero]
    exact mul_pos (mul_pos (mul_pos (lead_pos ha hB) (z_pos a H.hi))
      (z_pos a (H.hi.trans H.ij))) (z_pos a ((H.hi.trans H.ij).trans H.jk))
  simpa [P,cubic] using h

theorem Turns.down (H : Turns a A B i j k) (ha : 0 < a) (hB : 0 < B)
    (hix : i < x) (hxj : x < j) : D a A B x < 0 := by
  apply mul_neg_of_pos_of_neg (denom x a)
  rw [H.factor.2]
  have hx := (H.hi.trans hix).le
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (lead_pos ha hB) (sub_neg.mpr (z_mono a H.hi.le hix)))
    (sub_pos.mpr (z_mono a hx hxj))) (sub_pos.mpr (z_mono a hx (hxj.trans H.jk)))

theorem Turns.up (H : Turns a A B i j k) (ha : 0 < a) (hB : 0 < B)
    (hjx : j < x) (hxk : x < k) : 0 < D a A B x := by
  apply mul_pos (denom x a)
  rw [H.factor.2]
  have hj := H.hi.trans H.ij
  exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (lead_pos ha hB)
    (sub_neg.mpr (z_mono a H.hi.le (H.ij.trans hjx))))
    (sub_neg.mpr (z_mono a hj.le hjx))) (sub_pos.mpr (z_mono a (hj.trans hjx).le hxk))

theorem Turns.last (H : Turns a A B i j k) (ha : 0 < a) (hB : 0 < B)
    (hkx : k < x) : D a A B x < 0 := by
  apply mul_neg_of_pos_of_neg (denom x a)
  rw [H.factor.2]
  have hj := H.hi.trans H.ij
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (lead_pos ha hB)
    (sub_neg.mpr (z_mono a H.hi.le (H.ij.trans (H.jk.trans hkx)))))
    (sub_neg.mpr (z_mono a hj.le (H.jk.trans hkx))))
    (sub_neg.mpr (z_mono a (hj.trans H.jk).le hkx))

theorem decrease (hrt : r < t) (h : ∀ x, r < x → x < t → D a A B x < 0) :
    F a A B t < F a A B r := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hrt
    (F_cont a A B).continuousOn (fun u _ => F_der a A B u)
  have h1 := h x hx.1 hx.2
  rw [he, div_lt_iff₀ (sub_pos.mpr hrt), zero_mul] at h1
  exact sub_neg.mp h1

theorem increase (hrt : r < t) (h : ∀ x, r < x → x < t → 0 < D a A B x) :
    F a A B r < F a A B t := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hrt
    (F_cont a A B).continuousOn (fun u _ => F_der a A B u)
  have h1 := h x hx.1 hx.2
  rw [he, lt_div_iff₀ (sub_pos.mpr hrt), zero_mul] at h1
  exact sub_pos.mp h1

theorem three_critical (ha : 0 < a) (hB : 0 < B) (h : Three (F a A B)) :
    Critical a A B := by
  obtain ⟨r,t,v,hr,hrt,htv,fr,ft,fv⟩ := h
  obtain ⟨i,j,k,H,hir,hrj,hjt,htk,_⟩ := interlace a A B hr hrt htv fr ft fv
  refine ⟨i,j,k,H.hi,H.ij,H.jk,H.pi,H.pj,H.pk,?_,?_⟩
  · exact (decrease hrj fun _ h1 h2 => H.down ha hB (hir.trans h1) h2).trans_eq fr
  · exact ft.symm.trans_lt (increase htk fun _ h1 h2 =>
      H.up ha hB (hjt.trans h1) h2)

theorem critical_test (ha : 0 < a) (hB : 0 < B) (h : Critical a A B) :
    Test a A B := by
  obtain ⟨i,j,k,hi,ij,jk,pi,pj,pk,hj,hk⟩ := h
  have H : Turns a A B i j k := ⟨hi,ij,jk,pi,pj,pk⟩
  exact ⟨H.start ha hB,j,k,hi.trans ij,jk,hj,hk⟩

theorem no_four (ha : 0 < a) (hB : 0 < B) (hr : 0 < r) (hrt : r < t)
    (htv : t < v) (hvx : v < x) (fr : F a A B r = 0) (ft : F a A B t = 0)
    (fv : F a A B v = 0) (fx : F a A B x = 0) : False := by
  obtain ⟨i,j,k,H,_,_,_,_,hkv⟩ := interlace a A B hr hrt htv fr ft fv
  have h := decrease hvx (fun _ h1 _ => H.last ha hB (hkv.trans h1))
  rw [fx,fv] at h
  exact lt_irrefl _ h

theorem three_slopes (ha : 0 < a) (hB : 0 < B) (hr : 0 < r) (hrt : r < t)
    (htv : t < v) (fr : F a A B r = 0) (ft : F a A B t = 0)
    (fv : F a A B v = 0) :
    0 < D a A B 0 ∧ D a A B r < 0 ∧ 0 < D a A B t ∧ D a A B v < 0 := by
  obtain ⟨i,j,k,H,hir,hrj,hjt,htk,hkv⟩ := interlace a A B hr hrt htv fr ft fv
  exact ⟨by simpa [D,z_zero,P,cubic] using H.start ha hB, H.down ha hB hir hrj,
    H.up ha hB hjt htk,H.last ha hB hkv⟩

end Trimodal

/-! ## Perturbation, counting and the original equation -/

namespace Trimodal

theorem interval_around {p : ℝ → Prop} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ l r, l < x ∧ x < r ∧ Ioo l r ⊆ {y | p y} := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (show {y | p y} ∈ 𝓝 x from h)
  refine ⟨x-ε,x+ε,by linarith,by linarith,?_⟩
  intro y hy
  apply hb
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

variable {a A B u v : ℝ}

theorem right_interval {f : ℝ → ℝ} (hc : Continuous f) (hp : 0 < f 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < x → x < b → 0 < f x := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 0 < f x :=
    continuousAt_const.eventually_lt hc.continuousAt hp
  obtain ⟨l,b,hl,hb,h⟩ := interval_around he
  exact ⟨b,hb,fun _ hx hxb => h ⟨hl.trans hx,hxb⟩⟩

theorem small_pos (a : ℝ) (h : 0 < A+B-1) (hu : 0 < u) :
    ∃ x, 0 < x ∧ x < u ∧ 0 < F a A B x := by
  have hc : Continuous (fun x => P a A B (z a x)) := by
    have hz := z_cont a
    unfold P cubic
    fun_prop
  have hp : 0 < P a A B (z a 0) := by simpa [z_zero,P,cubic] using h
  obtain ⟨b,hb,hh⟩ := right_interval hc hp
  obtain ⟨x,hx,hxm⟩ := exists_between (lt_min hu hb)
  obtain ⟨hxu,hxb⟩ := lt_min_iff.mp hxm
  have hi := increase (a:=a) (A:=A) (B:=B) hx (fun y hy hyx =>
    mul_pos (denom y a) (hh y hy (hyx.trans hxb)))
  exact ⟨x,hx,hxu,by simpa using hi⟩

theorem test_three (hA : 0 < A) (hB : 0 < B) (h : Test a A B) : Three (F a A B) := by
  obtain ⟨h,u,v,hu,huv,fu,fv⟩ := h
  obtain ⟨x,hx,hxu,fx⟩ := small_pos a h hu
  obtain ⟨w,hvw,fw⟩ := F_tail a hA hB v
  have hc := F_cont a A B
  obtain ⟨r,hr,fr⟩ := intermediate_value_Ioo' hxu.le hc.continuousOn (show (0:ℝ) ∈
    Ioo (F a A B u) (F a A B x) from ⟨fu,fx⟩)
  obtain ⟨t,ht,ft⟩ := intermediate_value_Ioo huv.le hc.continuousOn (show (0:ℝ) ∈
    Ioo (F a A B u) (F a A B v) from ⟨fu,fv⟩)
  obtain ⟨p,hp,fp⟩ := intermediate_value_Ioo' hvw.le hc.continuousOn (show (0:ℝ) ∈
    Ioo (F a A B w) (F a A B v) from ⟨fw,fv⟩)
  exact ⟨r,t,p,hx.trans hr.1,hr.2.trans ht.1,ht.2.trans hp.1,fr,ft,fp⟩

theorem base_pos (hs : 3/5 < s a) (hB : 0 < B) (hb : 3*s a*B = 1) :
    ∃ v, 0 < v ∧ 0 < F a (1-B) B v := by
  have hq : 0 < quad a B := mul_pos (mul_pos hB (by linarith)) (by linarith)
  have hl : lin a (1-B) B = 0 := by unfold lin; linarith
  have hc : Continuous (fun x => quad a B - lead a B * z a x) :=
    continuous_const.sub (continuous_const.mul (z_cont a))
  obtain ⟨v,hv,hh⟩ := right_interval hc (by simpa [z_zero] using hq)
  refine ⟨v,hv,?_⟩
  rw [← F_zero a (1-B) B]
  apply increase hv
  intro x hx hxv
  apply mul_pos (denom x a)
  have he : P a (1-B) B (z a x) = z a x ^ 2 * (quad a B - lead a B * z a x) := by
    unfold P cubic
    rw [hl]
    ring
  rw [he]
  exact mul_pos (pow_pos (z_pos a hx) 2) (hh x hx hxv)

theorem dip (h : 3*s a*B < 1) (hv : 0 < v) :
    ∃ u, 0 < u ∧ u < v ∧ F a (1-B) B u < 0 := by
  have hl : 0 < -lin a (1-B) B := by unfold lin; linarith
  have hc : Continuous (fun x => -lin a (1-B) B - quad a B * z a x + lead a B * z a x ^ 2) :=
    (continuous_const.sub (continuous_const.mul (z_cont a))).add
      (continuous_const.mul ((z_cont a).pow 2))
  obtain ⟨b,hb,hh⟩ := right_interval hc (by simpa [z_zero] using hl)
  obtain ⟨u,hu,hum⟩ := exists_between (lt_min hv hb)
  obtain ⟨huv,hub⟩ := lt_min_iff.mp hum
  refine ⟨u,hu,huv,?_⟩
  rw [← F_zero a (1-B) B]
  apply decrease hu
  intro x hx hxu
  apply mul_neg_of_pos_of_neg (denom x a)
  have he : P a (1-B) B (z a x) = -(z a x) *
      (-lin a (1-B) B - quad a B * z a x + lead a B * z a x ^ 2) := by
    unfold P cubic
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (z_pos a hx)) (hh x hx (hxu.trans hub))

theorem realize (hs : 3/5 < s a) : ∃ A B, 0 < A ∧ 0 < B ∧ Test a A B := by
  let C := 1 / (3*s a)
  have h3 : 1 < 3*s a := by linarith
  have hC : 0 < C := one_div_pos.mpr (by linarith)
  have hCl : C < 1 := (div_lt_iff₀ (by linarith : 0 < 3*s a)).mpr (by linarith)
  have hCe : 3*s a*C = 1 := mul_one_div_cancel (by linarith)
  obtain ⟨v,hv,hfv⟩ := base_pos hs hC hCe
  have hc : Continuous (fun b => F a (1-b) b v) := by unfold F; fun_prop
  have he : ∀ᶠ b in 𝓝 C, 0 < F a (1-b) b v :=
    continuousAt_const.eventually_lt hc.continuousAt hfv
  obtain ⟨l,r,hl,hr,h⟩ := interval_around he
  obtain ⟨B,hb,hBC⟩ := exists_between (max_lt hl hC)
  obtain ⟨hlB,hB⟩ := max_lt_iff.mp hb
  have hf : 0 < F a (1-B) B v := h ⟨hlB,hBC.trans hr⟩
  have hsmall := (mul_lt_mul_of_pos_left hBC (by linarith : 0 < 3*s a)).trans_eq hCe
  obtain ⟨u,hu,huv,hfu⟩ := dip hsmall hv
  have hc' : Continuous (fun A => F a A B u) := by unfold F; fun_prop
  have he' : ∀ᶠ A in 𝓝 (1-B), F a A B u < 0 :=
    hc'.continuousAt.eventually_lt continuousAt_const hfu
  obtain ⟨p,q,hp,hq,h'⟩ := interval_around he'
  obtain ⟨A,hA,hAq⟩ := exists_between hq
  refine ⟨A,B,by linarith,hB,by linarith,u,v,hu,huv,h' ⟨hp.trans hA,hAq⟩,?_⟩
  unfold F at hf ⊢
  linarith only [hf, mul_lt_mul_of_pos_right hA (tanh_positive hv)]

theorem fixed_shift_iff (ha : 0 < a) :
    (∃ A B, 0 < A ∧ 0 < B ∧ Three (F a A B)) ↔ 3/5 < s a := by
  constructor
  · rintro ⟨A,B,_,hB,h⟩
    obtain ⟨i,j,k,hi,ij,jk,pi,pj,pk,_,_⟩ := three_critical ha hB h
    exact Turns.threshold (show Turns a A B i j k from ⟨hi,ij,jk,pi,pj,pk⟩) ha hB
  · intro hs
    obtain ⟨A,B,hA,hB,h⟩ := realize hs
    exact ⟨A,B,hA,hB,test_three hA hB h⟩
end Trimodal

namespace Trimodal

/-! ### Odd functions and finite cardinalities -/

def posRoots (f : ℝ → ℝ) := {x : ℝ | 0 < x ∧ f x = 0}
def roots (f : ℝ → ℝ) := {x : ℝ | f x = 0}

theorem card_odd {f : ℝ → ℝ} (h0 : f 0 = 0) (hn : ∀ x, f (-x) = - f x)
    (hf : (posRoots f).Finite) :
    (roots f).Finite ∧ (roots f).ncard = 1 + 2 * (posRoots f).ncard := by
  let U := posRoots f
  let V := (fun x : ℝ => -x) '' U
  have hv : V.Finite := hf.image _
  have he : roots f = insert 0 (U ∪ V) := by
    ext x
    change f x = 0 ↔ x = 0 ∨ (0 < x ∧ f x = 0) ∨ ∃ y, (0 < y ∧ f y = 0) ∧ -y = x
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h|h|h
      · exact Or.inr (Or.inr ⟨-x,⟨neg_pos.mpr h,by rw [hn,hx,neg_zero]⟩,neg_neg x⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h,hx⟩)
    · rintro (rfl|⟨_,h⟩|⟨y,⟨_,hy⟩,rfl⟩)
      · exact h0
      · exact h
      · rw [hn,hy,neg_zero]
  have hd : Disjoint U V := by
    refine disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,rfl⟩
    exact lt_asymm (neg_neg_of_pos hy.1) hx.1
  have hz : (0:ℝ) ∉ U ∪ V := by
    rintro (h|⟨y,hy,h⟩)
    · exact lt_irrefl _ h.1
    · exact (neg_neg_of_pos hy.1).ne h
  have hi : Function.Injective (fun x : ℝ => -x) := neg_injective
  rw [he]
  refine ⟨(hf.union hv).insert _,?_⟩
  rw [ncard_insert_of_not_mem hz (hf.union hv), ncard_union_eq hd hf hv,
    show V.ncard = U.ncard from ncard_image_of_injective U hi]
  change (U.ncard + U.ncard) + 1 = 1 + 2*U.ncard
  omega

theorem ordered_four {f : ℝ → ℝ} {S : Set ℝ} (h : S ⊆ posRoots f) (hf : S.Finite)
    (hs : S.ncard = 4) :
    ∃ r t v x, 0 < r ∧ r < t ∧ t < v ∧ v < x ∧ f r = 0 ∧ f t = 0 ∧ f v = 0 ∧ f x = 0 := by
  let e := hf.toFinset.orderEmbOfFin (show hf.toFinset.card = 4 by rw [← ncard_eq_toFinset_card _ hf]; exact hs)
  have he : ∀ i, e i ∈ posRoots f := by
    intro i
    apply h
    exact hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)
  exact ⟨e 0,e 1,e 2,e 3,(he 0).1,e.strictMono (by decide : (0:Fin 4) < 1),
    e.strictMono (by decide : (1:Fin 4) < 2),e.strictMono (by decide : (2:Fin 4) < 3),
    (he 0).2,(he 1).2,(he 2).2,(he 3).2⟩

def NoFour (f : ℝ → ℝ) : Prop :=
  ∀ {r t v x}, 0 < r → r < t → t < v → v < x →
    f r = 0 → f t = 0 → f v = 0 → f x = 0 → False

theorem pos_bound {f : ℝ → ℝ} (H : NoFour f) :
    (posRoots f).Finite ∧ (posRoots f).ncard ≤ 3 := by
  have h4 : ∀ S : Set ℝ, S ⊆ posRoots f → S.ncard = 4 → False := by
    intro S hs h
    obtain ⟨_,_,_,_,hr,ht,hv,hx,fr,ft,fv,fx⟩ :=
      ordered_four hs (finite_of_ncard_ne_zero (by omega)) h
    exact H hr ht hv hx fr ft fv fx
  have hf : (posRoots f).Finite := by
    by_contra hi
    obtain ⟨S,hs,_,h⟩ := Set.Infinite.exists_subset_ncard_eq hi 4
    exact h4 S hs h
  refine ⟨hf,?_⟩
  by_contra! h
  rw [ncard_eq_toFinset_card _ hf] at h
  let e := hf.toFinset.orderEmbOfFin (rfl : hf.toFinset.card = hf.toFinset.card)
  let a : Fin hf.toFinset.card := ⟨0,by omega⟩
  let b : Fin hf.toFinset.card := ⟨1,by omega⟩
  let c : Fin hf.toFinset.card := ⟨2,by omega⟩
  let d : Fin hf.toFinset.card := ⟨3,by omega⟩
  have he : ∀ i, e i ∈ posRoots f := fun i =>
    hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ i)
  exact H (he a).1 (e.strictMono (show a < b from Nat.zero_lt_succ _))
    (e.strictMono (show b < c from Nat.lt_succ_self 1))
    (e.strictMono (show c < d from Nat.lt_succ_self 2))
    (he a).2 (he b).2 (he c).2 (he d).2

theorem three_card {f : ℝ → ℝ} (H : NoFour f) :
    (posRoots f).ncard = 3 ↔ Three f := by
  obtain ⟨hf,hc⟩ := pos_bound H
  constructor
  · intro h
    let e := hf.toFinset.orderEmbOfFin (show hf.toFinset.card = 3 by rw [← ncard_eq_toFinset_card _ hf]; exact h)
    have he : ∀ i, e i ∈ posRoots f := by
      intro i
      exact hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)
    exact ⟨e 0,e 1,e 2,(he 0).1,e.strictMono (by decide : (0:Fin 3) < 1),
      e.strictMono (by decide : (1:Fin 3) < 2),(he 0).2,(he 1).2,(he 2).2⟩
  · rintro ⟨r,t,v,hr,hrt,htv,fr,ft,fv⟩
    have h : ({r,t,v} : Set ℝ) ⊆ posRoots f := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨⟨hr,fr⟩,⟨hr.trans hrt,ft⟩,⟨(hr.trans hrt).trans htv,fv⟩⟩
    have h' : ({r,t,v} : Set ℝ).ncard = 3 :=
      ncard_eq_three.mpr ⟨r,t,v,hrt.ne,(hrt.trans htv).ne,htv.ne,rfl⟩
    exact le_antisymm hc (h' ▸ ncard_le_ncard h hf)
end Trimodal

namespace Trimodal

/-! ### Original parameters -/

def T (β h q m : ℝ) := q * tanh (β*m) +
  (1-q) * (tanh (β*(m+h)) + tanh (β*(m-h))) / 2

def R (β h q m : ℝ) := T β h q m - m
def W (β h q : ℝ) := β*(1-q)*(1-s (β*h))
def solutions (β h q : ℝ) := {m : ℝ | m = T β h q m}

structure Valid (β h q : ℝ) : Prop where
  beta : 0 < β
  field : 0 < h
  mass : 0 < q
  small : q < 1

variable {β h q m r t v : ℝ}

theorem Valid.shift (p : Valid β h q) : 0 < β*h := mul_pos p.beta p.field
theorem Valid.central (p : Valid β h q) : 0 < β*q := mul_pos p.beta p.mass
theorem Valid.side (p : Valid β h q) : 0 < W β h q :=
  mul_pos (mul_pos p.beta (sub_pos.mpr p.small)) (sl _)

theorem scale (β h q m : ℝ) :
    F (β*h) (β*q) (W β h q) (β*m) = β * R β h q m := by
  unfold F W R T
  rw [mul_add β m h, mul_sub β m h]
  field_simp [(sl (β*h)).ne']
  ring

theorem scaled_root (hb : 0 < β) :
    F (β*h) (β*q) (W β h q) (β*m) = 0 ↔ R β h q m = 0 := by
  rw [scale, mul_eq_zero, or_iff_right hb.ne']

theorem symm_R (p : Valid β h q) (x : ℝ) : R β h q (-x) = - R β h q x := by
  apply mul_left_cancel₀ p.beta.ne'
  rw [← scale,mul_neg β x,F_neg,scale,mul_neg]

theorem zero_R (p : Valid β h q) : R β h q 0 = 0 := by
  rw [← scaled_root p.beta,mul_zero,F_zero]

theorem no_four_R (p : Valid β h q) : NoFour (R β h q) := by
  intro r t v x hr hrt htv hvx fr ft fv fx
  exact no_four p.shift p.side (mul_pos p.beta hr) (mul_lt_mul_of_pos_left hrt p.beta)
    (mul_lt_mul_of_pos_left htv p.beta) (mul_lt_mul_of_pos_left hvx p.beta)
    ((scaled_root p.beta).mpr fr) ((scaled_root p.beta).mpr ft)
    ((scaled_root p.beta).mpr fv) ((scaled_root p.beta).mpr fx)

theorem three_scale (p : Valid β h q) :
    Three (R β h q) ↔ Three (F (β*h) (β*q) (W β h q)) := by
  constructor
  · rintro ⟨r,t,v,hr,hrt,htv,fr,ft,fv⟩
    exact ⟨_,_,_,mul_pos p.beta hr,mul_lt_mul_of_pos_left hrt p.beta,
      mul_lt_mul_of_pos_left htv p.beta,(scaled_root p.beta).mpr fr,
      (scaled_root p.beta).mpr ft,(scaled_root p.beta).mpr fv⟩
  · rintro ⟨r,t,v,hr,hrt,htv,fr,ft,fv⟩
    refine ⟨r/β,t/β,v/β,div_pos hr p.beta,div_lt_div_of_pos_right hrt p.beta,
      div_lt_div_of_pos_right htv p.beta,?_,?_,?_⟩
    all_goals rw [← scaled_root p.beta,mul_div_cancel₀ _ p.beta.ne']
    all_goals assumption

theorem solutions_eq (β h q : ℝ) : solutions β h q = roots (R β h q) := by
  ext x
  exact eq_comm.trans sub_eq_zero.symm

theorem bound (p : Valid β h q) : (solutions β h q).Finite ∧ (solutions β h q).ncard ≤ 7 ∧
    ((solutions β h q).ncard = 7 ↔ Three (R β h q)) := by
  obtain ⟨hf,hc⟩ := pos_bound (no_four_R p)
  obtain ⟨hf',he⟩ := card_odd (zero_R p) (symm_R p) hf
  rw [solutions_eq,he,← three_card (no_four_R p)]
  exact ⟨hf',by omega,by omega⟩

theorem seven_test (p : Valid β h q) :
    (solutions β h q).ncard = 7 ↔ Test (β*h) (β*q) (W β h q) := by
  rw [(bound p).2.2, three_scale p]
  exact ⟨fun h => critical_test p.shift p.side (three_critical p.shift p.side h),
    test_three p.central p.side⟩

theorem seven_critical (p : Valid β h q) :
    (solutions β h q).ncard = 7 ↔ Critical (β*h) (β*q) (W β h q) := by
  rw [(bound p).2.2, three_scale p]
  exact ⟨three_critical p.shift p.side,fun h => test_three p.central p.side
    (critical_test p.shift p.side h)⟩

theorem projection {a : ℝ} (ha : 0 < a) :
    (∃ β h q, Valid β h q ∧ β*h = a ∧ (solutions β h q).ncard = 7) ↔
    3/5 < tanh a ^ 2 := by
  change _ ↔ 3/5 < s a
  rw [← fixed_shift_iff ha]
  constructor
  · rintro ⟨β,h,q,p,rfl,h7⟩
    exact ⟨_,_,p.central,p.side,(three_scale p).mp ((bound p).2.2.mp h7)⟩
  · rintro ⟨A,B,hA,hB,h3⟩
    let b := A+B/(1-s a)
    have hab : A < b := lt_add_of_pos_right _ (div_pos hB (sl a))
    have hb := hA.trans hab
    have p : Valid b (a/b) (A/b) :=
      ⟨hb,div_pos ha hb,div_pos hA hb,(div_lt_one hb).mpr hab⟩
    have he := mul_div_cancel₀ a hb.ne'
    have hw : W b (a/b) (A/b) = B := by
      unfold W
      rw [he,mul_sub b 1 (A/b),mul_one,mul_div_cancel₀ _ hb.ne']
      change (A+B/(1-s a)-A)*(1-s a) = B
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (sl a).ne']
    refine ⟨b,a/b,A/b,p,he,(bound p).2.2.mpr ((three_scale p).mpr ?_)⟩
    rw [he,mul_div_cancel₀ _ hb.ne',hw]
    exact h3

theorem exists_seven : ∃ β h q, Valid β h q ∧ (solutions β h q).ncard = 7 := by
  have he : 3 < exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)]
  have h : 4/5 < tanh 2 := by
    rw [tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (by norm_num) (cosh_pos 2),
      sinh_eq,cosh_eq,exp_neg]
    have hp := exp_pos 2
    field_simp
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  obtain ⟨β,h,q,p,_,h7⟩ := (projection (by norm_num : (0:ℝ) < 2)).mpr (by nlinarith)
  exact ⟨β,h,q,p,h7⟩

abbrev Param := ℝ × ℝ × ℝ
def region := {p : Param | Valid p.1 p.2.1 p.2.2 ∧ (solutions p.1 p.2.1 p.2.2).ncard = 7}

attribute [local fun_prop] tanh_cont

theorem open_seven : IsOpen region := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨β,h,q⟩ ⟨p,h7⟩
  obtain ⟨hs,u,v,hu,huv,fu,fv⟩ := (seven_test p).mp h7
  let x : Param := (β,h,q)
  let f := fun (y : Param) => y.1*y.2.2 + W y.1 y.2.1 y.2.2 - 1
  let g := fun (t : ℝ) (y : Param) => F (y.1*y.2.1) (y.1*y.2.2) (W y.1 y.2.1 y.2.2) t
  have cf : Continuous f := by unfold f W s; fun_prop
  have cg (t : ℝ) : Continuous (g t) := by
    unfold g F W
    have cs : Continuous s := tanh_cont.pow 2
    fun_prop (disch := intro y; exact (mul_pos (by norm_num) (sl _)).ne')
  have cb : Continuous (fun y : Param => y.1) := continuous_fst
  have ch : Continuous (fun y : Param => y.2.1) := by fun_prop
  have cq : Continuous (fun y : Param => y.2.2) := by fun_prop
  have eb : ∀ᶠ y in 𝓝 x, 0 < y.1 := continuousAt_const.eventually_lt cb.continuousAt p.beta
  have eh : ∀ᶠ y in 𝓝 x, 0 < y.2.1 := continuousAt_const.eventually_lt ch.continuousAt p.field
  have eq : ∀ᶠ y in 𝓝 x, 0 < y.2.2 := continuousAt_const.eventually_lt cq.continuousAt p.mass
  have el : ∀ᶠ y in 𝓝 x, y.2.2 < 1 := cq.continuousAt.eventually_lt continuousAt_const p.small
  have es : ∀ᶠ y in 𝓝 x, 0 < f y := continuousAt_const.eventually_lt cf.continuousAt hs
  have eu : ∀ᶠ y in 𝓝 x, g u y < 0 := (cg u).continuousAt.eventually_lt continuousAt_const fu
  have ev : ∀ᶠ y in 𝓝 x, 0 < g v y := continuousAt_const.eventually_lt (cg v).continuousAt fv
  change ∀ᶠ y in 𝓝 x, y ∈ region
  filter_upwards [eb,eh,eq,el,es,eu,ev] with y hb hh hq hl h0 h1 h2
  have py : Valid y.1 y.2.1 y.2.2 := ⟨hb,hh,hq,hl⟩
  exact ⟨py,(seven_test py).mpr ⟨h0,u,v,hu,huv,h1,h2⟩⟩

end Trimodal

namespace Trimodal

/-! ### Directional signs at multiple roots -/

/-- The first nonzero Taylor coefficient, with a final fallback. -/
def first (u v w y : ℝ) : ℝ :=
  if u = 0 then (if v = 0 then (if w = 0 then y else w) else v) else u

theorem first_ne (u v w : ℝ) {y : ℝ} (hy : y ≠ 0) : first u v w y ≠ 0 := by
  unfold first
  split_ifs <;> assumption

theorem first_sign (u v w : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, 0 < t → t < b →
      0 < first u v w y * (u + v*t + w*t^2 + y*t^3) := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v
      by_cases hw : w = 0
      · subst w
        refine ⟨1,one_pos,fun t ht _ => ?_⟩
        simp only [first,if_true,zero_mul,zero_add,← mul_assoc]
        exact mul_pos (mul_self_pos.mpr hy) (pow_pos ht 3)
      · obtain ⟨b,hb,hh⟩ := right_interval (f:=fun t => w*(w+y*t))
          (by fun_prop) (by simpa using mul_self_pos.mpr hw)
        refine ⟨b,hb,fun t ht htb => ?_⟩
        simp only [first,if_true,if_neg hw]
        convert mul_pos (hh t ht htb) (pow_pos ht 2) using 1
        ring
    · obtain ⟨b,hb,hh⟩ := right_interval (f:=fun t => v*(v+w*t+y*t^2))
        (by fun_prop) (by simpa using mul_self_pos.mpr hv)
      refine ⟨b,hb,fun t ht htb => ?_⟩
      simp only [first,if_true,if_neg hv]
      convert mul_pos (hh t ht htb) ht using 1
      ring
  · simp only [first,if_neg hu]
    apply right_interval (f:=fun t => u*(u+v*t+w*t^2+y*t^3)) (by fun_prop)
    simpa using mul_self_pos.mpr hu

def orient (r d : ℝ) : ℝ := if 0 ≤ r*d then 1 else -1

def c1 (a A B z₀ δ : ℝ) :=
  δ*(lin a A B + 2*quad a B*z₀ - 3*lead a B*z₀^2)
def c2 (a B z₀ δ : ℝ) := δ^2*(quad a B - 3*lead a B*z₀)
def c3 (a B δ : ℝ) := -(δ^3)*lead a B

def code (a A B z₀ δ : ℝ) :=
  first (P a A B z₀) (c1 a A B z₀ δ) (c2 a B z₀ δ) (c3 a B δ)

theorem code_sign {a B δ : ℝ} (ha : 0 < a) (hB : 0 < B) (hd : δ ≠ 0) (A z₀ : ℝ) :
    code a A B z₀ δ ≠ 0 ∧ ∃ b : ℝ, 0 < b ∧ ∀ t, 0 < t → t < b →
      0 < code a A B z₀ δ * P a A B (z₀+δ*t) := by
  have h3 : c3 a B δ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hd)) (lead_pos ha hB).ne'
  obtain ⟨b,hb,hh⟩ := first_sign (P a A B z₀) (c1 a A B z₀ δ) (c2 a B z₀ δ) h3
  refine ⟨first_ne _ _ _ h3,b,hb,fun t ht htb => ?_⟩
  have he : P a A B (z₀+δ*t) = P a A B z₀ + c1 a A B z₀ δ * t +
      c2 a B z₀ δ*t^2 + c3 a B δ*t^3 := by
    unfold c1 c2 c3 P cubic
    ring
  rw [he]
  exact hh t ht htb

def Dir (d : ℝ) : Prop := d = 1 ∨ d = -1

theorem Dir.sq {d : ℝ} (hd : Dir d) : d*d = 1 := by
  rcases hd with rfl|rfl <;> norm_num

theorem Dir.nz {d : ℝ} (hd : Dir d) : d ≠ 0 := by
  rcases hd with rfl|rfl <;> norm_num

theorem orient_dir (r d : ℝ) : Dir (orient r d) := by
  unfold orient Dir
  split <;> simp

theorem z_abs (a x : ℝ) : z a |x| = z a x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp [z,tanh_neg]

theorem z_square (a : ℝ) {x y : ℝ} (h : x^2 < y^2) : z a x < z a y := by
  rw [← z_abs a x, ← z_abs a y]
  exact z_mono a (abs_nonneg _) (sq_lt_sq.mp h)

theorem orient_pos {β d : ℝ} (hb : 0 < β) (hd : Dir d) (a r : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, 0 < t → t < b →
      0 < orient r d * (z a (β*(r+d*t)) - z a (β*r)) := by
  have he (t : ℝ) : (β*(r+d*t))^2 - (β*r)^2 = β^2*t*(2*r*d+t) := by
    have hd2 : d^2 = 1 := by rw [sq,hd.sq]
    ring_nf
    rw [hd2]
    ring
  unfold orient
  split
  next h =>
    refine ⟨1,one_pos,fun t ht _ => ?_⟩
    rw [one_mul]
    apply sub_pos.mpr
    apply z_square
    apply sub_pos.mp
    rw [he]
    exact mul_pos (by positivity) (by linarith)
  next h =>
    refine ⟨-(2*r*d),by linarith,fun t ht htb => ?_⟩
    rw [neg_one_mul,neg_pos]
    apply sub_neg.mpr
    apply z_square
    apply sub_neg.mp
    rw [he]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

def mark (β h q r d : ℝ) := code (β*h) (β*q) (W β h q) (z (β*h) (β*r)) (orient r d)
def slopeR (β h q m : ℝ) := D (β*h) (β*q) (W β h q) (β*m)

theorem local_sign {β h q d : ℝ} (p : Valid β h q) (hd : Dir d) (r : ℝ) :
    mark β h q r d ≠ 0 ∧ ∃ b : ℝ, 0 < b ∧ ∀ t, 0 < t → t < b →
      0 < mark β h q r d * slopeR β h q (r+d*t) := by
  let a := β*h
  let δ := orient r d
  let z₀ := z a (β*r)
  let f := fun t => δ*(z a (β*(r+d*t))-z₀)
  have hδ := orient_dir r d
  obtain ⟨hne,u,hu,hc⟩ := code_sign p.shift p.side hδ.nz (β*q) z₀
  obtain ⟨v,hv,hp⟩ := orient_pos p.beta hd a r
  have cf : Continuous f :=
    continuous_const.mul (((z_cont a).comp (show Continuous (fun t => β*(r+d*t)) by
      fun_prop)).sub continuous_const)
  have hf : f 0 = 0 := by simp [f,z₀]
  obtain ⟨w,hw,hl⟩ := right_interval (f:=fun t => u - f t) (continuous_const.sub cf)
    (by simpa [hf] using hu)
  refine ⟨hne,min v w,lt_min hv hw,fun t ht ht' => ?_⟩
  obtain ⟨htv,htw⟩ := lt_min_iff.mp ht'
  have hg := hc (f t) (hp t ht htv) (sub_pos.mp (hl t ht htw))
  have hh : z₀ + orient r d * f t = z a (β*(r+d*t)) := by
    change z₀ + δ * (δ*(_-z₀)) = _
    rw [← mul_assoc,show δ*δ=1 from hδ.sq,one_mul,add_sub_cancel]
  rw [hh] at hg
  unfold slopeR D
  rw [mul_left_comm]
  exact mul_pos (denom _ _) hg
end Trimodal

/-! ## Dynamics and hyperbolicity -/

namespace Trimodal

variable {g : ℝ → ℝ} {x b : ℝ}

theorem iter_lim (hc : Continuous g) {l : ℝ}
    (hl : Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 l)) : g l = l := by
  have h1 := (hc.tendsto l).comp hl
  have h2 := hl.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h1
  simpa only [Function.comp_def,Function.iterate_succ_apply'] using h2

theorem toward_zero (hc : Continuous g) (hm : StrictMono g) (hz : g 0 = 0)
    (hs : ∀ t, 0 < t → t < b → g t < t) (hx : 0 < x) (hxb : x < b) :
    Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 0) := by
  let f := fun n : ℕ => g^[n] x
  have he (n : ℕ) : f (n+1) = g (f n) := Function.iterate_succ_apply' ..
  have h0 (n : ℕ) : 0 < f n := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [he]; exact hz.symm.trans_lt (hm ih)
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact (hs x hx hxb).le
    | succ n ih =>
      exact (he (n+1)).trans_le ((hm.monotone ih).trans_eq (he n).symm)
  have hl := tendsto_atTop_ciInf ha (show BddBelow (range f) from
    ⟨0,by rintro _ ⟨n,rfl⟩; exact (h0 n).le⟩)
  have hn : 0 ≤ ⨅ i, f i := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall (fun n => (h0 n).le))
  have hb : (⨅ i, f i) < b := (ha.le_of_tendsto hl 0).trans_lt hxb
  have heq : (⨅ i, f i) = 0 := by
    by_contra h
    exact (hs _ (lt_of_le_of_ne hn (Ne.symm h)) hb).ne (iter_lim hc hl)
  rw [heq] at hl
  exact hl

theorem escape (hc : Continuous g) (hm : StrictMono g)
    (hs : ∀ t, 0 < t → t < b → t < g t) (hx : 0 < x) (hxb : x < b/2) :
    ∃ n : ℕ, b/2 ≤ g^[n] x := by
  let f := fun n : ℕ => g^[n] x
  have he (n : ℕ) : f (n+1) = g (f n) := Function.iterate_succ_apply' ..
  have ha : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (hs x hx (by linarith)).le
    | succ n ih =>
      exact (he n).trans_le ((hm.monotone ih).trans_eq (he (n+1)).symm)
  by_contra! h
  have hl := tendsto_atTop_ciSup ha (show BddAbove (range f) from
    ⟨b/2,by rintro _ ⟨n,rfl⟩; exact (h n).le⟩)
  have hu : (⨆ i, f i) ≤ b/2 := le_of_tendsto_of_tendsto hl tendsto_const_nhds
    (Eventually.of_forall (fun n => (h n).le))
  have hn : 0 < ⨆ i, f i := hx.trans_le (ha.ge_of_tendsto hl 0)
  exact (hs _ hn (by linarith)).ne (iter_lim hc hl).symm

variable {β h q r d : ℝ}
theorem T_cont (β h q : ℝ) : Continuous (T β h q) := by
  unfold T
  have ht := tanh_cont
  fun_prop

theorem T_mono (p : Valid β h q) : StrictMono (T β h q) := by
  intro x y hxy
  have h1 := mul_lt_mul_of_pos_left (tanh_mono (mul_lt_mul_of_pos_left hxy p.beta)) p.mass
  have h2 := tanh_mono (mul_lt_mul_of_pos_left (show x+h < y+h by linarith) p.beta)
  have h3 := tanh_mono (mul_lt_mul_of_pos_left (show x-h < y-h by linarith) p.beta)
  exact add_lt_add h1 (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (add_lt_add h2 h3) (sub_pos.mpr p.small)) (by norm_num))

def sideMap (g : ℝ → ℝ) (r d t : ℝ) := d*(g (r+d*t)-r)

theorem side_mono (hm : StrictMono g) (hd : Dir d) : StrictMono (sideMap g r d) := by
  intro x y hxy
  unfold sideMap
  rcases hd with rfl|rfl
  · simp only [one_mul]
    have h := hm (show r + x < r + y by linarith)
    linarith
  · simp only [neg_one_mul]
    have h := hm (show r + -y < r + -x by linarith)
    linarith

theorem side_iter (g : ℝ → ℝ) (r : ℝ) (hd : Dir d) (x : ℝ) (n : ℕ) :
    (sideMap g r d)^[n] x = d*(g^[n] (r+d*x)-r) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,add_sub_cancel_left,← mul_assoc,hd.sq,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    unfold sideMap
    rw [← mul_assoc d d,hd.sq,one_mul,add_sub_cancel]

theorem R_der (p : Valid β h q) (m : ℝ) : HasDerivAt (R β h q) (slopeR β h q m) m := by
  have h1 := (F_der (β*h) (β*q) (W β h q) (β*m)).comp m
    ((hasDerivAt_id' m).const_mul β)
  have h2 := h1.div_const β
  simpa only [Function.comp_def,scale,mul_one,mul_div_cancel_left₀ _ p.beta.ne',
    mul_div_cancel_right₀ _ p.beta.ne',slopeR] using h2

theorem side_der (p : Valid β h q) (hd : Dir d) (r t : ℝ) :
    HasDerivAt (fun u => sideMap (T β h q) r d u - u) (slopeR β h q (r+d*t)) t := by
  have h1 := ((R_der p (r+d*t)).comp t (((hasDerivAt_id' t).const_mul d).const_add r)).const_mul d
  have he : (fun u => sideMap (T β h q) r d u - u) = (fun u => d*R β h q (r+d*u)) := by
    funext u
    unfold sideMap R
    rcases hd with rfl|rfl <;> ring
  rw [he]
  simpa only [Function.comp_def,mul_one,mul_left_comm d (slopeR _ _ _ _),hd.sq] using h1

def Attracts (g : ℝ → ℝ) (r d : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < x → x < b →
    Tendsto (fun n : ℕ => g^[n] (r+d*x)) atTop (𝓝 r)
def Repels (g : ℝ → ℝ) (r d : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < x → x < b → ∃ n : ℕ, b ≤ d*(g^[n] (r+d*x)-r)

theorem classification (p : Valid β h q) (hr : r ∈ solutions β h q) (hd : Dir d) :
    (mark β h q r d < 0 ∧ Attracts (T β h q) r d) ∨
    (0 < mark β h q r d ∧ Repels (T β h q) r d) := by
  let g := sideMap (T β h q) r d
  have hc : Continuous g := by
    have ht := T_cont β h q
    unfold g sideMap
    fun_prop
  have hm : StrictMono g := side_mono (T_mono p) hd
  have hfix : T β h q r = r := Eq.symm hr
  have hz : g 0 = 0 := by simp [g,sideMap,hfix]
  obtain ⟨hne,b,hb,hb'⟩ := local_sign p hd r
  have hsign : ∀ t, 0 < t → t < b → 0 < mark β h q r d * (g t - t) := by
    intro t ht htb
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun y => g y - y)
      (fun y => slopeR β h q (r+d*y)) ht (hc.sub continuous_id).continuousOn
      (fun y _ => side_der p hd r y)
    have hs := hb' u hu.1 (hu.2.trans htb)
    rw [he,hz,sub_zero,sub_zero,sub_zero,← mul_div_assoc] at hs
    exact (lt_div_iff₀ ht).mp hs |> (fun h => by simpa using h)
  rcases lt_or_gt_of_ne hne with hn|hp
  · left
    refine ⟨hn,b,hb,fun x hx hxb => ?_⟩
    have hs : ∀ t, 0 < t → t < b → g t < t := by
      intro t ht htb
      exact sub_neg.mp (neg_of_mul_pos_right (hsign t ht htb) hn.le)
    have hl := toward_zero hc hm hz hs hx hxb
    have ht := (show Continuous (fun y => r+d*y) by fun_prop).continuousAt.tendsto.comp hl
    have he : (fun n : ℕ => r+d*g^[n] x) =
        (fun n : ℕ => (T β h q)^[n] (r+d*x)) := by
      funext n
      unfold g
      rw [side_iter _ _ hd,← mul_assoc d d,hd.sq,one_mul,add_sub_cancel]
    simp only [Function.comp_def,mul_zero,add_zero] at ht
    rwa [he] at ht
  · right
    refine ⟨hp,b/2,by positivity,fun x hx hxb => ?_⟩
    have hs : ∀ t, 0 < t → t < b → t < g t :=
      fun t ht htb => sub_pos.mp (pos_of_mul_pos_right (hsign t ht htb) hp.le)
    obtain ⟨n,hn⟩ := escape hc hm hs hx hxb
    exact ⟨n,by rw [← side_iter _ _ hd]; exact hn⟩
end Trimodal

namespace Trimodal

variable {β h q r t v : ℝ}

theorem T_der (p : Valid β h q) (m : ℝ) :
    HasDerivAt (T β h q) (slopeR β h q m + 1) m := by
  simpa only [R,sub_add_cancel] using (R_der p m).add (hasDerivAt_id' m)

theorem multiplier_positive (p : Valid β h q) (m : ℝ) : 0 < slopeR β h q m + 1 := by
  have h0 := (tanh_der (β*m)).comp m ((hasDerivAt_id' m).const_mul β)
  have h1 := (tanh_der (β*(m+h))).comp m (((hasDerivAt_id' m).add_const h).const_mul β)
  have h2 := (tanh_der (β*(m-h))).comp m (((hasDerivAt_id' m).sub_const h).const_mul β)
  have hd := (h0.const_mul q).add (((h1.add h2).const_mul (1-q)).div_const 2)
  simp only [Function.comp_def,mul_one] at hd
  rw [(T_der p m).unique hd]
  have hb := p.beta
  have hq := p.mass
  have hq' := sub_pos.mpr p.small
  have ha := sub_pos.mpr (tanh_sq (β*m))
  have hp := sub_pos.mpr (tanh_sq (β*(m+h)))
  have hn := sub_pos.mpr (tanh_sq (β*(m-h)))
  positivity

theorem slope_even (β h q x : ℝ) : slopeR β h q (-x) = slopeR β h q x := by
  simp [slopeR,D,z,mul_neg,tanh_neg]

def Stable (β h q x : ℝ) := x ∈ solutions β h q ∧
  0 < deriv (T β h q) x ∧ deriv (T β h q) x < 1 ∧
  ∀ d, Dir d → Attracts (T β h q) x d

def Unstable (β h q x : ℝ) := x ∈ solutions β h q ∧
  1 < deriv (T β h q) x ∧ ∀ d, Dir d → Repels (T β h q) x d

theorem regular_sign {x : ℝ} (hs : slopeR β h q x ≠ 0) (d : ℝ) :
    0 < mark β h q x d * slopeR β h q x := by
  unfold slopeR D at hs ⊢
  have hn := right_ne_zero_of_mul hs
  unfold mark code first
  rw [if_neg hn,mul_left_comm]
  exact mul_pos (denom _ _) (mul_self_pos.mpr hn)

theorem stable_of_neg (p : Valid β h q) (hr : R β h q r = 0)
    (hs : slopeR β h q r < 0) : Stable β h q r := by
  have hr' : r ∈ solutions β h q := (sub_eq_zero.mp hr).symm
  refine ⟨hr',?_,?_,fun d hd => ?_⟩
  · rw [(T_der p r).deriv]
    exact multiplier_positive p r
  · rw [(T_der p r).deriv]
    linarith
  · rcases classification p hr' hd with ⟨_,h⟩|⟨h,_⟩
    · exact h
    · exact False.elim (lt_asymm (mul_neg_of_pos_of_neg h hs) (regular_sign hs.ne d))

theorem unstable_of_pos (p : Valid β h q) (hr : R β h q r = 0)
    (hs : 0 < slopeR β h q r) : Unstable β h q r := by
  have hr' : r ∈ solutions β h q := (sub_eq_zero.mp hr).symm
  refine ⟨hr',?_,fun d hd => ?_⟩
  · rw [(T_der p r).deriv]
    linarith
  · rcases classification p hr' hd with ⟨h,_⟩|⟨_,h⟩
    · exact False.elim (lt_asymm (mul_neg_of_neg_of_pos h hs) (regular_sign hs.ne' d))
    · exact h

theorem seven_stability (p : Valid β h q) (h7 : (solutions β h q).ncard = 7) :
    ∃ r t v : ℝ, 0 < r ∧ r < t ∧ t < v ∧
      Stable β h q (-v) ∧ Unstable β h q (-t) ∧ Stable β h q (-r) ∧
      Unstable β h q 0 ∧ Stable β h q r ∧ Unstable β h q t ∧ Stable β h q v := by
  obtain ⟨r,t,v,hr,hrt,htv,fr,ft,fv⟩ := (bound p).2.2.mp h7
  obtain ⟨h0,h1,h2,h3⟩ := three_slopes p.shift p.side (mul_pos p.beta hr)
    (mul_lt_mul_of_pos_left hrt p.beta) (mul_lt_mul_of_pos_left htv p.beta)
    ((scaled_root p.beta).mpr fr) ((scaled_root p.beta).mpr ft) ((scaled_root p.beta).mpr fv)
  refine ⟨r,t,v,hr,hrt,htv,stable_of_neg p ?_ ?_,unstable_of_pos p ?_ ?_,
    stable_of_neg p ?_ ?_,unstable_of_pos p (zero_R p) ?_,stable_of_neg p fr h1,
    unstable_of_pos p ft h2,stable_of_neg p fv h3⟩
  · rw [symm_R p,fv,neg_zero]
  · rw [slope_even]; exact h3
  · rw [symm_R p,ft,neg_zero]
  · rw [slope_even]; exact h2
  · rw [symm_R p,fr,neg_zero]
  · rw [slope_even]; exact h1
  · simpa only [slopeR,mul_zero] using h0
end Trimodal

/-! ## The attainable counts at a fixed scaled field -/

namespace Trimodal

def Possible (a : ℝ) (n : ℕ) : Prop :=
  ∃ β h q, Valid β h q ∧ β*h = a ∧ (solutions β h q).ncard = n

variable {β h q a A B x y : ℝ} {n : ℕ}

theorem scale_card (p : Valid β h q) :
    (solutions β h q).ncard = 1 + 2*(posRoots (F (β*h) (β*q) (W β h q))).ncard := by
  have he : posRoots (F (β*h) (β*q) (W β h q)) =
      (fun x => β*x) '' posRoots (R β h q) := by
    ext x
    constructor
    · rintro ⟨hx,hf⟩
      refine ⟨x/β,⟨div_pos hx p.beta,?_⟩,mul_div_cancel₀ x p.beta.ne'⟩
      rwa [← scaled_root p.beta,mul_div_cancel₀ _ p.beta.ne']
    · rintro ⟨y,hy,rfl⟩
      exact ⟨mul_pos p.beta hy.1, (scaled_root p.beta).mpr hy.2⟩
  have hi : Function.Injective (fun x => β*x) := fun _ _ h => mul_left_cancel₀ p.beta.ne' h
  rw [he,ncard_image_of_injective _ hi,solutions_eq]
  exact (card_odd (zero_R p) (symm_R p) (pos_bound (no_four_R p)).1).2

theorem possible_iff (ha : 0 < a) :
    Possible a n ↔ ∃ A B, 0 < A ∧ 0 < B ∧ 1 + 2*(posRoots (F a A B)).ncard = n := by
  constructor
  · rintro ⟨β,h,q,p,rfl,h⟩
    exact ⟨_,_,p.central,p.side,(scale_card p).symm.trans h⟩
  · rintro ⟨A,B,hA,hB,h⟩
    let b := A+B/(1-s a)
    have hab : A < b := lt_add_of_pos_right _ (div_pos hB (sl a))
    have hb := hA.trans hab
    have p : Valid b (a/b) (A/b) :=
      ⟨hb,div_pos ha hb,div_pos hA hb,(div_lt_one hb).mpr hab⟩
    have he := mul_div_cancel₀ a hb.ne'
    have hw : W b (a/b) (A/b) = B := by
      unfold W
      rw [he,mul_sub b 1 (A/b),mul_one,mul_div_cancel₀ _ hb.ne']
      change (A+B/(1-s a)-A)*(1-s a) = B
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (sl a).ne']
    refine ⟨b,a/b,A/b,p,he,?_⟩
    rwa [scale_card p,he,mul_div_cancel₀ _ hb.ne',hw]

theorem no4 (ha : 0 < a) (A : ℝ) (hB : 0 < B) : NoFour (F a A B) :=
  by
    intro r t v x hr ht hv hx
    exact no_four ha hB hr ht hv hx

theorem pair_iff {f : ℝ → ℝ} (hf : NoFour f) : 2 ≤ (posRoots f).ncard ↔
    ∃ x y, 0 < x ∧ x < y ∧ f x = 0 ∧ f y = 0 := by
  have hfin := (pos_bound hf).1
  constructor
  · intro h
    rw [ncard_eq_toFinset_card _ hfin] at h
    let e := hfin.toFinset.orderEmbOfFin (rfl : hfin.toFinset.card = hfin.toFinset.card)
    let i : Fin hfin.toFinset.card := ⟨0,by omega⟩
    let j : Fin hfin.toFinset.card := ⟨1,by omega⟩
    have he : ∀ k, e k ∈ posRoots f := fun k =>
      hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ k)
    exact ⟨e i,e j,(he i).1,e.strictMono (show i < j from Nat.zero_lt_succ _),
      (he i).2,(he j).2⟩
  · rintro ⟨u,v,hu,huv,fu,fv⟩
    have h : ({u,v} : Set ℝ) ⊆ posRoots f := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨⟨hu,fu⟩,⟨hu.trans huv,fv⟩⟩
    have h' : ({u,v} : Set ℝ).ncard = 2 := ncard_eq_two.mpr ⟨u,v,huv.ne,rfl⟩
    exact h' ▸ ncard_le_ncard h hfin

theorem two_turns (ha : 0 < a) (hB : 0 < B) (h : 2 ≤ (posRoots (F a A B)).ncard) :
    ∃ i j, 0 < i ∧ i < j ∧ P a A B (z a i) = 0 ∧ P a A B (z a j) = 0 := by
  obtain ⟨x,y,hx,hxy,hfx,hfy⟩ := (pair_iff (no4 ha A hB)).mp h
  obtain ⟨i,hi,hix,hpi⟩ := rolle_step a A B hx (F_zero ..) hfx
  obtain ⟨j,hxj,_,hpj⟩ := rolle_step a A B hxy hfx hfy
  exact ⟨i,j,hi,hix.trans hxj,hpi,hpj⟩

theorem two_necessary (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (h : 2 ≤ (posRoots (F a A B)).ncard) : 1/3 < s a := by
  obtain ⟨i,j,hi,hij,hpi,hpj⟩ := two_turns ha hB h
  have hu := z_pos a hi
  have hv := z_pos a (hi.trans hij)
  have huv := z_mono a hi.le hij
  have hs := sp ha
  have hg := lead_pos ha hB
  by_contra! hle
  have hq : quad a B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hd : 0 < A+B-1 := by
    by_contra! hd
    have hl : lin a A B < 0 := by
      unfold lin
      nlinarith only [hA,mul_nonneg (show 0 ≤ 1-3*s a by linarith) hB.le,
        mul_nonpos_of_nonneg_of_nonpos hs.le hd]
    unfold P cubic at hpi
    linarith only [hd,hpi,mul_neg_of_neg_of_pos hl hu,
      mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg (z a i)),mul_pos hg (pow_pos hu 3)]
  let u := z a i
  let v := z a j
  have hp : 0 < (v-u)*((A+B-1) - quad a B*u*v + lead a B*u*v*(u+v)) :=
    mul_pos (sub_pos.mpr huv) (add_pos (sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hq hu.le) hv.le) hd))
      (mul_pos (mul_pos (mul_pos hg hu) hv) (add_pos hu hv)))
  have he : v*P a A B u - u*P a A B v =
      (v-u)*((A+B-1) - quad a B*u*v + lead a B*u*v*(u+v)) := by unfold P cubic; ring
  rw [← he,show P a A B u = 0 from hpi,show P a A B v = 0 from hpj] at hp
  simp at hp

theorem first_rise (h : 1 < 3*s a*B) : ∃ v, 0 < v ∧ 0 < F a (1-B) B v := by
  have hl : 0 < lin a (1-B) B := by unfold lin; linarith
  have hc : Continuous (fun x => lin a (1-B) B + quad a B * z a x - lead a B * z a x ^ 2) :=
    (continuous_const.add (continuous_const.mul (z_cont a))).sub
      (continuous_const.mul ((z_cont a).pow 2))
  obtain ⟨v,hv,hh⟩ := right_interval hc (by simpa [z_zero] using hl)
  refine ⟨v,hv,?_⟩
  rw [← F_zero a (1-B) B]
  apply increase hv
  intro x hx hxv
  apply mul_pos (denom x a)
  have he : P a (1-B) B (z a x) = z a x *
      (lin a (1-B) B + quad a B * z a x - lead a B * z a x ^ 2) := by
    unfold P cubic
    ring
  rw [he]
  exact mul_pos (z_pos a hx) (hh x hx hxv)

theorem bend (hs : 1/3 < s a) :
    ∃ A B v, 0 < A ∧ 0 < B ∧ A+B-1 < 0 ∧ 0 < v ∧ 0 < F a A B v := by
  have ht : 0 < 3*s a := by linarith
  obtain ⟨B,hB,hB'⟩ := exists_between (show 1/(3*s a) < 1 from
    (div_lt_iff₀ ht).mpr (by linarith))
  have hb := (div_lt_iff₀ ht).mp hB
  obtain ⟨v,hv,hf⟩ := first_rise (by linarith : 1 < 3*s a*B)
  have hc : Continuous (fun A => F a A B v) := by unfold F; fun_prop
  have he : ∀ᶠ A in 𝓝 (1-B), 0 < F a A B v :=
    continuousAt_const.eventually_lt hc.continuousAt hf
  obtain ⟨l,r,hl,hr,h⟩ := interval_around he
  obtain ⟨A,hA,hAB⟩ := exists_between (max_lt hl (sub_pos.mpr hB'))
  obtain ⟨hlA,hA'⟩ := max_lt_iff.mp hA
  exact ⟨A,B,v,hA',(one_div_pos.mpr ht).trans hB,by linarith,hv,h ⟨hlA,hAB.trans hr⟩⟩

theorem five_iff (ha : 0 < a) : Possible a 5 ↔ 1/3 < s a := by
  rw [possible_iff ha]
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    exact two_necessary ha hA hB (by omega)
  · intro hs
    obtain ⟨A,B,v,hA,hB,hd,hv,hf⟩ := bend hs
    have hc : Continuous (fun x => - P a A B (z a x)) := by
      have hz := z_cont a
      unfold P cubic
      fun_prop
    obtain ⟨b,hb,hh⟩ := right_interval hc (by simpa [z_zero,P,cubic] using hd)
    obtain ⟨u,hu,hum⟩ := exists_between (lt_min hv hb)
    obtain ⟨huv,hub⟩ := lt_min_iff.mp hum
    have hfu : F a A B u < 0 := by
      rw [← F_zero a A B]
      exact decrease hu fun x hx hxu => mul_neg_of_pos_of_neg (denom x a)
        (neg_pos.mp (hh x hx (hxu.trans hub)))
    obtain ⟨w,hvw,fw⟩ := F_tail a hA hB v
    obtain ⟨r,hr,fr⟩ := intermediate_value_Ioo huv.le (F_cont a A B).continuousOn
      (show (0:ℝ) ∈ Ioo (F a A B u) (F a A B v) from ⟨hfu,hf⟩)
    obtain ⟨t,ht,ft⟩ := intermediate_value_Ioo' hvw.le (F_cont a A B).continuousOn
      (show (0:ℝ) ∈ Ioo (F a A B w) (F a A B v) from ⟨fw,hf⟩)
    have H : NoFour (F a A B) := by
      intro r t v x hr ht hv hx
      exact no_four ha hB hr ht hv hx
    have h2 := (pair_iff H).mpr ⟨r,t,hu.trans hr.1,hr.2.trans ht.1,fr,ft⟩
    have h3 : (posRoots (F a A B)).ncard ≠ 3 := by
      intro h
      have h0 := (critical_test ha hB (three_critical ha hB ((three_card H).mp h))).1
      linarith
    have hb' := (pos_bound H).2
    exact ⟨A,B,hA,hB,by omega⟩

theorem z_bound (a x : ℝ) : z a x * (1-s a) < 1 := by
  have hd : 0 < 1 - s a * tanh x ^ 2 := denom x a
  unfold z
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  linarith [tanh_sq x]

theorem narrow (ha : 0 < a) (hA : 1/2 ≤ A) (hb : B = (1-s a)/16)
    (hx : 0 ≤ x) (hxy : x < y) : P a A B (z a y) < P a A B (z a x) := by
  have hs := sp ha
  have ht := sl a
  have hB : 0 < B := by rw [hb]; positivity
  have h1 : lin a A B ≤ -5/16 := by
    unfold lin
    nlinarith only [mul_nonneg ht.le (show 0 ≤ A-1/2 by linarith), hs, hb, mul_pos ht hB]
  have h2 : quad a B ≤ 2*B := by
    unfold quad
    have h : s a*(5*s a-3) ≤ 2 := by nlinarith [mul_nonneg hs.le ht.le]
    linarith only [mul_le_mul_of_nonneg_left h hB.le]
  have h3 : quad a B*(z a x+z a y) < 1/4 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2
      (add_nonneg (z_nonneg a x) (z_nonneg a y)))
    rw [hb]
    linarith only [z_bound a x,z_bound a y]
  have h4 := z_mono a hx hxy
  have he := mul_neg_of_pos_of_neg (sub_pos.mpr h4)
    (show lin a A B + quad a B*(z a x+z a y) < 0 by linarith)
  have h5 := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h4 (z_nonneg a x) (by decide : (3:ℕ) ≠ 0)) (lead_pos ha hB)
  unfold P cubic
  linarith only [he,h5]

theorem one_possible (ha : 0 < a) : Possible a 1 := by
  let B := (1-s a)/16
  have hB : 0 < B := div_pos (sl a) (by norm_num)
  have he : posRoots (F a (1/2) B) = ∅ := by
    apply subset_antisymm _ (empty_subset _)
    rintro x ⟨hx,hf⟩
    exfalso
    obtain ⟨i,hi,_,hp⟩ := rolle_step a (1/2) B hx (F_zero ..) hf
    have h := narrow ha (le_refl (1/2)) (rfl : B = _) le_rfl hi
    rw [hp,z_zero] at h
    simp only [P,cubic,mul_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
      add_zero,sub_zero] at h
    unfold B at h
    linarith [sp ha]
  exact (possible_iff ha).mpr ⟨1/2,B,by norm_num,hB,by rw [he]; simp⟩

theorem three_possible (ha : 0 < a) : Possible a 3 := by
  let B := (1-s a)/16
  have hB : 0 < B := div_pos (sl a) (by norm_num)
  have hA : (0:ℝ) < 1 := one_pos
  have h2 : ¬ 2 ≤ (posRoots (F a 1 B)).ncard := by
    intro h
    obtain ⟨i,j,hi,hij,pi,pj⟩ := two_turns ha hB h
    have hh := narrow ha (by norm_num : (1:ℝ)/2 ≤ 1) (rfl : B = _) hi.le hij
    rw [pi,pj] at hh
    exact lt_irrefl _ hh
  obtain ⟨x,hx,_,fx⟩ := small_pos a (by linarith : 0 < 1+B-1) hA
  obtain ⟨w,hxw,fw⟩ := F_tail a hA hB x
  obtain ⟨r,hr,fr⟩ := intermediate_value_Ioo' hxw.le (F_cont a 1 B).continuousOn
    (show (0:ℝ) ∈ Ioo (F a 1 B w) (F a 1 B x) from ⟨fw,fx⟩)
  have hsub : ({r} : Set ℝ) ⊆ posRoots (F a 1 B) :=
    singleton_subset_iff.mpr ⟨hx.trans hr.1,fr⟩
  have hh := ncard_le_ncard hsub (pos_bound (no4 ha 1 hB)).1
  rw [ncard_singleton] at hh
  exact (possible_iff ha).mpr ⟨1,B,hA,hB,by omega⟩

/-- The exact spectrum when the scaled field is held fixed. -/
theorem spectrum (ha : 0 < a) (n : ℕ) :
    Possible a n ↔ n = 1 ∨ n = 3 ∨ (n = 5 ∧ 1/3 < tanh a ^ 2) ∨
      (n = 7 ∧ 3/5 < tanh a ^ 2) := by
  constructor
  · intro h
    obtain ⟨A,B,_,hB,hc⟩ := (possible_iff ha).mp h
    have h3 := (pos_bound (no4 ha A hB)).2
    have hh : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by omega
    rcases hh with h1|h2|rfl|rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,(five_iff ha).mp h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,(projection ha).mp h⟩))
  · rintro (rfl|rfl|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact one_possible ha
    · exact three_possible ha
    · exact (five_iff ha).mpr h
    · exact (projection ha).mpr h

end Trimodal

/-! ## An explicit parameter range and nonzero neutral roots -/

namespace Trimodal

variable {β h q r : ℝ}

theorem large_tanh {x : ℝ} (hx : 3 ≤ x) : 3/4 < tanh x := by
  apply lt_of_lt_of_le _ (tanh_mono.monotone hx)
  have he : 4 < exp 3 := by linarith [Real.add_one_lt_exp (by norm_num : (3:ℝ) ≠ 0)]
  rw [tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (by norm_num) (cosh_pos 3),
    sinh_eq,cosh_eq,exp_neg]
  have hp := exp_pos 3
  field_simp
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- A product of explicit intervals inside the seven-root region. -/
theorem box (hb : 24 ≤ β) (hl : 15/32 ≤ h) (hu : h ≤ 5/8)
    (hq : 1/24 < q) (hm : q ≤ 1/4) : (β,h,q) ∈ region := by
  have p : Valid β h q := ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hp := sub_pos.mpr p.small
  let u := h - 1/8
  let v := h + 1/8
  have hpos : 0 < u := by unfold u; linarith
  have huv : u < v := by unfold u v; linarith
  have h1 : tanh (β*(u-h)) < -(3/4) := by
    rw [show β*(u-h) = -(β/8) by unfold u; ring,tanh_neg]
    exact neg_lt_neg (large_tanh (by linarith))
  have h2 : 3/4 < tanh (β*(v-h)) := by
    apply large_tanh
    unfold v
    linarith
  have h3 := h2.trans (tanh_mono (mul_lt_mul_of_pos_left
    (show v-h < v by linarith [p.field]) p.beta))
  have h4 := h3.trans (tanh_mono (mul_lt_mul_of_pos_left
    (show v < v+h by linarith [p.field]) p.beta))
  have h5 := mul_lt_mul_of_pos_left (tanh_lt (β*u)) p.mass
  have h6 := mul_lt_mul_of_pos_left
    (show tanh (β*(u+h))+tanh (β*(u-h)) < 1/4 by linarith [tanh_lt (β*(u+h))]) hp
  have h7 := mul_lt_mul_of_pos_left h3 p.mass
  have h8 := mul_lt_mul_of_pos_left (add_lt_add h4 h2) hp
  have hd : 0 < β*q+W β h q-1 := by
    linarith [p.side,mul_le_mul_of_nonneg_right hb p.mass.le]
  refine ⟨p,(seven_test p).mpr ⟨hd,β*u,β*v,mul_pos p.beta hpos,
    mul_lt_mul_of_pos_left huv p.beta,?_,?_⟩⟩
  · rw [scale]
    apply mul_neg_of_pos_of_neg p.beta
    unfold R T
    have : 11/32 ≤ u := by unfold u; linarith
    linarith only [h5,h6,hm,this]
  · rw [scale]
    apply mul_pos p.beta
    unfold R T
    have : v ≤ 3/4 := by unfold v; linarith
    linarith only [h7,h8,this]

theorem double_negative {a A B x : ℝ} (ha : 0 < a) (hB : 0 < B) (hx : x ≠ 0)
    (hf : F a A B x = 0) (hp : P a A B (z a x) = 0)
    (hc : lin a A B + 2*quad a B*z a x - 3*lead a B*(z a x)^2 = 0) :
    quad a B - 3*lead a B*z a x < 0 := by
  have hfx : F a A B |x| = 0 := by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h,F_neg,hf,neg_zero]
  obtain ⟨i,hi,hix,hpi⟩ := rolle_step a A B (abs_pos.mpr hx) (F_zero ..) hfx
  have hz := z_mono a hi.le hix
  rw [z_abs] at hz
  let v := z a i
  let u := z a x
  have he : P a A B v = P a A B u + (v-u) *
      (lin a A B + 2*quad a B*u - 3*lead a B*u^2) +
      (v-u)^2*(quad a B - 3*lead a B*u + lead a B*(u-v)) := by
    unfold P cubic
    ring
  have h0 : quad a B - 3*lead a B*u + lead a B*(u-v) = 0 := by
    apply (mul_eq_zero.mp (show (v-u)^2*(quad a B - 3*lead a B*u + lead a B*(u-v)) = 0
      from ?_)).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hz.ne))
    unfold u v at he ⊢
    rw [hp,hpi,hc,mul_zero,zero_add,zero_add] at he
    exact he.symm
  unfold u v at h0
  linarith only [h0,mul_pos (lead_pos ha hB) (sub_pos.mpr hz)]

theorem neutral_nonzero (p : Valid β h q) (hr : r ∈ solutions β h q) (hn : r ≠ 0)
    (ht : deriv (T β h q) r = 1) :
    (∀ d, Dir d → Attracts (T β h q) r d) ∨
    (∃ d, Dir d ∧ Attracts (T β h q) r d ∧ Repels (T β h q) r (-d)) := by
  rw [(T_der p r).deriv] at ht
  have hz : slopeR β h q r = 0 := by linarith
  have hp := (mul_eq_zero.mp hz).resolve_left (denom (β*r) (β*h)).ne'
  let a := β*h
  let A := β*q
  let B := W β h q
  let u := z a (β*r)
  have hp' : P a A B u = 0 := hp
  let L := lin a A B + 2*quad a B*u - 3*lead a B*u^2
  by_cases hL : L = 0
  · left
    have hf : F a A B (β*r) = 0 :=
      (scaled_root p.beta).mpr (sub_eq_zero.mpr (Eq.symm hr))
    have hs := double_negative p.shift p.side (mul_ne_zero p.beta.ne' hn) hf hp hL
    intro d hd
    have hc : c2 a B u (orient r d) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (orient_dir r d).nz) hs
    have hm : mark β h q r d < 0 := by
      change first (P a A B u) (orient r d * L) (c2 a B u (orient r d)) _ < 0
      rw [hp',hL,mul_zero]
      simpa only [first,if_true,if_neg hc.ne] using hc
    rcases classification p hr hd with ⟨_,h⟩|⟨h,_⟩
    · exact h
    · exact False.elim (lt_asymm h hm)
  · right
    have he (d : ℝ) : mark β h q r d = orient r d * L := by
      change first (P a A B u) (orient r d * L) _ _ = _
      rw [hp']
      simp only [first,if_true,if_neg (mul_ne_zero (orient_dir r d).nz hL)]
    have ho : orient r (-1) = - orient r 1 := by
      unfold orient
      split_ifs <;> norm_num
      all_goals exfalso; apply hn; linarith
    have hop : mark β h q r (-1) = -mark β h q r 1 := by rw [he,he,ho,neg_mul]
    rcases classification p hr (show Dir 1 from Or.inl rfl) with ⟨h1,a1⟩|⟨h1,a1⟩ <;>
      rcases classification p hr (show Dir (-1) from Or.inr rfl) with ⟨h2,a2⟩|⟨h2,a2⟩
    · linarith
    · exact ⟨1,Or.inl rfl,a1,a2⟩
    · exact ⟨-1,Or.inr rfl,a2,by simpa using a1⟩
    · linarith

end Trimodal

namespace Trimodal

/-- The sharp count, the full parameter tests and the one-sided dynamics. -/
theorem main :
    (∀ β h q : ℝ, Valid β h q →
      (solutions β h q).Finite ∧ (solutions β h q).ncard ≤ 7 ∧
      ((solutions β h q).ncard = 7 ↔ Critical (β*h) (β*q) (W β h q)) ∧
      ((solutions β h q).ncard = 7 ↔ Test (β*h) (β*q) (W β h q)) ∧
      (∀ r ∈ solutions β h q, ∀ d, Dir d →
        (mark β h q r d < 0 ∧ Attracts (T β h q) r d) ∨
        (0 < mark β h q r d ∧ Repels (T β h q) r d)) ∧
      ((solutions β h q).ncard = 7 → ∃ r t v : ℝ, 0 < r ∧ r < t ∧ t < v ∧
        Stable β h q (-v) ∧ Unstable β h q (-t) ∧ Stable β h q (-r) ∧
        Unstable β h q 0 ∧ Stable β h q r ∧ Unstable β h q t ∧ Stable β h q v)) ∧
    (∀ a : ℝ, 0 < a →
      ((∃ β h q, Valid β h q ∧ β*h = a ∧ (solutions β h q).ncard = 7) ↔
        3/5 < Real.tanh a ^ 2)) ∧
    IsOpen region ∧ region.Nonempty := by
  refine ⟨fun _ _ _ p => ⟨(bound p).1,(bound p).2.1,seven_critical p,seven_test p,
    fun _ hr _ hd => classification p hr hd,seven_stability p⟩,
    fun _ ha => projection ha,open_seven,?_⟩
  obtain ⟨β,h,q,p,h7⟩ := exists_seven
  exact ⟨(β,h,q),p,h7⟩

end Trimodal

#print axioms Trimodal.main
#print axioms Trimodal.F_der
#print axioms Trimodal.bound
#print axioms Trimodal.seven_critical
#print axioms Trimodal.projection
#print axioms Trimodal.open_seven
#print axioms Trimodal.classification
#print axioms Trimodal.seven_stability
#print axioms Trimodal.multiplier_positive
#print axioms Trimodal.T_der
#print axioms Trimodal.spectrum
#print axioms Trimodal.box
#print axioms Trimodal.neutral_nonzero
