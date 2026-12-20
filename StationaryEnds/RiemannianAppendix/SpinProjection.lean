module

public import StationaryEnds.RiemannianAppendix.SpinMonodromy

/-!
# Projecting transverse vectors along a strip

A unit frame on the lower edge extends while the first axis stays
sufficiently close to its initial direction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

def projectOut (u v : E3) := v - ⟪u,v⟫ • u

def normal (v : E3) := ‖v‖⁻¹ • v

def adapt (u v : E3) := normal (projectOut u v)

lemma normal_unit {v : E3} (hv : v ≠ 0) : ‖normal v‖ = 1 := by
  rw [normal,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma normal_eq {v : E3} (hv : ‖v‖ = 1) : normal v = v := by simp [normal,hv]

lemma adapt_pair {u v : E3} (hu : ‖u‖ = 1) (hv : projectOut u v ≠ 0) :
    Pair u (adapt u v) := by
  refine ⟨hu,normal_unit hv,?_⟩
  rw [adapt,normal,real_inner_smul_right,projectOut,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu]
  ring

lemma Pair.adapt_self {u v : E3} (h : Pair u v) : adapt u v = v := by
  simp [adapt,normal,projectOut,h.orth,h.norm₂]

lemma projectOut_nonzero {u v w : E3} (h : ⟪w,u⟫ = 0) (h' : ⟪w,v⟫ ≠ 0) :
    projectOut u v ≠ 0 := by
  intro he
  apply h'
  rw [show v = ⟪u,v⟫ • u from sub_eq_zero.mp he,real_inner_smul_right,h,mul_zero]

lemma projectOut_unit {u v : E3} (hv : ‖v‖ = 1) (hu : |⟪u,v⟫| < 1) :
    projectOut u v ≠ 0 := by
  intro he
  have he' : v = ⟪u,v⟫ • u := sub_eq_zero.mp he
  have hh := congrArg (fun w => ⟪w,v⟫) he'
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv] at hh
  nlinarith [abs_lt.mp hu]

lemma Pair.project_ne {n m : E3} (h : Pair n m) {u : E3} (hu : dist u n < 1) :
    projectOut u m ≠ 0 := by
  refine projectOut_unit h.norm₂ ?_
  have ht := abs_real_inner_le_norm (u-n) m
  rw [inner_sub_left,h.orth,sub_zero,h.norm₂,mul_one,← dist_eq_norm] at ht
  exact ht.trans_lt hu

lemma smooth_normal {u : E3} (h : u ≠ 0) : ContDiffAt ℝ ∞ normal u :=
  ((contDiffAt_id.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

lemma smooth_projectOut : ContDiff ℝ ∞ (fun p : E3 × E3 => projectOut p.1 p.2) := by
  exact contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)

lemma smooth_adapt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N M : E → E3} {x : E} {p : ℕ∞ω} (hp : p ≤ ∞)
    (hn : ContDiffAt ℝ p N x) (hm : ContDiffAt ℝ p M x)
    (ht : projectOut (N x) (M x) ≠ 0) :
    ContDiffAt ℝ p (fun y => adapt (N y) (M y)) x :=
  ((smooth_normal ht).of_le hp).comp x (f := fun y => projectOut (N y) (M y))
    ((smooth_projectOut.contDiffAt.of_le hp).comp x (hn.prodMk hm))

lemma adapt_nearby {E : Type*} [TopologicalSpace E]
    {N M : E → E3} {x : E} (hu : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1)
    (hn : ContinuousAt N x) (hm : ContinuousAt M x)
    (ht : projectOut (N x) (M x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, Pair (N y) (adapt (N y) (M y)) := by
  have hc : ContinuousAt (fun y => projectOut (N y) (M y)) x :=
    smooth_projectOut.continuous.continuousAt.comp (f := fun y => (N y,M y)) (hn.prodMk hm)
  filter_upwards [hu,hc.eventually_ne ht] with y hy hq
  exact adapt_pair hy hq

variable {n m : Plane → E3} {a b : ℝ} {k : ℤ}

lemma smooth_row {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : Plane → F} {p : ℕ∞ω} {t : ℝ} (hm : ∀ s, ContDiffAt ℝ p m (s,t)) :
    ContDiff ℝ p (row m t) :=
  contDiff_iff_contDiffAt.mpr fun s => (hm s).comp s (f := fun y => (y,t)) (by fun_prop)

lemma row_periodic {F : Type*} {m : Plane → F} (hm : Function.Periodic m (1,0))
    (t : ℝ) : Function.Periodic (row m t) 1 := by
  intro s
  simpa [row] using hm (s,t)

structure Edge (n : Plane → E3) (t : ℝ) (k : ℤ) where
  m : ℝ → E3
  smooth : ContDiff ℝ 2 m
  periodic : Function.Periodic m 1
  mono : Monodromy (row n t) m k

lemma Edge.pair (A : Edge n a k) (s : ℝ) : Pair (n (s,a)) (A.m s) := by
  obtain ⟨_,_,h,_⟩ := A.mono
  exact (h s).pair

lemma Edge.extend (A : Edge n a k) (hab : a ≤ b)
    (hn : ContDiff ℝ 2 n) (hu : ∀ z, ‖n z‖ = 1) (hp : Function.Periodic n (1,0))
    (hc : ∀ s t, t ∈ Icc a b → dist (n (s,t)) (n (s,a)) < 1) :
    ∃ B : Edge n b k,
      swept n a b = period (row n b) B.m - period (row n a) A.m := by
  let m := fun z : Plane => adapt (n z) (A.m z.1)
  have hi : ContDiff ℝ 2 (fun z : Plane => A.m z.1) := A.smooth.comp contDiff_fst
  have ht (z : Plane) (hz : z ∈ band a b) : projectOut (n z) (A.m z.1) ≠ 0 :=
    (A.pair _).project_ne (hc z.1 z.2 hz)
  have hm (z : Plane) (hz : z ∈ band a b) : ContDiffAt ℝ 2 m z :=
    smooth_adapt (by simp) hn.contDiffAt hi.contDiffAt (ht z hz)
  have hmp : Function.Periodic m (1,0) := fun z => by
    unfold m
    rw [hp,Prod.fst_add,A.periodic]
  have hg (z : Plane) (hz : z ∈ band a b) :
      ∀ᶠ w in 𝓝 z, Pair (n w) (m w) :=
    adapt_nearby (Eventually.of_forall hu) hn.continuous.continuousAt hi.continuous.continuousAt
      (ht z hz)

  have h₀ : row m a = A.m := funext fun s => (A.pair s).adapt_self
  have h₁ := A.mono
  rw [← h₀] at h₁
  have h₂ := h₁.transport hab hn.continuous.continuousOn
    (fun z hz => (hm z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hg z hz).self_of_nhds) hp hmp
  refine ⟨⟨row m b,smooth_row (fun s => hm (s,b) (right_mem_Icc.mpr hab)),
    row_periodic hmp _,h₂⟩,?_⟩
  rw [swept_eq hab (hn.of_le (by simp)) hp hmp hm hg,h₀]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
