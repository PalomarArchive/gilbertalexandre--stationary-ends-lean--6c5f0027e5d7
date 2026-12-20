module

public import StationaryEnds.RiemannianAppendix.SpinAntipodal

/-!
# Angular flux on a periodic strip

Stokes on a Euclidean rectangle computes spherical area from the two
edge connections. Local regularity on the strip is sufficient.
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

variable {n m : Plane → E3} {a b : ℝ}

def row {F : Type*} (n : Plane → F) (t : ℝ) := fun s => n (s,t)

def period (u v : ℝ → E3) := ∫ s in (0:ℝ)..1, alpha u v s 1

def areaFn (n : Plane → E3) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, omega n (s,t) (1,0) (0,1)

def swept (n : Plane → E3) (a b : ℝ) := ∫ t in a..b, areaFn n t

lemma smooth_alpha {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : E → E3} {x : E} (hn : ContDiffAt ℝ 1 n x) (hm : ContDiffAt ℝ 2 m x)
    (u : E) : ContDiffAt ℝ 1 (fun y => alpha n m y u) x := by
  have hc := hm.fderiv_right (m := 1) (by exact le_rfl)
  have hd := hm.of_le (by simp : (1 : ℕ∞ω) ≤ 2)
  unfold alpha
  simp_rw [cross_eq]
  exact (coords.contDiff.contDiffAt.comp x
    ((vec.contDiff.contDiffAt.comp x hn).mul
      (vec.contDiff.contDiffAt.comp x hd))).inner ℝ
    (hc.clm_apply (contDiffAt_const (c := u)))

lemma continuous_omega {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → E3} {x : E} (hn : ContDiffAt ℝ 1 n x)
    (u v : E) : ContinuousAt (fun y => omega n y u v) x := by
  have hc := (hn.fderiv_right (m := 0) (by simp)).continuousAt
  have ht := hn.continuousAt
  unfold omega
  simp_rw [← cross_dot,cross_eq]
  fun_prop

lemma areaFn_continuous (hn : ContDiff ℝ 1 n) : Continuous (areaFn n) := by
  have h : Continuous (fun z : Plane => omega n z (1,0) (0,1)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_omega hn.contDiffAt _ _
  unfold areaFn
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s => omega n (s,t) (1,0) (0,1)) (h.comp continuous_swap) continuous_const

lemma swept_add (hn : ContDiff ℝ 1 n) (a b c : ℝ) :
    swept n a b + swept n b c = swept n a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((areaFn_continuous hn).intervalIntegrable _ _)
    ((areaFn_continuous hn).intervalIntegrable _ _)

lemma periodic_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v x : E}
    (hf : Function.Periodic f v) (hx : DifferentiableAt ℝ f (x+v)) :
    fderiv ℝ f (x+v) = fderiv ℝ f x := by
  have h : (f ∘ fun y => y + v) = f := funext hf
  have ht := fderiv_comp x (f := fun y => y + v) (g := f) hx (by fun_prop)
  simpa [h] using ht.symm

lemma alpha_shift (hn : Function.Periodic n (1,0)) (hm : Function.Periodic m (1,0))
    {t : ℝ} (hd : DifferentiableAt ℝ m (1,t)) (v : Plane) :
    alpha n m (1,t) v = alpha n m (0,t) v := by
  have he : ((0:ℝ),t)+(1,0) = (1,t) := by simp
  rw [← he,alpha,alpha,hn,hm,periodic_derivative hm (he.symm ▸ hd)]

lemma alpha_row {s t : ℝ} (hm : DifferentiableAt ℝ m (s,t)) :
    alpha (row n t) (row m t) s 1 = alpha n m (s,t) (1,0) := by
  have hr := (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  have hh := hm.hasFDerivAt.comp_hasDerivAt s hr
  have e : fderiv ℝ (row m t) s 1 = fderiv ℝ m (s,t) (1,0) := hh.deriv
  rw [alpha,e]
  rfl

lemma integral_rectangle {F : Plane → ℝ} (hle : a ≤ b)
    (hf : IntegrableOn F (Icc (0,a) (1,b))) :
    (∫ z in Icc ((0:ℝ),a) (1,b), F z) = ∫ t in a..b, ∫ s in (0:ℝ)..1, F (s,t) := by
  rw [Measure.volume_eq_prod,← Set.Icc_prod_Icc] at hf ⊢
  rw [setIntegral_prod _ hf]
  rw [intervalIntegral.integral_of_le hle,← integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by simp),← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap (f := fun s t => F (s,t))
  rw [Measure.prod_restrict]
  exact hf

def band (a b : ℝ) := {z : Plane | z.2 ∈ Icc a b}

theorem swept_eq (hle : a ≤ b) (hn : ContDiff ℝ 1 n)
    (hnp : Function.Periodic n (1,0)) (hmp : Function.Periodic m (1,0))
    (hm : ∀ z ∈ band a b, ContDiffAt ℝ 2 m z)
    (hp : ∀ z ∈ band a b, ∀ᶠ y in 𝓝 z, Pair (n y) (m y)) :
    swept n a b = period (row n b) (row m b) - period (row n a) (row m a) := by
  let A := fun z => -alpha n m z (0,1)
  let B := fun z => alpha n m z (1,0)
  let H := fun z => omega n z (1,0) (0,1)
  have hH : Continuous H :=
    continuous_iff_continuousAt.mpr fun _ => continuous_omega hn.contDiffAt _ _
  have ha : Icc ((0:ℝ),a) (1,b) ⊆ band a b := fun _ h => ⟨h.1.2,h.2.2⟩
  have ht : ∀ z ∈ band a b,
      DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ B z := by
    intro z hz
    have hc (v : Plane) :=
      (smooth_alpha hn.contDiffAt (hm z hz) v).differentiableAt one_ne_zero
    exact ⟨(hc _).neg,hc _⟩
  have he : EqOn (fun z => fderiv ℝ A z (1,0) + fderiv ℝ B z (0,1)) H
      (Icc ((0:ℝ),a) (1,b)) := by
    intro z hz
    dsimp [A,B,H]
    rw [fderiv_fun_neg,neg_apply]
    linarith [alpha_curl (hn.differentiable one_ne_zero z) (hm z (ha hz)) (hp z (ha hz))
      (1,0) (0,1)]

  have h₀ : Ioo (0:ℝ) 1 ×ˢ Ioo a b ⊆ band a b :=
    fun _ h => Ioo_subset_Icc_self h.2
  have hi := hH.integrableOn_Icc (μ := volume) (a := ((0:ℝ),a)) (b := (1,b))
  have hs := integral_divergence_prod_Icc_of_hasFDerivAt_of_le A B (fderiv ℝ A) (fderiv ℝ B)
    (0,a) (1,b) ⟨zero_le_one,hle⟩
    (fun z hz => (ht z (ha hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (ht z (ha hz)).2.continuousAt.continuousWithinAt)
    (fun z hz => (ht z (h₀ hz)).1.hasFDerivAt)
    (fun z hz => (ht z (h₀ hz)).2.hasFDerivAt)
    (hi.congr_fun he.symm measurableSet_Icc)
  have hx : (∫ t in a..b, A (1,t)) = ∫ t in a..b, A (0,t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact (show A (1,t) = A (0,t) by
      unfold A
      rw [alpha_shift hnp hmp ((hm (1,t) ht).differentiableAt (by simp))])

  have hy (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ s in (0:ℝ)..1, B (s,t)) = period (row n t) (row m t) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact (alpha_row ((hm (s,t) ht).differentiableAt (by simp))).symm
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_rectangle hle hi] at hs
  dsimp only at hs
  rw [hx,add_sub_cancel_right,hy _ (right_mem_Icc.mpr hle),
    hy _ (left_mem_Icc.mpr hle)] at hs
  exact hs

end Spin

end StationaryEnds.RiemannianAppendix.Cut
