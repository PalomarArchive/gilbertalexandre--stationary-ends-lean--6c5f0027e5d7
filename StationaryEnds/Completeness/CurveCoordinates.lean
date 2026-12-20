module

public import StationaryEnds.Completeness.SegmentRegularity

/-!
# Smooth coordinates along a curve

A coordinate map into the manifold is tested by any one chart about
its image. The overlap law transports this property to every other
chart. Local inverses are used only on their open target.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


variable {f h : E3 → E3} {v w : E3} {F H : E3 → X}

structure LocalChart (f : E3 → E3) (v : E3) : Prop where
  smooth : ∀ᶠ z in 𝓝 v, ContDiffAt ℝ ∞ f z
  regular : (fderiv ℝ f v).IsInvertible

namespace LocalChart

lemma at_point (hf : LocalChart f v) : ContDiffAt ℝ ∞ f v :=
  hf.smooth.self_of_nhds

lemma congr (hf : LocalChart f v) (he : h =ᶠ[𝓝 v] f) : LocalChart h v := by
  constructor
  · filter_upwards [hf.smooth,eventually_eventually_nhds.mpr he] with z hz he'
    exact hz.congr_of_eventuallyEq he'
  rw [he.fderiv_eq]
  exact hf.regular

lemma change (hv : v ∈ A.overlap i j) : LocalChart (A.change i j) v := by
  refine ⟨?_,Atlas.differential_invertible hv⟩
  filter_upwards [(A.open_overlap i j).mem_nhds hv] with z hz
  exact Atlas.change_smooth hz

lemma nearby (hf : LocalChart f v) : ∀ᶠ z in 𝓝 v, LocalChart f z := by
  filter_upwards [eventually_eventually_nhds.mpr hf.smooth,
    (hf.at_point.continuousAt_fderiv (by simp)).eventually hf.regular.eventually_nhds] with z hs hr
  exact ⟨hs,hr⟩

lemma comp (hh : LocalChart h (f v)) (hf : LocalChart f v) : LocalChart (h ∘ f) v := by
  constructor
  · filter_upwards [hf.smooth,hf.at_point.continuousAt.eventually hh.smooth] with z hf' hh'
    exact hh'.comp _ hf'
  rw [fderiv_comp v (hh.at_point.differentiableAt (by simp)) (hf.at_point.differentiableAt (by simp))]
  exact hh.regular.comp hf.regular

lemma derivative (hf : LocalChart f v) :
    ∃ L : E3 ≃L[ℝ] E3, HasFDerivAt f L.toContinuousLinearMap v := by
  obtain ⟨L,hL⟩ := hf.regular
  exact ⟨L,by rw [hL]; exact (hf.at_point.differentiableAt (by simp)).hasFDerivAt⟩

lemma inverse (hf : LocalChart f v) :
    ∃ b : E3 → E3, LocalChart b (f v) ∧ b (f v) = v ∧
      b ∘ f =ᶠ[𝓝 v] id ∧ f ∘ b =ᶠ[𝓝 (f v)] id := by
  obtain ⟨L,hL⟩ := hf.derivative
  let e := hf.at_point.toOpenPartialHomeomorph f hL (by simp)
  have hm : v ∈ e.source := hf.at_point.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hi : f v ∈ e.target := e.map_source hm
  have hv : e.symm (f v) = v := e.left_inv hm
  refine ⟨e.symm,⟨?_,?_⟩,hv,?_,?_⟩
  · have hc := e.continuousAt_symm hi
    rw [ContinuousAt,hv] at hc
    filter_upwards [e.open_target.mem_nhds hi,hc.eventually hf.nearby] with y hy hh
    obtain ⟨M,hM⟩ := hh.derivative
    exact e.contDiffAt_symm hy hM hh.at_point
  · have hd : HasFDerivAt e.symm L.symm.toContinuousLinearMap (f v) :=
      (hf.at_point.hasStrictFDerivAt hL (by simp)).to_localInverse.hasFDerivAt
    exact ⟨L.symm,hd.fderiv.symm⟩
  · filter_upwards [e.open_source.mem_nhds hm] with x hx
    exact e.left_inv hx
  filter_upwards [e.open_target.mem_nhds hi] with x hx
  exact e.right_inv hx

end LocalChart

def Coordinates (A : Atlas I X) (F : E3 → X) (v : E3) : Prop :=
  ∃ i f, LocalChart f v ∧ f v ∈ (A.patch i).source ∧ F =ᶠ[𝓝 v] A.patch i ∘ f

namespace Coordinates

lemma continuous (h : Coordinates A F v) : ContinuousAt F v := by
  obtain ⟨i,f,hf,hp,he⟩ := h
  exact ((A.patch i).continuousAt hp |>.comp hf.at_point.continuousAt).congr he.symm

lemma nearby (h : Coordinates A F v) : ∀ᶠ z in 𝓝 v, Coordinates A F z := by
  obtain ⟨i,f,hf,hp,he⟩ := h
  filter_upwards [hf.nearby,hf.at_point.continuousAt ((A.patch i).open_source.mem_nhds hp),
    eventually_eventually_nhds.mpr he] with z hz hz' he'
  exact ⟨i,f,hz,hz',he'⟩

lemma congr (h : Coordinates A F v) (he : H =ᶠ[𝓝 v] F) : Coordinates A H v :=
  let ⟨i,f,hf,hp,h'⟩ := h
  ⟨i,f,hf,hp,he.trans h'⟩

lemma comp (h : Coordinates A F (f v)) (hf : LocalChart f v) : Coordinates A (F ∘ f) v := by
  obtain ⟨i,k,hk,hp,he⟩ := h
  exact ⟨i,k ∘ f,hk.comp hf,hp,he.comp_tendsto hf.at_point.continuousAt⟩

lemma in_chart (h : Coordinates A F v) (hi : F v ∈ (A.patch i).target) :
    LocalChart ((A.patch i).symm ∘ F) v := by
  obtain ⟨j,f,hf,hp,he⟩ := h
  have hm : f v ∈ A.overlap j i := ⟨hp,by rwa [he.self_of_nhds] at hi⟩
  exact ((LocalChart.change hm).comp hf).congr (he.fun_comp (A.patch i).symm)

lemma interior (h : Coordinates A F v) : F v ∉ A.boundary := by
  obtain ⟨i,f,_,hp,he⟩ := h
  rw [he.self_of_nhds]
  exact A.interior i ((A.patch i).map_source hp)

lemma inverse (h : Coordinates A F v) :
    ∃ b : X → E3, b (F v) = v ∧ ContinuousAt b (F v) ∧ b ∘ F =ᶠ[𝓝 v] id ∧
      F ∘ b =ᶠ[𝓝 (F v)] id ∧
      ∀ {H : E3 → X} {w : E3}, Coordinates A H w → H w = F v → LocalChart (b ∘ H) w := by
  obtain ⟨i,hi⟩ := A.cover _ h.interior
  let e := A.patch i
  obtain ⟨g,hg,hv,h₁,h₂⟩ := (h.in_chart hi).inverse
  have hc : ContinuousAt (g ∘ e.symm) (F v) :=
    (show ContinuousAt g (e.symm (F v)) from hg.at_point.continuousAt).comp
      (e.continuousAt_symm hi)
  refine ⟨g ∘ e.symm,hv,hc,h₁,?_,?_⟩
  · have hu : ∀ᶠ x in 𝓝 (F v), F ((g ∘ e.symm) x) ∈ e.target := by
      have hh : ∀ᶠ y in 𝓝 ((g ∘ e.symm) (F v)), F y ∈ e.target := by
        rw [show (g ∘ e.symm) (F v) = v from hv]
        exact h.continuous (e.open_target.mem_nhds hi)
      exact hc.eventually hh
    filter_upwards [hu,e.open_target.mem_nhds hi,(e.continuousAt_symm hi).eventually h₂] with x hx hx' he
    exact e.symm.injOn hx hx' he
  intro H w hH hw
  have hi' := hH.in_chart (show H w ∈ (A.patch i).target by rwa [hw])
  exact LocalChart.comp (show LocalChart g (((A.patch i).symm ∘ H) w) by
    rw [Function.comp_apply,hw]; exact hg) hi'

end Coordinates

end StationaryEnds.Completeness.Full
