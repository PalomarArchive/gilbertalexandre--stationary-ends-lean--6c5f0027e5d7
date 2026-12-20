module

public import StationaryEnds.Completeness.SegmentTube
public import StationaryEnds.Completion.StraightenedMetric

/-!
# Pulling the metric into the tube

On the open regular locus the pullback is independent of the chosen
chart and smooth and positive. A complete Euclidean metric can agree
with this pullback on a neighborhood of any compact subset of that
locus.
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


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

namespace Riemannian

def inPatch (G : Riemannian A) (F : E3 → X) (i : I) :=
  pullForm (G.form i) ((A.patch i).symm ∘ F)

def pulled (G : Riemannian A) (F : E3 → X) (v : E3) :=
  open scoped Classical in
  if h : Coordinates A F v then G.inPatch F (A.cover _ h.interior).choose v else flatMetric

lemma patch_unique (G : Riemannian A) (h : Coordinates A F v)
    (hi : F v ∈ (A.patch i).target) (hj : F v ∈ (A.patch j).target) :
    G.inPatch F i v = G.inPatch F j v := by
  let f := (A.patch i).symm ∘ F
  let k := (A.patch j).symm ∘ F
  have hm : f v ∈ A.overlap i j := ⟨(A.patch i).map_target hi,by
    change A.patch i ((A.patch i).symm (F v)) ∈ (A.patch j).target
    rwa [(A.patch i).right_inv hi]⟩
  have he : k =ᶠ[𝓝 v] A.change i j ∘ f := by
    filter_upwards [h.continuous ((A.patch i).open_target.mem_nhds hi)] with z hz
    simp only [k,Atlas.change,Function.comp_apply,f,(A.patch i).right_inv hz]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((Atlas.change_smooth hm).differentiableAt (by simp))
    ((h.in_chart hi).at_point.differentiableAt (by simp))] at hd
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  change G.form i (f v) (fderiv ℝ f v u) (fderiv ℝ f v w) =
    G.form j (k v) (fderiv ℝ k v u) (fderiv ℝ k v w)
  rw [G.change i j _ hm,hd,he.self_of_nhds]
  rfl

lemma pulled_eq (G : Riemannian A) (h : Coordinates A F v) (hi : F v ∈ (A.patch i).target) :
    G.pulled F v = G.inPatch F i v := by
  rw [pulled,dite_eq_left h]
  exact G.patch_unique h (A.cover _ h.interior).choose_spec hi

lemma pulled_eventually (G : Riemannian A) (h : Coordinates A F v)
    (hi : F v ∈ (A.patch i).target) :
    G.pulled F =ᶠ[𝓝 v] G.inPatch F i := by
  filter_upwards [h.nearby,h.continuous ((A.patch i).open_target.mem_nhds hi)] with z hz hm
  exact G.pulled_eq hz hm

set_option synthInstance.maxHeartbeats 200000 in
lemma flip_smooth {b : E3 → Bil3} (hb : ContDiffAt ℝ ∞ b v) :
    ContDiffAt ℝ ∞ (fun z => (b z).flip) v := by
  have hf : ContDiff ℝ ∞ (fun L : Bil3 => L.flip) := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
    exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  exact hf.contDiffAt.comp _ hb

lemma smooth_pulled (G : Riemannian A) (h : Coordinates A F v) :
    ContDiffAt ℝ ∞ (G.pulled F) v := by
  obtain ⟨i,hi⟩ := A.cover _ h.interior
  let f := (A.patch i).symm ∘ F
  have hf := (h.in_chart hi).at_point
  have hg := (G.smooth i _ ((A.patch i).map_target hi)).comp v hf
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) v := hf.fderiv_right (by simp)
  exact (flip_smooth ((flip_smooth (hg.clm_comp hd)).clm_comp hd)).congr_of_eventuallyEq
    (G.pulled_eventually h hi)

lemma symm_pulled (G : Riemannian A) (h : Coordinates A F v) (u w : E3) :
    G.pulled F v u w = G.pulled F v w u := by
  obtain ⟨i,hi⟩ := A.cover _ h.interior
  rw [G.pulled_eq h hi,inPatch,pullForm_apply,pullForm_apply]
  exact G.symm i _ ((A.patch i).map_target hi) _ _

lemma pos_pulled (G : Riemannian A) (h : Coordinates A F v) (u : E3) (hu : u ≠ 0) :
    0 < G.pulled F v u u := by
  obtain ⟨i,hi⟩ := A.cover _ h.interior
  rw [G.pulled_eq h hi,inPatch,pullForm_apply]
  apply G.pos i _ ((A.patch i).map_target hi)
  exact (h.in_chart hi).regular.injective.ne (show u ≠ 0 from hu) |>.trans_eq (map_zero _)

end Riemannian

structure Matches (G : Riemannian A) (F : E3 → X) (g : E3 → Bil3) (v : E3) : Prop where
  chart : Coordinates A F v
  metric : g =ᶠ[𝓝 v] G.pulled F

lemma Matches.nearby (h : Matches G F g v) :
    ∀ᶠ w in 𝓝 v, Matches G F g w := by
  filter_upwards [h.chart.nearby,eventually_eventually_nhds.mpr h.metric] with w hw he
  exact ⟨hw,he⟩

lemma Matches.patch (h : Matches G F g v) (hi : F v ∈ (A.patch i).target) :
    g =ᶠ[𝓝 v] pullForm (G.form i) ((A.patch i).symm ∘ F) :=
  h.metric.trans (G.pulled_eventually h.chart hi)

theorem extend_chart (G : Riemannian A) {K : Set E3} (hK : IsCompact K)
    (h : ∀ v ∈ K, Coordinates A F v) :
    ∃ (g : E3 → Bil3) (_ : MetricConnection g), Coercive g ∧ ∀ v ∈ K, Matches G F g v := by
  let U := {v | Coordinates A F v}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hv => Coordinates.nearby hv
  obtain ⟨g,C,hc,he⟩ := extend_metric hK ho (fun _ hv => h _ hv)
    (fun _ hv => G.smooth_pulled hv) (fun _ hv => G.symm_pulled hv)
    (fun _ hv => G.pos_pulled hv)
  exact ⟨g,C,hc,fun _ hv => ⟨h _ hv,he _ hv⟩⟩

end StationaryEnds.Completeness.Full
