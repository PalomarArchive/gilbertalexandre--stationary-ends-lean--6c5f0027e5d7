module

public import StationaryEnds.Completeness.AmbientModel

/-!
# Stationary metric changes in product coordinates

The spacetime transition keeps time fixed. Its differential carries the
metric by pullback and fixes the stationary vector, so both the energy
and the stationary momentum are independent of the chart.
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
  {a b s t : ℝ} {q u : ℝ → E3} {x y : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

def productMap (f : E3 → E3) (z : Event) : Event := (z.1,f z.2)

def productCoord (φ : X → E3) (z : ℝ × X) : Event := (z.1,φ z.2)

def patchCoord (A : Atlas I X) (i : I) : ℝ × X → Event := productCoord (A.patch i).symm

variable {f : E3 → E3} {z : Event}

lemma product_smooth (h : ContDiffAt ℝ ∞ f z.2) :
    ContDiffAt ℝ ∞ (productMap f) z :=
  contDiffAt_fst.prodMk (h.comp z contDiffAt_snd)

lemma product_derivative (h : ContDiffAt ℝ ∞ f z.2) (u : Event) :
    fderiv ℝ (productMap f) z u = (u.1, fderiv ℝ f z.2 u.2) := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ E3).hasFDerivAt.prodMk
    (((h.differentiableAt (by simp)).hasFDerivAt).comp z
      (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv u

lemma product_regular (h : LocalChart f z.2) :
    Function.Surjective (fderiv ℝ (productMap f) z) := by
  intro w
  obtain ⟨u,hu⟩ := h.regular.surjective w.2
  exact ⟨(w.1,u),by rw [product_derivative h.at_point]; exact Prod.ext rfl hu⟩

lemma product_time (h : ContDiffAt ℝ ∞ f z.2) :
    fderiv ℝ (productMap f) z Spacetime.time = Spacetime.time := by
  rw [product_derivative h]
  simp [Spacetime.time]

def Pulls (B C : Event → Bil) (H : Event → Event) (z : Event) :=
  ∀ u w : Event, B z u w = C (H z) (fderiv ℝ H z u) (fderiv ℝ H z w)

lemma Compatible.spacetime (h : Compatible S φ g N α U)
    (hv : z.2 ∈ (A.patch i).source) (hz : A.patch i z.2 ∈ U) :
    Pulls (S.spacetime i) (Spacetime.metric g N α) (productMap (φ ∘ A.patch i)) z := by
  have hf := (h.regular i z.2 hv hz).at_point
  have he : S.lapse i z.2 = N (φ (A.patch i z.2)) :=
    h.norm _ hz (A.interior _ ((A.patch i).map_source hv))
  intro u w
  rw [product_derivative hf,product_derivative hf]
  simp only [ProductMetric.spacetime,metric_apply,clock_apply,rest,productMap,
    Function.comp_apply,he,h.shift i _ hv hz,h.metric i _ hv hz,pullForm_apply,smul_apply]


lemma Compatible.pulls (h : Compatible S φ g N α U) (ho : IsOpen U)
    (hv : z.2 ∈ (A.patch i).source) (hz : A.patch i z.2 ∈ U) :
    ∀ᶠ y in 𝓝 z,
      Pulls (S.spacetime i) (Spacetime.metric g N α) (productMap (φ ∘ A.patch i)) y := by
  have hc := (A.patch i).continuousAt hv
  have hd : ContinuousAt (@Prod.snd ℝ E3) z := continuousAt_snd
  filter_upwards [hd ((A.patch i).open_source.mem_nhds hv),
    hd (hc (ho.mem_nhds hz))] with y hy hy'
  exact h.spacetime hy hy'

lemma Model.equal_near (M : Model S x) (he : M.coord = (A.patch i).symm)
    (hv : z.2 ∈ (A.patch i).source) (hy : A.patch i z.2 ∈ M.region) :
    S.spacetime i =ᶠ[𝓝 z] Spacetime.metric M.g M.lapse M.form := by
  have hd : ContinuousAt (@Prod.snd ℝ E3) z := continuousAt_snd
  filter_upwards [hd.eventually (M.patch_near he hv hy)] with y h
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  simp only [ProductMetric.spacetime,metric_apply,clock_apply,rest,h.1,h.2.1,h.2.2]

lemma patch_model_near (S : ProductMetric G) (hv : z.2 ∈ (A.patch i).source) :
    ∃ M : Model S (A.patch i z.2), M.coord = (A.patch i).symm ∧
      S.spacetime i =ᶠ[𝓝 z] Spacetime.metric M.g M.lapse M.form := by
  obtain ⟨M,he,_⟩ := patch_model_exists S ((A.patch i).map_source hv)
  exact ⟨M,he,M.equal_near he hv M.contains⟩

lemma ProductMetric.smooth_space (S : ProductMetric G) (hv : z.2 ∈ (A.patch i).source) :
    ContDiffAt ℝ ∞ (S.spacetime i) z := by
  obtain ⟨M,_,hM⟩ := patch_model_near S hv
  exact M.field.smooth_metric.contDiffAt.congr_of_eventuallyEq hM

lemma ProductMetric.symm (S : ProductMetric G) (hv : z.2 ∈ (A.patch i).source)
    (u w : Event) : S.spacetime i z u w = S.spacetime i z w u := by
  obtain ⟨M,_,hM⟩ := patch_model_near S hv
  rw [hM.self_of_nhds,M.field.symm]

end StationaryEnds.Completeness.Full
