module

public import StationaryEnds.Completeness.AffineCovariance

/-!
# Geodesics in one chart and every chart

The affine equation is local. A test at a point asks for a single
admissible chart on a small open parameter interval. The transformation
law then gives the equation in every compatible chart, including the
smooth extensions at a boundary point.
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

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event}

def Solves (B : Event → Bil) (r : ℝ → Event) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, AffineAt B r (deriv r) s

def GeoAt (S : ProductMetric G) (c : ℝ → ℝ × X) (t : ℝ) : Prop :=
  ∃ i, (∀ᶠ s in 𝓝 t, (c s).2 ∈ (A.patch i).target) ∧
    Solves (S.spacetime i) (patchCoord A i ∘ c) t

def state (r : ℝ → Event) (t : ℝ) : Spacetime.State := (r t,deriv r t)

def constants (B : Event → Bil) (r : ℝ → Event) (t : ℝ) :=
  (Spacetime.energy B (state r t), Spacetime.momentum B (state r t))

lemma GeoAt.eventually (h : GeoAt S c t) : ∀ᶠ s in 𝓝 t, GeoAt S c s := by
  obtain ⟨i,hi,hs⟩ := h
  filter_upwards [hi.eventually_nhds,Filter.Eventually.eventually_nhds hs] with s hs hs'
  exact ⟨i,hs,hs'⟩

lemma GeoAt.interior (h : GeoAt S c t) : (c t).2 ∉ A.boundary := by
  obtain ⟨i,hi,_⟩ := h
  exact A.interior _ hi.self_of_nhds

lemma Solves.affine {B : Event → Bil} (h : Solves B r t) : AffineAt B r (deriv r) t :=
  Filter.Eventually.self_of_nhds h

lemma Solves.near {B : Event → Bil} (h : Solves B r t) : ∀ᶠ s in 𝓝 t, Solves B r s :=
  Filter.Eventually.eventually_nhds h

lemma Solves.congr {B B' : Event → Bil} {r' : ℝ → Event} (h : Solves B r t)
    (hb : B =ᶠ[𝓝 (r t)] B') (hr : r =ᶠ[𝓝 t] r') : Solves B' r' t := by
  have hh := h.affine.tangent.continuousAt.eventually hb.eventually_nhds
  filter_upwards [h.near,hh,hr.eventually_nhds] with s hs hB he
  exact affine_congr hs.affine hB he (Filter.EventuallyEq.deriv he)

def fromPatch (A : Atlas I X) (i : I) (z : Event) : ℝ × X := (z.1,A.patch i z.2)

lemma fromPatch_inverse (hy : (c t).2 ∈ (A.patch i).target) :
    fromPatch A i (patchCoord A i (c t)) = c t :=
  Prod.ext rfl ((A.patch i).right_inv hy)

lemma GeoAt.continuous (h : GeoAt S c t) : ContinuousAt c t := by
  obtain ⟨i,hi,hs⟩ := h
  have hc := hs.affine.tangent.continuousAt
  have hp := (A.patch i).continuousAt ((A.patch i).map_target hi.self_of_nhds)
  have he : ContinuousAt (fromPatch A i ∘ patchCoord A i ∘ c) t :=
    hc.fst.prodMk (hp.comp (f := fun s => ((patchCoord A i ∘ c) s).2) hc.snd)
  exact he.congr (hi.mono fun s h => fromPatch_inverse h)

lemma patch_mapped (ht : (c t).2 ∈ (A.patch i).target) (hu : (c t).2 ∈ U) :
    A.patch i ((patchCoord A i ∘ c) t).2 ∈ U := by
  change A.patch i ((A.patch i).symm (c t).2) ∈ U
  rwa [(A.patch i).right_inv ht]

lemma Compatible.push (h : Compatible S φ g N α U) (ho : IsOpen U)
    (hu : (c t).2 ∈ U) (hi : ∀ᶠ s in 𝓝 t, (c s).2 ∈ (A.patch i).target)
    (hc : ContinuousAt c t) (ha : Solves (S.spacetime i) (patchCoord A i ∘ c) t)
    (hs : ContDiffAt ℝ ∞ (Spacetime.metric g N α) (productCoord φ (c t)))
    (hsy : ∀ u w, Spacetime.metric g N α (productCoord φ (c t)) u w =
      Spacetime.metric g N α (productCoord φ (c t)) w u) :
    AffineAt (Spacetime.metric g N α) (productCoord φ ∘ c) (deriv (productCoord φ ∘ c)) t ∧
      constants (Spacetime.metric g N α) (productCoord φ ∘ c) t =
        constants (S.spacetime i) (patchCoord A i ∘ c) t := by
  let f := φ ∘ A.patch i
  let r := patchCoord A i ∘ c
  let H := productMap f
  have hv : ∀ᶠ s in 𝓝 t, (r s).2 ∈ (A.patch i).source :=
    hi.mono fun _ h' => (A.patch i).map_target h'
  have hu' : ∀ᶠ s in 𝓝 t, A.patch i (r s).2 ∈ U :=
    (hi.and (hc.snd.eventually (eventually_mem_set.mpr (ho.mem_nhds hu)))).mono
      fun _ h' => patch_mapped h'.1 h'.2
  have he : H ∘ r =ᶠ[𝓝 t] productCoord φ ∘ c :=
    hi.mono fun s hs' => congrArg (productCoord φ) (fromPatch_inverse hs')
  have ht : H (r t) = productCoord φ (c t) := he.self_of_nhds
  have hd : pushVelocity H r (deriv r) =ᶠ[𝓝 t] deriv (productCoord φ ∘ c) := by
    refine EventuallyEq.trans ?_ he.deriv
    filter_upwards [ha.near,hv,hu'] with s h' hv' hu''
    have hsm : ContDiffAt ℝ ∞ H (r s) := product_smooth (h.regular i _ hv' hu'').at_point
    exact ((hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      h'.affine.tangent).deriv.symm
  rw [← ht] at hs hsy
  have hf := h.regular i _ hv.self_of_nhds hu'.self_of_nhds
  have hp : ∀ᶠ y in 𝓝 (r t), Pulls (S.spacetime i) (Spacetime.metric g N α) H y :=
    h.pulls ho hv.self_of_nhds hu'.self_of_nhds
  have hh := push_affine ha.affine hp (product_smooth hf.at_point)
    (S.smooth_space hv.self_of_nhds) hs hsy (product_regular hf)
  refine ⟨affine_congr hh EventuallyEq.rfl he hd,?_⟩
  have htime : fderiv ℝ H (r t) Spacetime.time = Spacetime.time := product_time hf.at_point
  change constants _ _ _ = constants _ r _
  simp only [constants,state,Spacetime.energy,Spacetime.momentum,← he.self_of_nhds,
    ← hd.self_of_nhds,pushVelocity]
  rw [hp.self_of_nhds _ _,hp.self_of_nhds _ _,htime]
  rfl

lemma GeoAt.chart (h : GeoAt S c t) (hi : (c t).2 ∈ (A.patch i).target) :
    AffineAt (S.spacetime i) (patchCoord A i ∘ c) (deriv (patchCoord A i ∘ c)) t := by
  have hc := h.continuous
  obtain ⟨j,hj,ha⟩ := h
  have hv : (patchCoord A i (c t)).2 ∈ (A.patch i).source := (A.patch i).map_target hi
  exact ((patchData S hi).compatible.push (A.patch i).open_target hi hj hc ha
    (S.smooth_space hv) (S.symm hv)).1

lemma GeoAt.solves (h : GeoAt S c t) (hi : (c t).2 ∈ (A.patch i).target) :
    Solves (S.spacetime i) (patchCoord A i ∘ c) t := by
  filter_upwards [h.eventually,h.continuous.snd ((A.patch i).open_target.mem_nhds hi)] with s hs hs'
  exact hs.chart hs'

lemma GeoAt.constant_chart (h : GeoAt S c t)
    (hi : (c t).2 ∈ (A.patch i).target) (hj : (c t).2 ∈ (A.patch j).target) :
    constants (S.spacetime i) (patchCoord A i ∘ c) t =
      constants (S.spacetime j) (patchCoord A j ∘ c) t := by
  have hc := h.continuous
  have hv : (patchCoord A i (c t)).2 ∈ (A.patch i).source := (A.patch i).map_target hi
  exact ((patchData S hi).compatible.push (A.patch i).open_target hi
    (hc.snd.eventually (eventually_mem_set.mpr ((A.patch j).open_target.mem_nhds hj)))
    hc (h.solves hj) (S.smooth_space hv) (S.symm hv)).2

def Model.metric (M : Model S x) := Spacetime.metric M.g M.lapse M.form

def Model.path (M : Model S x) (c : ℝ → ℝ × X) := productCoord M.coord ∘ c

lemma GeoAt.model (h : GeoAt S c t) (M : Model S x) (hm : (c t).2 ∈ M.region) :
    AffineAt M.metric (M.path c) (deriv (M.path c)) t := by
  have hc := h.continuous
  obtain ⟨j,hj,ha⟩ := h
  exact (M.compatible.push M.open_region hm hj hc ha M.field.smooth_metric.contDiffAt
    (M.field.symm _)).1

lemma GeoAt.constant_model (h : GeoAt S c t) (M : Model S x) (hm : (c t).2 ∈ M.region)
    (hi : (c t).2 ∈ (A.patch i).target) :
    constants M.metric (M.path c) t = constants (S.spacetime i) (patchCoord A i ∘ c) t := by
  have hc := h.continuous
  exact (M.compatible.push M.open_region hm
    (hc.snd.eventually (eventually_mem_set.mpr ((A.patch i).open_target.mem_nhds hi)))
    hc (h.solves hi) M.field.smooth_metric.contDiffAt (M.field.symm _)).2

end StationaryEnds.Completeness.Full
