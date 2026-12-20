module

public import StationaryEnds.Completeness.BoundaryArrival
public import StationaryEnds.Completeness.AtlasHorizontalLift

/-!
# Local geodesics with prescribed initial data

At each interior event, every chart velocity is realized by a unique
affine geodesic germ. This makes the quantification over affine
intervals independent of any existence hypothesis.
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

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

variable {z : ℝ × X} {d : ℝ → ℝ × X}

lemma Model.solution (M : Model S x) (z v : Event) :
    ∃ r : ℝ → Event, r 0 = z ∧ deriv r 0 = v ∧ Solves M.metric r 0 := by
  have h : ContDiffAt ℝ 1 (Spacetime.spray M.metric) (z,v) :=
    M.field.smooth_spray.contDiffAt.of_le (by simp)
  obtain ⟨Z,hZ,ε,hε,hd⟩ :=
    h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hi : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), AffineAt M.metric (fun s => (Z s).1) (fun s => (Z s).2) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht
    exact of_spray_curve (hd t ht) M.field.smooth_metric (M.field.invertible _)
  exact ⟨_,congrArg Prod.fst hZ,hs.self_of_nhds.tangent.deriv.trans (congrArg Prod.snd hZ),
    solves_of_velocity hs⟩

theorem ProductMetric.geo_exists (S : ProductMetric G)
    (hi : z.2 ∈ (A.patch i).target) (u : Event) :
    ∃ c : ℝ → ℝ × X, c 0 = z ∧ deriv (patchCoord A i ∘ c) 0 = u ∧ GeoAt S c 0 := by
  obtain ⟨M,hM,_⟩ := patch_model_exists S hi
  obtain ⟨r,hr,hv,hs⟩ := M.solution (patchCoord A i z) u
  have h₀ : (r 0).2 = M.coord z.2 := by rw [hr,hM]; rfl
  obtain ⟨hg,he⟩ := hs.back_to_patch M hM hi h₀
  refine ⟨_,he.trans (by rw [hr]; rfl),?_,hg⟩
  have h₁ : (r 0).2 ∈ (A.patch i).source := by rw [h₀,hM]; exact (A.patch i).map_target hi
  have hh : patchCoord A i ∘ fromPatch A i ∘ r =ᶠ[𝓝 (0:ℝ)] r := by
    filter_upwards [hs.affine.tangent.continuousAt.snd
      ((A.patch i).open_source.mem_nhds h₁)] with t ht
    exact Prod.ext rfl ((A.patch i).left_inv ht)
  exact hh.deriv_eq.trans hv

lemma GeoAt.model_eventually (hc : GeoAt S c t) (M : Model S x) (hx : (c t).2 ∈ M.region) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (state (M.path c)) (Spacetime.spray M.metric
      (state (M.path c) s)) s ∧ (c s).2 ∈ M.region := by
  filter_upwards [hc.eventually,hc.continuous.snd (M.open_region.mem_nhds hx)] with s hs h'
  exact ⟨hs.model_deriv M h',h'⟩

lemma GeoAt.model_unique (hc : GeoAt S c t) (hd : GeoAt S d t)
    (M : Model S x) (hx : (c t).2 ∈ M.region) (hy : (d t).2 ∈ M.region)
    (hz : state (M.path c) t = state (M.path d) t) : c =ᶠ[𝓝 t] d := by
  have hf : ContDiffAt ℝ 1 (Spacetime.spray M.metric) (state (M.path c) t) :=
    M.field.smooth_spray.contDiffAt.of_le (by simp)
  obtain ⟨K,U,hU,hl⟩ := hf.exists_lipschitzOnWith
  have hU' := hU
  rw [hz] at hU'
  have h₁ := hc.model_eventually M hx
  have h₂ := hd.model_eventually M hy
  have he : state (M.path c) =ᶠ[𝓝 t] state (M.path d) := by
    refine ODE_solution_unique_of_eventually (v := fun _ => Spacetime.spray M.metric)
      (s := fun _ => U) (Eventually.of_forall (fun _ => hl)) ?_ ?_ hz
    · filter_upwards [h₁,h₁.self_of_nhds.1.continuousAt hU] with s hs h'
      exact ⟨hs.1,h'⟩
    filter_upwards [h₂,h₂.self_of_nhds.1.continuousAt hU'] with s hs h'
    exact ⟨hs.1,h'⟩
  filter_upwards [he,h₁,h₂] with s hs hc' hd'
  have hh : M.path c s = M.path d s := congrArg Prod.fst hs
  exact Prod.ext (congrArg (@Prod.fst ℝ E3) hh)
    (M.inj hc'.2 hd'.2 (congrArg Prod.snd hh))

theorem GeoAt.unique (hc : GeoAt S c t) (hd : GeoAt S d t)
    (hi : (c t).2 ∈ (A.patch i).target) (he : c t = d t)
    (hv : deriv (patchCoord A i ∘ c) t = deriv (patchCoord A i ∘ d) t) :
    c =ᶠ[𝓝 t] d := by
  obtain ⟨M,hM,_⟩ := patch_model_exists S hi
  refine hc.model_unique hd M M.contains (by rw [← he]; exact M.contains) ?_
  rw [Model.path,Model.path,hM,state,state,Function.comp_apply,Function.comp_apply,he]
  exact Prod.ext rfl hv

lemma GeoAt.congr (h : GeoAt S c t) (he : c =ᶠ[𝓝 t] d) : GeoAt S d t := by
  obtain ⟨i,hi,hs⟩ := h
  exact ⟨i,(he.and hi).mono (fun _ h' => h'.1 ▸ h'.2),
    hs.congr EventuallyEq.rfl (he.fun_comp (patchCoord A i))⟩

variable [T2Space X]

theorem geo_unique_on {J : Set ℝ} (hJ : IsPreconnected J)
    (hc : ∀ t ∈ J, GeoAt S c t) (hd : ∀ t ∈ J, GeoAt S d t)
    (ht : t ∈ J) (he : c =ᶠ[𝓝 t] d) : EqOn c d J := by
  let U := {s : ℝ | c =ᶠ[𝓝 s] d}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    Filter.Eventually.eventually_nhds h
  have hs : J ⊆ U := by
    refine hJ.subset_of_closure_inter_subset hu ⟨t,ht,he⟩ ?_
    intro s h
    have hf : ∃ᶠ r in 𝓝 s, c =ᶠ[𝓝 r] d := mem_closure_iff_frequently.mp h.1
    have ha := hc s h.2
    have hb := hd s h.2
    have he' : c s = d s := tendsto_nhds_unique_of_frequently_eq ha.continuous hb.continuous
      (hf.mono (fun _ h' => h'.self_of_nhds))
    obtain ⟨i,hi⟩ := A.cover _ ha.interior
    obtain ⟨M,_,_⟩ := patch_model_exists S hi
    have hx := M.contains
    have hy : (d s).2 ∈ M.region := by rw [← he']; exact hx
    apply ha.model_unique hb M hx hy
    apply tendsto_nhds_unique_of_frequently_eq (ha.model_deriv M hx).continuousAt
      (hb.model_deriv M hy).continuousAt
    refine hf.mono fun r hr => ?_
    have hh : M.path c =ᶠ[𝓝 r] M.path d := hr.fun_comp (productCoord M.coord)
    exact Prod.ext hh.self_of_nhds hh.deriv_eq
  exact fun _ h => (show c =ᶠ[𝓝 _] d from hs h).self_of_nhds

end StationaryEnds.Completeness.Full
