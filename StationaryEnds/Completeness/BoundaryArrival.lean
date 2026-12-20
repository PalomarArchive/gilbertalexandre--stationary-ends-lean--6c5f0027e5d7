module

public import StationaryEnds.Completeness.PhaseContinuation

/-!
# Spacetime completeness up to the boundary

At each finite end of an arbitrary affine interval the full event
has a limit. If that limit is interior, the geodesic extends across
the endpoint in the given spacetime. At a boundary point it admits a
two-sided affine continuation in each smooth ambient model.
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

def Arrives (S : ProductMetric G) (c : ℝ → ℝ × X) : Prop :=
  ∃ z : ℝ × X, Tendsto c (𝓝[>] (0:ℝ)) (𝓝 z) ∧
    (z.2 ∈ A.boundary ∨ ∃ d : ℝ → ℝ × X, d 0 = z ∧ GeoAt S d 0 ∧ d =ᶠ[𝓝[>] (0:ℝ)] c)

def AffineComplete (S : ProductMetric G) : Prop :=
  ∀ a b : ℝ, a < b → ∀ c : ℝ → ℝ × X, (∀ t ∈ Ioo a b, GeoAt S c t) →
    Arrives S (fun t => c (a+t)) ∧ Arrives S (fun t => c (b-t))

lemma GeoAt.change_time {f : ℝ → ℝ} {k : ℝ}
    (h : GeoAt S c (f t)) (hf : ∀ r, HasDerivAt f k r) :
    GeoAt S (c ∘ f) t := by
  obtain ⟨i,hi,ha⟩ := h
  have hc := (hf t).continuousAt
  let q := patchCoord A i ∘ c
  let u := fun s => k • deriv q (f s)
  have hs : ∀ᶠ s in 𝓝 t, AffineAt (S.spacetime i) q (deriv q) (f s) := hc.eventually ha
  have he : deriv (q ∘ f) =ᶠ[𝓝 t] u :=
    hs.mono fun s hs' => (hs'.tangent.scomp s (hf s)).deriv
  refine ⟨i,hc.eventually hi,?_⟩
  filter_upwards [hs,he.eventually_nhds] with s hs' he'
  refine affine_congr (u := u) (q := q ∘ f) ?_ EventuallyEq.rfl EventuallyEq.rfl
    (Filter.EventuallyEq.symm he')
  refine ⟨hs'.tangent.scomp s (hf s),
    (hs'.velocity.comp s (hf s).differentiableAt).const_smul k,fun w => ?_⟩
  have hw := ((hs'.euler w).scomp s (hf s)).const_smul k
  simp only [Function.comp_def,u,map_smul,smul_apply,smul_eq_mul] at hw ⊢
  convert hw using 1
  ring

lemma Solves.event_limit {B : Event → Bil} (h : Solves B r 0) (M : Model S x)
    (he : r =ᶠ[𝓝[>] (0:ℝ)] M.path c)
    (hx : Tendsto (fun t => (c t).2) (𝓝[>] (0:ℝ)) (𝓝 x)) :
    Tendsto c (𝓝[>] (0:ℝ)) (𝓝 ((r 0).1,x)) ∧ (r 0).2 = M.coord x := by
  have ht : Tendsto (M.path c) (𝓝[>] (0:ℝ)) (𝓝 (r 0)) :=
    (h.affine.tangent.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))).congr' he
  refine ⟨ht.fst_nhds.prodMk_nhds hx,tendsto_nhds_unique ht.snd_nhds ?_⟩
  exact (M.continuous.continuousAt (M.open_region.mem_nhds M.contains)).tendsto.comp hx

lemma Solves.back_to_patch (M : Model S x) (h : Solves M.metric r 0)
    (he : M.coord = (A.patch i).symm) (hx : x ∈ (A.patch i).target)
    (h₀ : (r 0).2 = M.coord x) :
    GeoAt S (fromPatch A i ∘ r) 0 ∧ (fromPatch A i ∘ r) 0 = ((r 0).1,x) := by
  have hv : (r 0).2 ∈ (A.patch i).source := by
    rw [h₀,he]
    exact (A.patch i).map_target hx
  have hz : A.patch i (r 0).2 = x := by rw [h₀,he,(A.patch i).right_inv hx]
  have hu : A.patch i (r 0).2 ∈ M.region := hz.symm ▸ M.contains
  have hh := h.affine.tangent.continuousAt.snd.eventually (eventually_mem_set.mpr
    ((A.patch i).open_source.mem_nhds hv))
  refine ⟨⟨i,hh.mono (fun _ ht => (A.patch i).map_source ht),?_⟩,Prod.ext rfl hz⟩
  apply h.congr (M.equal_near he hv hu).symm
  filter_upwards [hh] with t ht
  exact Prod.ext rfl ((A.patch i).left_inv ht).symm

variable [LocallyCompactSpace X]

lemma Geodesic.arrives_with_limit (h : Geodesic S c b) (hb : 0 < b)
    (hs : SmoothBoundary S) (hx : Tendsto (fun t => (c t).2) (𝓝[>] (0:ℝ)) (𝓝 x)) :
    Arrives S c := by
  by_cases hh : x ∈ A.boundary
  · obtain ⟨M⟩ := model_exists hs x
    obtain ⟨r,he,h'⟩ := h.continue_model hb M hx
    exact ⟨_,(h'.event_limit M he hx).1,Or.inl hh⟩
  obtain ⟨i,hi⟩ := A.cover _ hh
  obtain ⟨M,hM,_⟩ := patch_model_exists S hi
  obtain ⟨r,he,h'⟩ := h.continue_model hb M hx
  obtain ⟨ht,h₀⟩ := h'.event_limit M he hx
  obtain ⟨hu,hu'⟩ := h'.back_to_patch M hM hi h₀
  refine ⟨_,ht,Or.inr ⟨_,hu',hu,?_⟩⟩
  filter_upwards [he,hx ((A.patch i).open_target.mem_nhds hi)] with t ht' hi'
  rw [Function.comp_apply,ht',Model.path,Function.comp_apply,hM]
  exact fromPatch_inverse hi'

variable [T2Space X] [PreconnectedSpace X]

theorem Geodesic.arrives (h : Geodesic S c b) (D : Core A) (hb : 0 < b)
    (hs : SmoothBoundary S) (hc : Complete G) : Arrives S c := by
  obtain ⟨x,hx⟩ := h.spatial_cluster D hc hb
  obtain ⟨M⟩ := model_exists hs x
  obtain ⟨p,hp⟩ := h.conserved hb
  exact h.arrives_with_limit hb hs (h.spatial_limit hp M hb hx)

theorem ProductMetric.affine_complete (S : ProductMetric G) (D : Core A)
    (hs : SmoothBoundary S) (hc : Complete G) : AffineComplete S := by
  intro a b hab c h
  constructor
  · apply Geodesic.arrives (b := b-a) _ D (sub_pos.mpr hab) hs hc
    intro t ht
    have ht' : a+t ∈ Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (h _ ht').change_time (f := fun s => a+s)
      (fun s => (hasDerivAt_id' s).const_add a)
  apply Geodesic.arrives (b := b-a) _ D (sub_pos.mpr hab) hs hc
  intro t ht
  have ht' : b-t ∈ Ioo a b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact (h _ ht').change_time (f := fun s => b-s)
    (fun s => (hasDerivAt_id' s).const_sub b)

end StationaryEnds.Completeness.Full
