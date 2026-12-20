module

public import StationaryEnds.Completeness.HorizontalTime

/-!
# Lifting an escaping rest-space geodesic

In an arbitrary chart, a local rest-space geodesic agrees with a
geodesic of a coercive auxiliary metric. The equality of connections
and the horizontal time derivative give the spacetime Euler equation
there. Escape precludes even a continuous endpoint.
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

variable [T2Space X] [PreconnectedSpace X]
variable {γ : ℝ → Point S.restSpace D}

variable {τ : ℝ → ℝ}

def horizontalPath (γ : ℝ → Point S.restSpace D) (τ : ℝ → ℝ) (t : ℝ) :=
  (τ t,(γ t).val)

lemma solves_of_velocity {B : Event → Bil} {r u : ℝ → Event}
    (h : ∀ᶠ s in 𝓝 t, AffineAt B r u s) : Solves B r t := by
  have he : deriv r =ᶠ[𝓝 t] u := h.mono fun _ hs => hs.tangent.deriv
  filter_upwards [h,he.eventually_nhds] with s hs hu
  exact affine_congr hs EventuallyEq.rfl EventuallyEq.rfl (Filter.EventuallyEq.symm hu)

omit [T2Space X] [PreconnectedSpace X] in
lemma Model.rest_near (M : Model S x) (he : M.coord = (A.patch i).symm)
    (hv : v ∈ (A.patch i).source) (hy : A.patch i v ∈ M.region) :
    Spacetime.rest M.g M.lapse =ᶠ[𝓝 v] S.restSpace.form i := by
  filter_upwards [M.patch_near he hv hy,(A.patch i).open_source.mem_nhds hv] with y h hy'
  rw [S.rest_eq i hy',Spacetime.rest,Spacetime.rest,h.1,h.2.1]

lemma UnitArc.lift_affine (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hτ : HorizontalTime S γ b τ) :
    GeoAt S (horizontalPath γ τ) t := by
  obtain ⟨i,hi⟩ := A.cover _ (D.outside ((outside_iff _).mpr hn))
  obtain ⟨M,he,_⟩ := patch_model_exists S hi
  have hv : inPatch γ i t ∈ (A.patch i).source := (A.patch i).map_target hi
  have hy : A.patch i (inPatch γ i t) ∈ M.region := by
    rw [inPatch,(A.patch i).right_inv hi]
    exact M.contains
  obtain ⟨g,C,hc,_,hC⟩ := auxiliary_metric M.field.restConnection
    (isCompact_singleton (x := inPatch γ i t))
  have hh := hC _ rfl
  obtain ⟨q,u,hq,hq',hme⟩ := h.rest_line ht hn hi C hc (hh.trans (M.rest_near he hv hy))
  rw [← hq'.self_of_nhds] at hv hy hh
  have hf := M.patch_near he hv hy
  have hd : ∀ᶠ s in 𝓝 t, AffineAt M.metric (lifted τ q) (horizontal M.form q u) s := by
    have hq₀ := (hq.tangent t).continuousAt
    filter_upwards [hme,hq'.deriv,hq'.symm,hq₀.eventually hf,
      hq₀.eventually hh.eventually_nhds,isOpen_Ioo.mem_nhds ht] with s hs hs' he' hf' hc' hs₀
    apply M.field.horizontal_affine (hq.tangent _)
    · have hΓ := connection_agrees M.field.restConnection C hc'
      rw [← hΓ]
      exact hq.motion s
    have hi' : (γ s).val ∈ (A.patch i).target := by
      rw [← hs.2]
      exact (A.patch i).map_source hs.1
    have hw := hτ s hs₀ i hi'
    rw [timeRate,he',← hs',(hq.tangent s).deriv,hf'.2.2] at hw
    exact hw
  refine ⟨i,(h.coords ht hn hi).2,?_⟩
  apply (solves_of_velocity hd).congr (M.equal_near he hv hy).symm
  filter_upwards [hq'] with s hs
  exact Prod.ext rfl hs

theorem UnitArc.lift (h : UnitArc γ (Ioc 0 b)) (hb : 0 < b)
    (hn : ∀ t ∈ Ioc (0:ℝ) b, γ t ≠ base S.restSpace D) :
    ∃ τ, Geodesic S (horizontalPath γ τ) b := by
  obtain ⟨τ,hτ⟩ := h.horizontal_time hb hn
  exact ⟨τ,fun t ht => h.lift_affine ht (hn _ (Ioo_subset_Ioc_self ht)) hτ⟩

variable [LocallyCompactSpace X]

theorem ProductMetric.rest_complete (S : ProductMetric G) (D : Core A)
    (ha : AffineComplete S) : Complete S.restSpace := by
  apply (complete_iff_proper S.restSpace D).mpr
  by_contra hn
  obtain ⟨b,γ,hb,hγ,h₀,hesc⟩ := incomplete_arc (intermediate S.restSpace D)
    (base S.restSpace D) hn
  obtain ⟨τ,hτ⟩ := hγ.lift hb h₀
  obtain ⟨z,hz,_⟩ := (ha 0 b hb _ hτ).1
  have ht : Tendsto (fun t => (γ t).val) (𝓝[>] (0:ℝ)) (𝓝 z.2) := by
    simpa only [zero_add,horizontalPath] using hz.snd_nhds
  exact ht.not_tendsto (disjoint_nhds_cocompact _) (val_cocompact.comp hesc)

theorem ProductMetric.affine_iff (S : ProductMetric G) (D : Core A)
    (hs : SmoothBoundary S) : AffineComplete S ↔ Complete G :=
  ⟨fun h => (S.rest_iff D).mp (S.rest_complete D h),S.affine_complete D hs⟩

end StationaryEnds.Completeness.Full
