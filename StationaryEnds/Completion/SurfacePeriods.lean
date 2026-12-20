module

public import StationaryEnds.Completion.SurfaceRotations
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The period group is a full lattice

The projected orbits partition the connected surface into open sets.
Compactness bounds the size of representatives of all points.
Rescaling these representatives proves that the periods span the plane.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {p : Flag} {A : ChristoffelField}

namespace Development

variable (D : Development C f u S) (H : FlatPotential C f S u)
  (hp : p ∈ flags S g f) (ho : 0 < orientation f p)

include H hp

theorem open_image {U : Set Chart} (hU : IsOpen U) :
    IsOpen {x : S | x.val ∈ D.chart p '' U} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,hx⟩ ⟨z,hz,he⟩
  change D.chart p z = x at he
  subst x
  have hh := (D.open_chart H hp z).2 U (hU.mem_nhds hz)
  rw [nhdsWithin_eq_map_subtype_coe hx] at hh
  exact hh

theorem open_orbit : IsOpen {x : S | x.val ∈ range (D.chart p)} := by
  simpa only [image_univ] using D.open_image H hp isOpen_univ

theorem orbit_nhds {x : S} (hx : x.val ∈ range (D.chart p)) :
    ∀ᶠ y in 𝓝 x, y.val ∈ range (D.chart p) :=
  (D.open_orbit H hp).mem_nhds hx

include ho

theorem absorb {q : Flag} (hq : q ∈ flags S g f) (hs : 0 < orientation f q)
    {z w : Chart} (he : D.chart p z = D.chart q w) : q.1 ∈ range (D.chart p) := by
  obtain ⟨c,s,hr,ht⟩ := twist_at C (D.stays _ hp z) (D.stays _ hq w) he
    (H.unit (D.chart_mem hp z)) (D.positive H hp ho z) (D.positive H hq hs w)
  have hh := D.equivariant H (D.stays _ hp z) hr (-w)
  rw [← ht,D.add _ hq,D.add _ hp,add_neg_cancel,D.zero _ hq] at hh
  exact ⟨z + rotate c s (-w),(congrArg Prod.fst hh).symm⟩

theorem onto : range (D.chart p) = S := by
  let U : Set S := {x | x.val ∈ range (D.chart p)}
  have hU : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),D.open_orbit H hp⟩
    intro x hx
    obtain ⟨e,he,hs⟩ := H.axes x.property
    have hq : (x.val,e) ∈ flags S g f := ⟨x.property,he⟩
    have hm := D.orbit_nhds H hq (x := x) ⟨0,D.chart_zero hq⟩
    filter_upwards [hm] with y hy
    obtain ⟨w,hw⟩ := hy
    rintro ⟨z,hz⟩
    exact hx (D.absorb H hp ho hq hs (hz.trans hw.symm))
  let := isConnected_iff_connectedSpace.mp H.connected
  have hu : U = univ := hU.eq_univ ⟨⟨p.1,hp.1⟩,0,D.chart_zero hp⟩
  exact Subset.antisymm (range_subset_iff.mpr (D.chart_mem hp))
    (fun x hx => show (⟨x,hx⟩ : S) ∈ U by rw [hu]; trivial)

theorem bounded_representatives : ∃ K : ℝ, ∀ z, ∃ w, D.chart p z = D.chart p w ∧ ‖w‖ < K := by
  let U := fun r : ℝ => {x : S | x.val ∈ D.chart p '' ball 0 r}
  have hc : (univ : Set S) ⊆ ⋃ r, U r := by
    intro x _
    obtain ⟨z,hz⟩ := (D.onto H hp ho).symm.subset x.property
    exact mem_iUnion.mpr ⟨‖z‖+1,z,mem_ball.mpr (by simp),hz⟩
  have hm : Monotone U := fun _ _ h _ hx => image_mono (ball_subset_ball h) hx
  let := isCompact_iff_compactSpace.mp H.compact
  obtain ⟨K,hk⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => D.open_image H hp isOpen_ball) hc hm.directed_le
  refine ⟨K,fun z => ?_⟩
  obtain ⟨w,hw,he⟩ := hk (mem_univ (⟨D.chart p z,D.chart_mem hp z⟩ : S))
  exact ⟨w,he.symm,by simpa using hw⟩

omit H ho in
def stabilizer (hp : p ∈ flags S g f) : AddSubgroup Chart where
  carrier := {z | D.run p z = p}
  zero_mem' := D.zero _ hp
  add_mem' := by
    intro a b ha hb
    change D.run p a = p at ha
    change D.run p (a+b) = p
    rw [← D.add _ hp,ha]
    exact hb
  neg_mem' := by
    intro z hz
    change D.run p z = p at hz
    have h := D.add _ hp z (-z)
    rw [hz,add_neg_cancel,D.zero _ hp] at h
    exact h

omit H ho in
def periods (hp : p ∈ flags S g f) : Submodule ℤ Chart :=
  (D.stabilizer hp).toIntSubmodule

theorem fibers (z w : Chart) : D.chart p z = D.chart p w ↔ z-w ∈ D.periods hp := by
  change _ ↔ D.run p (z-w) = p
  constructor
  · intro he
    rw [sub_eq_add_neg,← D.add _ hp,D.frame_eq H hp ho he,D.add _ hp,
      add_neg_cancel,D.zero _ hp]
  · intro he
    have hh := D.add _ hp (z-w) w
    rw [he,sub_add_cancel] at hh
    exact congrArg Prod.fst hh.symm

omit ho in
theorem discrete : DiscreteTopology (D.periods hp) := by
  obtain ⟨U,hU,hi⟩ := (D.open_chart H hp 0).1
  apply discreteTopology_of_isOpen_singleton_zero
  apply isOpen_iff_mem_nhds.mpr
  rintro z (rfl : z = 0)
  have hc : ContinuousAt (Subtype.val : D.periods hp → Chart) 0 :=
    continuous_subtype_val.continuousAt
  filter_upwards [hc.preimage_mem_nhds hU] with z hz
  have he : D.run p z.val = p := z.property
  exact Subtype.ext (hi hz (mem_of_mem_nhds hU) ((congrArg Prod.fst he).trans (D.chart_zero hp).symm))

theorem lattice [DiscreteTopology (D.periods hp)] : IsZLattice ℝ (D.periods hp) := by
  obtain ⟨K,hK⟩ := D.bounded_representatives H hp ho
  obtain ⟨w₀,_,hw₀⟩ := hK 0
  let V := Submodule.span ℝ (D.periods hp : Set Chart)
  constructor
  apply top_unique
  intro x _
  change x ∈ (V : Set Chart)
  rw [← V.isClosed_of_finiteDimensional.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  let t := K / ε
  have ht : 0 < t := div_pos (lt_of_le_of_lt (norm_nonneg _) hw₀) hε
  obtain ⟨w,he,hw⟩ := hK (t • x)
  have hy : t • x - w ∈ V := Submodule.subset_span ((D.fibers H hp ho _ _).mp he)
  refine ⟨_,V.smul_mem t⁻¹ hy,?_⟩
  rw [dist_eq_norm,smul_sub,inv_smul_smul₀ ht.ne',sub_sub_cancel,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_lt_iff₀ ht]
  rwa [show t*ε = K from div_mul_cancel₀ _ hε.ne']

end Development

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
