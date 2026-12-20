module

public import StationaryEnds.RiemannianAppendix.PatchVolume

/-!
# The measured face of a regular cut

Enumerate a finite chart cover of the compact face. Assign each point
to its first patch and push forward the usual area density on these
disjoint measurable pieces. The area measure lives on the actual face
in the fixed Cartesian coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ENNReal
open Blowdown

namespace Cut.FaceAtlas

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} (A : FaceAtlas Φ P)

def cell (i : Fin A.n) :=
  {u ∈ (A.patch i).K | ∀ j < i, Φ ((A.patch i).B u) ∉ (A.patch j).image}

theorem cell_subset (i : Fin A.n) : A.cell i ⊆ (A.patch i).K := fun _ h => h.1

theorem cell_cover {x : X} (hx : x ∈ frontier P.U) :
    ∃ i, ∃ u ∈ A.cell i, Φ ((A.patch i).B u) = x := by
  classical
  let S := Finset.univ.filter (fun i => x ∈ (A.patch i).image)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.cover hx)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩


  let j := S.min' hs
  have hj := (Finset.mem_filter.mp (S.min'_mem hs)).2
  obtain ⟨u,hu,he⟩ := hj
  refine ⟨j,u,⟨hu,?_⟩,he⟩
  intro k hk h
  have hm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← he]; exact h⟩
  exact (S.min'_le k hm).not_gt hk

theorem cell_unique {i j : Fin A.n} {u v : Plane} (hu : u ∈ A.cell i) (hv : v ∈ A.cell j)
    (h : Φ ((A.patch i).B u) = Φ ((A.patch j).B v)) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact (hv.2 i e ⟨u,hu.1,h⟩).elim
  · exact e
  · exact (hu.2 j e ⟨v,hv.1,h.symm⟩).elim

theorem cell_measurable (i : Fin A.n) : MeasurableSet (A.cell i) := by
  let Z := ⋃ j ∈ Iio i, (A.patch j).image
  have hz : IsClosed Z :=
    (Set.toFinite (Iio i)).isClosed_biUnion (fun j _ => (A.patch j).image_compact.isClosed)
  have hc : ContinuousOn (Φ ∘ (A.patch i).B) (A.patch i).K :=
    Φ.continuous.comp_continuousOn fun _ h => ((A.patch i).smooth h).continuousAt.continuousWithinAt


  have hk := (A.patch i).compact.isClosed
  have he : A.cell i = (A.patch i).K \ ((A.patch i).K ∩ (Φ ∘ (A.patch i).B) ⁻¹' Z) := by
    ext u
    simp [cell,Z]
  rw [he]
  exact hk.measurableSet.diff (hc.preimage_isClosed_of_isClosed hk hz).measurableSet

def localArea (g : E3 → Bil3) (i : Fin A.n) : Measure Plane :=
  (volume.restrict (A.cell i)).withDensity (fun u => ENNReal.ofReal ((A.patch i).element g u))

def patchArea (g : E3 → Bil3) (i : Fin A.n) : Measure E3 :=
  (A.localArea g i).map (A.patch i).B

def total (g : E3 → Bil3) : Measure E3 := ∑ i, A.patchArea g i

def face (Φ : E3 ≃ₜ X) (P : Side T.core) := Φ ⁻¹' frontier P.U

def area (g : E3 → Bil3) : Measure (face Φ P) :=
  (A.total g).comap Subtype.val

theorem B_measurable (g : E3 → Bil3) (i : Fin A.n) :
    AEMeasurable (A.patch i).B (A.localArea g i) := by
  have hc : ContinuousOn (A.patch i).B (A.cell i) :=
    fun _ h => ((A.patch i).smooth h.1).continuousAt.continuousWithinAt
  exact (hc.aemeasurable (A.cell_measurable i)).mono_ac (withDensity_absolutelyContinuous _ _)

theorem face_closed (Φ : E3 ≃ₜ X) (P : Side T.core) : IsClosed (face Φ P) :=
  isClosed_frontier.preimage Φ.continuous

theorem location (g : E3 → Bil3) : ∀ᵐ x ∂A.total g, x ∈ face Φ P := by
  have hm := (face_closed Φ P).measurableSet
  rw [ae_iff,total,sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← ae_iff,patchArea,ae_map_iff (p := fun x => x ∈ face Φ P) (A.B_measurable g i) hm]
  refine Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact (ae_restrict_mem (μ := volume) (A.cell_measurable i)).mono fun _ h => (A.patch i).face h.1

theorem map_area (g : E3 → Bil3) : (A.area g).map Subtype.val = A.total g := by
  rw [area,map_comap_subtype_coe (face_closed Φ P).measurableSet,
    Measure.restrict_eq_self_of_ae_mem (A.location g)]

theorem finite_local (hg : Continuous g) (i : Fin A.n) : IsFiniteMeasure (A.localArea g i) := by
  have hi := (((A.patch i).element_continuous hg).integrableOn_compact (μ := volume)
    (A.patch i).compact).mono_set (A.cell_subset i)
  constructor
  rw [localArea,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun u => (A.patch i).element_nonneg g u)]
  exact ENNReal.ofReal_lt_top

theorem finite_total (hg : Continuous g) : IsFiniteMeasure (A.total g) := by
  have hf (i : Fin A.n) : IsFiniteMeasure (A.patchArea g i) := by
    have := A.finite_local hg i
    unfold patchArea
    infer_instance
  constructor
  rw [total,sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _

theorem finite_area (hg : Continuous g) : IsFiniteMeasure (A.area g) := by
  have := A.finite_total hg
  constructor
  rw [area,comap_subtype_coe_apply (face_closed Φ P).measurableSet]
  exact measure_lt_top _ _

theorem integral_formula (hg : Continuous g) {f : E3 → ℝ} (hf : Integrable f (A.total g)) :
    ∫ x : face Φ P, f x.val ∂A.area g =
      ∑ i, ∫ u in A.cell i, (A.patch i).element g u * f ((A.patch i).B u) := by
  have hi (i : Fin A.n) : Integrable f (A.patchArea g i) :=
    hf.mono_measure (Finset.single_le_sum (f := A.patchArea g) (fun _ _ => bot_le) (Finset.mem_univ i))
  rw [← (MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet).integral_map,
    A.map_area,total,integral_finsetSum_measure (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hi i).aestronglyMeasurable
  have he := (((A.patch i).element_continuous hg).mono (A.cell_subset i)).aemeasurable
    (μ := volume) (A.cell_measurable i)
  rw [patchArea,integral_map (A.B_measurable g i) h,localArea,
    integral_withDensity_eq_integral_toReal_smul₀ he.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [ENNReal.toReal_ofReal ((A.patch i).element_nonneg g u),smul_eq_mul])

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
