module

public import StationaryEnds.RiemannianAppendix.PatchSlab

/-!
# The projection formula for a truncated tube
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable (F : GradientFlow C Φ T)

namespace FaceAtlas

variable (A : FaceAtlas Φ P)

def piece (d : ℝ) (i : Fin A.n) := (A.patch i).slab F d (A.cell i)

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem slab : F.slab P d = ⋃ i, A.piece F d i := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    obtain ⟨i,u,hu,rfl⟩ := A.cell_cover hx
    refine mem_iUnion.mpr ⟨i,FacePatch.splitL.symm (s,u),?_,?_⟩
    · rw [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hs,hu⟩
    · rw [Function.comp_apply,(A.patch i).sweep_apply F,ContinuousLinearEquiv.apply_symm_apply]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨((FacePatch.splitL z).1,Φ ((A.patch i).B (FacePatch.splitL z).2)),
      ⟨hz.1,(A.patch i).face hz.2.1⟩,((A.patch i).sweep_apply F z).symm⟩

variable (hR : 0 < R) (hw : 0 < w)
include hR hw

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
  {f : E3 → ℝ}

theorem avg_integrable (d : ℝ) (hf : ContinuousOn f (face Φ P)) :
    Integrable (fun y : face Φ P => F.avg d (Φ y.val) * f y.val) (A.area g) := by
  have hc : CompactSpace (face Φ P) := isCompact_iff_compactSpace.mp (compact hR _ _)
  have hf' := A.finite_area C.smooth.continuous
  have hh : Continuous (fun z : ℝ × face Φ P => F.J (Φ z.2.val) z.1) := by
    rw [← continuousOn_univ]
    let G := fun z : ℝ × face Φ P => (z.1,Φ z.2.val)
    have hG : Continuous G :=
      continuous_fst.prodMk (Φ.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have hG' : MapsTo G univ (univ ×ˢ frontier T.core) := fun z _ =>
      ⟨mem_univ _,P.frontier_subset (T.closed hR) z.2.property⟩
    have hJ := (F.J_continuous hR hw).comp hG.continuousOn hG'
    simpa only [Function.comp_def,G] using hJ
  have hfi : Continuous (fun z : ℝ × face Φ P => f z.2.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_snd
  have hi : Integrable (fun z : ℝ × face Φ P => F.J (Φ z.2.val) z.1 * f z.2.val)
      ((volume.restrict (Icc (-d) d)).prod (A.area g)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hh.mul hfi).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  simpa only [integral_mul_const,GradientFlow.avg] using hi.integral_prod_right

theorem slab_formula (h : Physical μ Φ g) (hd : d ≤ width w)
    (hf : ContinuousOn f (face Φ P)) (hn : ∀ x ∈ face Φ P, 0 ≤ f x) :
    (∫ x in F.slab P d, f (Φ.symm (F.foot x)) ∂μ) / R^3 =
      ∫ y : face Φ P, F.avg d (Φ y.val) * f y.val ∂A.area g := by
  have hu : Integrable (fun y => F.avg d (Φ y) * f y) (A.total g) := by
    rw [← A.map_area,(MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet).integrable_map_iff]
    exact A.avg_integrable F hR hw d hf
  have hm (i : Fin A.n) : MeasurableSet (A.piece F d i) :=
    (A.patch i).slab_measurable F hR hw hd (A.cell_subset i) (A.cell_measurable i)
  have hs (i : Fin A.n) : A.piece F d i ⊆ A.part F i := (A.patch i).slab_subset F hd _
  have hdis : Pairwise (Function.onFun Disjoint (A.piece F d)) :=
    fun i j hij => (A.disjoint F hR hw hij).mono (hs i) (hs j)
  have hi (i : Fin A.n) : IntegrableOn (fun x => f (Φ.symm (F.foot x))) (A.piece F d i) μ := by
    refine ((F.lift_continuous hR hw hf).integrableOn_compact
      (F.toFlow.tube_compact hR P)).mono_set ((hs i).trans ?_)
    rw [A.tube F]
    exact subset_iUnion (A.part F) i
  rw [A.slab F,integral_iUnion_fintype hm hdis hi,Finset.sum_div]
  refine Eq.trans ?_ (A.integral_formula C.smooth.continuous hu).symm
  exact Finset.sum_congr rfl fun i _ =>
    (A.patch i).slab_integral F hR hw h hd (A.cell_subset i) (A.cell_measurable i) hf hn

end FaceAtlas

end Cut

end StationaryEnds.RiemannianAppendix
