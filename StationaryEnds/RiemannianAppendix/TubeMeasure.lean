module

public import StationaryEnds.RiemannianAppendix.FaceArea

/-!
# Tube volume and induced area

The physical tube contains a neighborhood of its central face.
Disjointness of the parameter pieces and injectivity of the regular
flow allow the chart integrals to be summed without multiplicity.
This also proves strict positivity of the induced area.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

theorem Flow.tube_nhds (F : Flow T) (hR : 0 < R) (hw : 0 < w)
    {x : X} (hx : x ∈ frontier P.U) : F.tube P ∈ 𝓝 x := by
  let s := fun y => T.t - T.f o y
  let y := fun z => F.H (s z) z
  have he : s x = 0 := sub_eq_zero.mpr (T.boundary hR (P.frontier_subset (T.closed hR) hx)).symm
  have hs : Continuous s := continuous_const.sub T.cont
  have hc : Continuous y := F.cont.comp (hs.prodMk continuous_id)
  have ht : Tendsto y (𝓝 x) (𝓝 x) := by simpa [y,he,F.zero] using hc.tendsto x


  have hh : ∀ᶠ z in 𝓝 x, |s z| ≤ width w :=
    hs.abs.continuousAt (ge_mem_nhds (by rw [he,abs_zero]; exact width_pos hw))
  filter_upwards [hh,ht.eventually (F.face_near hw hR hx)] with z hz hy
  have hm : T.f o (y z) = T.t := by
    rw [show y z = F.H (s z) z from rfl,F.level hw (by rw [abs_sub_comm]; exact hz) hz]
    unfold s
    ring
  have hm' : -s z ∈ Icc (-width w) (width w) := abs_le.mp (by rw [abs_neg]; exact hz)
  exact ⟨(-s z,y z),⟨hm',hy hm⟩,by simp [y,F.add,F.zero]⟩

namespace FaceAtlas

variable (A : FaceAtlas Φ P) (F : GradientFlow C Φ T)

def part (i : Fin A.n) := (A.patch i).swept F (A.cell i)

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem tube : F.toFlow.tube P = ⋃ i, A.part F i := by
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

theorem disjoint : Pairwise (Function.onFun Disjoint (A.part F)) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨v,hv,h⟩
  rw [Function.comp_apply,Function.comp_apply,(A.patch i).sweep_apply F,
    (A.patch j).sweep_apply F] at h
  have he := F.toFlow.injection hw hR
    (P.frontier_subset (T.closed hR) ((A.patch j).face hv.2.1))
    (P.frontier_subset (T.closed hR) ((A.patch i).face hz.2.1))
    (abs_le.mpr hv.1) (abs_le.mpr hz.1) h
  exact hij (A.cell_unique hz.2 hv.2 he.2.symm)

variable [ProperSpace X]

omit hw in
theorem compact (P : Side T.core) (Φ : E3 ≃ₜ X) : IsCompact (face Φ P) := by
  have he : Φ ⁻¹' frontier P.U = Φ.symm '' frontier P.U := by
    simpa using congrFun Φ.symm.preimage_symm (frontier P.U)
  rw [face,he]
  exact ((T.compact hR).of_isClosed_subset isClosed_frontier
    (P.frontier_mem (T.closed hR))).image Φ.symm.continuous

def product (g : E3 → Bil3) :=
  (volume.restrict (Icc (-width w) (width w))).prod (A.area g)

theorem integrable : Integrable (fun z : ℝ × face Φ P => F.J (Φ z.2.val) z.1) (A.product g) := by
  have hc : CompactSpace (face Φ P) := isCompact_iff_compactSpace.mp (compact hR _ _)
  have hf := A.finite_area C.smooth.continuous
  have hh : Continuous (fun z : ℝ × face Φ P => F.J (Φ z.2.val) z.1) := by
    rw [← continuousOn_univ]
    let G := fun z : ℝ × face Φ P => (z.1,Φ z.2.val)
    have hG : Continuous G :=
      continuous_fst.prodMk (Φ.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have hG' : MapsTo G univ (univ ×ˢ frontier T.core) := fun z _ =>
      ⟨mem_univ _,P.frontier_subset (T.closed hR) z.2.property⟩
    have hJ := (F.J_continuous hR hw).comp hG.continuousOn hG'
    simpa only [Function.comp_def,G] using hJ
  rw [product,Measure.restrict_prod_eq_prod_univ]
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

variable [IsFiniteMeasureOnCompacts μ]

theorem volume_formula (h : Physical μ Φ g) :
    μ.real (F.toFlow.tube P) / R^3 =
      ∫ z : ℝ × face Φ P, F.J (Φ z.2.val) z.1 ∂A.product g := by
  have hf := A.finite_area C.smooth.continuous
  have hi := A.integrable F hR hw
  have hu : Integrable (F.thickness ∘ Φ) (A.total g) := by
    rw [← A.map_area,(MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet).integrable_map_iff]
    exact hi.integral_prod_right
  have hm (i : Fin A.n) : MeasurableSet (A.part F i) :=
    (A.patch i).swept_measurable F hR hw (A.cell_subset i) (A.cell_measurable i)
  have hfin (i : Fin A.n) : μ (A.part F i) ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt (F.toFlow.tube_compact hR P).measure_lt_top).ne
    rw [A.tube F]
    exact subset_iUnion (A.part F) i
  rw [A.tube F,measureReal_iUnion_fintype (A.disjoint F hR hw) hm hfin,Finset.sum_div,
    product,integral_prod_symm _ hi]
  refine Eq.trans ?_ (A.integral_formula C.smooth.continuous hu).symm
  exact Finset.sum_congr rfl fun i _ =>
    (A.patch i).swept_volume F hR hw h (A.cell_subset i) (A.cell_measurable i)

include F in
theorem positive [PreconnectedSpace X] [μ.IsOpenPosMeasure] (h : Physical μ Φ g) :
    0 < (A.area g).real univ := by
  have hf := A.finite_area C.smooth.continuous
  obtain ⟨x,hx⟩ := P.boundary (T.connected hR).nonempty
  have hp := μ.measure_pos_of_mem_nhds (F.toFlow.tube_nhds hR hw hx)
  have ht : 0 < μ.real (F.toFlow.tube P) :=
    ENNReal.toReal_pos hp.ne' (F.toFlow.tube_compact hR P).measure_lt_top.ne
  have hh := A.volume_formula F hR hw h
  apply ENNReal.toReal_pos _ (measure_lt_top _ _).ne
  intro hn
  have hz : A.area g = 0 := Measure.measure_univ_eq_zero.mp hn
  rw [product,hz,Measure.prod_zero,integral_zero_measure] at hh
  exact (div_pos ht (pow_pos hR 3)).ne' hh

end FaceAtlas
end Cut

end StationaryEnds.RiemannianAppendix
