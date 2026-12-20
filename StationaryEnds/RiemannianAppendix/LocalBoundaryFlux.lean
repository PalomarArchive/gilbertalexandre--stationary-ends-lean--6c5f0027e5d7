module

public import StationaryEnds.RiemannianAppendix.TubularFlux

/-!
# Flux from differentiability on the closed region

An elementary two-form extends from a neighborhood of the compact
region by a smooth cutoff. The extension agrees to first order on
the whole region. This also gives integrability of the coordinate
derivatives and of all parametrized boundary densities.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

theorem local_extension {f : E3 → ℝ} {K : Set E3} (hc : IsCompact K) (hn : K.Nonempty)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ F : E3 → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  let U := interior {x | ContDiffAt ℝ 1 f x}
  have hU : K ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr ((hf x hx).eventually (by simp))
  obtain ⟨g,hg,hg',hI⟩ := (show IsOpen U from isOpen_interior).exists_contDiff_support_eq (n := 1)
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn hg'.continuous.continuousOn
  have hm : 0 < g p := lt_of_le_of_ne (hI (mem_range_self p)).1
    (Function.mem_support.mp (hg.symm.subset (hU hp))).symm
  let b := g p / 3
  have hb : 0 < b := by unfold b; positivity
  let ψ x := smoothTransition ((g x - b) / b)
  have hψ : ContDiff ℝ 1 ψ :=
    smoothTransition.contDiff.comp ((hg'.sub contDiff_const).div_const _)
  refine ⟨ψ * f,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hψ.contDiffAt.mul (show ContDiffAt ℝ 1 f x from interior_subset hx)
    have he : g x = 0 := by
      by_contra hh
      exact hx (hg.subset (Function.mem_support.mpr hh))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hg'.continuous.continuousAt (gt_mem_nhds (he.trans_lt hb))] with y hy
    have gz := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hy)) hb.le)
    exact (congrArg (fun r : ℝ => r * f y) gz).trans (zero_mul _)
  intro x hx
  have h : b+b < g x := lt_of_lt_of_le (by linarith : g p/3 + g p/3 < g p) (hmin hx)
  filter_upwards [hg'.continuous.continuousAt (lt_mem_nhds h)] with y hy
  have gz := smoothTransition.one_of_one_le ((one_le_div hb).mpr
    (show b ≤ g y - b from le_sub_iff_add_le.mpr (le_of_lt hy)))
  exact (congrArg (fun r : ℝ => r * f y) gz).trans (one_mul _)


theorem Tube.zero_slice (T : Tube) : volume (range (T.slice 0)) = 0 := by
  let Z := ({(0:ℝ)} ×ˢ (univ : Set Plane))
  have hZ : volume (splitL ⁻¹' Z) = 0 := by
    rw [split_volume.measure_preimage (show MeasurableSet Z from
      (measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet]
    change (volume.prod volume) Z = 0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (T.smooth.differentiable (by simp)).differentiableOn hZ)
  rintro _ ⟨z,rfl⟩
  exact ⟨join 0 z,by rw [mem_preimage,split_join]; exact ⟨rfl,mem_univ _⟩,rfl⟩

namespace Region

variable {n : ℕ} (R : Region n) {f : E3 → ℝ} (b c : Covector)

theorem frontier_null : volume (frontier R.K) = 0 := by
  rw [← R.cover]
  exact measure_iUnion_null fun i => (R.T i).zero_slice

theorem slice_mem (i : Fin n) (z : Plane) : (R.T i).slice 0 z ∈ R.K :=
  R.compact.isClosed.frontier_subset (R.cover.subset (mem_iUnion.mpr ⟨i,mem_range_self _⟩))


theorem local_flux (hf : ∀ x ∈ R.K, ContDiffAt ℝ 1 f x) :
    IntegrableOn (fun x => trilinear (fderiv ℝ f x) b c) R.K ∧
    (∀ i, IntegrableOn ((R.T i).density f b c 0) square) ∧
    (∫ x in R.K, trilinear (fderiv ℝ f x) b c) =
      ∑ i, ∫ z in square, (R.T i).density f b c 0 z := by
  obtain ⟨F,hF,he⟩ := local_extension R.compact R.connected.nonempty hf
  have hd : EqOn (fun x => trilinear (fderiv ℝ F x) b c)
      (fun x => trilinear (fderiv ℝ f x) b c) R.K := by
    intro x hx
    exact congrArg (fun a => trilinear a b c) (he x hx).fderiv_eq
  have hs (i : Fin n) : (R.T i).density F b c 0 = (R.T i).density f b c 0 := by
    funext z
    rw [Tube.density,Tube.density,(he _ (R.slice_mem i z)).eq_of_nhds]
  refine ⟨((trilinear_continuous b c hF).continuousOn.congr hd.symm).integrableOn_compact
    R.compact,?_,?_⟩
  · intro i
    rw [← hs i]
    exact (((R.T i).density_continuous _ b c hF.continuous).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (show IsCompact square from isCompact_Icc)
  rw [← setIntegral_congr_fun R.compact.measurableSet hd,R.flux_smooth b c hF]
  simp_rw [hs]

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
