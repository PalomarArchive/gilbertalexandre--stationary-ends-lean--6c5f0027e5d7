module

public import StationaryEnds.RiemannianAppendix.ThinProfile

/-!
# Flux of an elementary two-form through a system of tori

The normal cutoff reduces the ambient divergence integral to
finitely many disjoint collars. Concentration in the signed normal
coordinate gives the oriented boundary integral of the two-form.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

theorem square_continuous {F : ℝ × Plane → ℝ} (hf : Continuous F) :
    Continuous fun t => ∫ z in square, F (t,z) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hs : IsCompact square := isCompact_Icc
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hs).exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (F := fun r z => F (r,z)) (bound := fun _ => C) ?_ ?_
    (integrableOn_const hs.measure_lt_top.ne) ?_
  · filter_upwards with r
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds t zero_lt_one] with r hr
    filter_upwards [ae_restrict_mem hs.measurableSet] with z hz using hC _ ⟨hr,hz⟩
  filter_upwards with z
  exact (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

namespace Tube

variable (T : Tube) {χ : E3 → ℝ} {k : ℝ → ℝ} (f : E3 → ℝ) (b c : Covector)

def density (t : ℝ) (z : Plane) : ℝ :=
  f (T.slice t z) * skew b c (fderiv ℝ (T.slice t) z (1,0)) (fderiv ℝ (T.slice t) z (0,1))

theorem tangential (t : ℝ) (z v : Plane) :
    fderiv ℝ (T.slice t) z v = fderiv ℝ T.φ (join t z) (join 0 v) := by
  rw [slice,fderiv_comp _ (T.smooth.differentiable (by simp) _)
    ((join_smooth t).differentiable (by simp) _),ContinuousLinearMap.comp_apply,join_deriv]

theorem density_continuous (hf : Continuous f) :
    Continuous (fun p : ℝ × Plane => T.density f b c p.1 p.2) := by
  have hh := (T.smooth.continuous_fderiv (by simp)).comp splitL.symm.continuous
  have hg := (hf.comp T.smooth.continuous).comp splitL.symm.continuous
  simp only [density,T.tangential,skew]
  exact hg.mul (((b.continuous.comp (hh.clm_apply continuous_const)).mul
    (c.continuous.comp (hh.clm_apply continuous_const))).sub
    ((b.continuous.comp (hh.clm_apply continuous_const)).mul
    (c.continuous.comp (hh.clm_apply continuous_const))))

theorem pull_flux {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hχ : ContDiff ℝ 1 χ) (h : T.Profile χ k) (hk : ContDiff ℝ 1 k)
    (z : Plane) :
    T.pull (fun x => f x * trilinear (fderiv ℝ χ x) b c) (t,z) =
      deriv k t * T.density f b c t z := by
  have hv : join 0 (1,0) = axes 1 := splitL.injective ((split_join _ _).trans split_one.symm)
  have hw : join 0 (0,1) = axes 2 := splitL.injective ((split_join _ _).trans split_two.symm)
  dsimp only [pull,density]
  rw [abs_of_pos (T.positive _ (join_mem (time_lt ht) z)),smul_eq_mul,mul_left_comm,← transform]
  simp only [trilinear,triple,skew,ContinuousLinearMap.comp_apply,T.normal ht hχ h hk,
    split_zero,split_one,split_two,zero_mul,one_mul,add_zero,T.tangential,hv,hw,mul_left_comm]

end Tube


variable {χ f : E3 → ℝ} (b c : Covector)

theorem trilinear_continuous (hf : ContDiff ℝ 1 f) :
    Continuous fun x => trilinear (fderiv ℝ f x) b c := by
  have hh (u : E3) := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))
  exact (((hh _).mul continuous_const).add ((hh _).mul continuous_const)).add
    ((hh _).mul continuous_const)

theorem trilinear_support (hc : HasCompactSupport χ) :
    HasCompactSupport fun x => trilinear (fderiv ℝ χ x) b c :=
  (hc.fderiv ℝ).comp_left (g := fun a => trilinear a b c) (by simp [trilinear,triple])

theorem trilinear_product (hf : ContDiff ℝ 1 f) (hχ : ContDiff ℝ 1 χ)
    (x : E3) : trilinear (fderiv ℝ (χ * f) x) b c =
      χ x * trilinear (fderiv ℝ f x) b c + f x * trilinear (fderiv ℝ χ x) b c := by
  rw [fderiv_mul (hχ.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
  simp only [trilinear,triple,add_apply,smul_apply,
    smul_eq_mul]
  ring


theorem trilinear_integrable (hf : ContDiff ℝ 1 f) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) :
    Integrable (fun x => f x * trilinear (fderiv ℝ χ x) b c) :=
  (hf.continuous.mul (trilinear_continuous b c hχ)).integrable_of_hasCompactSupport
    (trilinear_support b c hc).mul_left

theorem trilinear_zero (hf : ContDiff ℝ 1 f) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) :
    (∫ x, χ x * trilinear (fderiv ℝ f x) b c) +
      (∫ x, f x * trilinear (fderiv ℝ χ x) b c) = 0 := by
  have hcl (u : Covector) : ∀ x ∈ tsupport (χ * f), ClosedAt (fun _ => u) x := by
    intro x _
    exact ⟨contDiffAt_const,by simp⟩
  have hh := zero volume (hχ.mul hf) hc.mul_right (hcl b) (hcl c) (axes 0) (axes 1) (axes 2)
  have hi : Integrable (fun x => χ x * trilinear (fderiv ℝ f x) b c) :=
    (hχ.continuous.mul (trilinear_continuous b c hf)).integrable_of_hasCompactSupport hc.mul_right
  rw [← integral_add hi (trilinear_integrable b c hf hχ hc)]
  simp_rw [← trilinear_product b c hf hχ]
  exact hh


namespace Region

variable {n : ℕ} (R : Region n) {δ : ℝ}

theorem band_flux (hf : ContDiff ℝ 1 f) (hd : 0 < δ) (hδ : δ ≤ 1) (i : Fin n) :
    (∫ x in (R.T i).band, f x * trilinear (fderiv ℝ (R.thin δ) x) b c) =
    ∫ t in Icc (0:ℝ) 1, deriv (profile δ) t *
      (∫ z in square, (R.T i).density f b c t z) := by
  rw [(R.T i).change_variables
    (trilinear_integrable b c hf (R.thin_smooth hd hδ) (R.thin_compact hd hδ)).integrableOn]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp_rw [(R.T i).pull_flux f b c ht (R.thin_smooth hd hδ)
    (R.thin_profile hd hδ i) (profile_smooth δ),integral_const_mul]

theorem band_limit (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Tendsto (fun δ => ∫ x in (R.T i).band, f x * trilinear (fderiv ℝ (R.thin δ) x) b c)
      (𝓝[>] 0) (𝓝 (-(∫ z in square, (R.T i).density f b c 0 z))) := by
  refine (concentration
    (square_continuous ((R.T i).density_continuous f b c hf.continuous))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd using
    (R.band_flux b c hf hd.1 hd.2 i).symm


theorem flux_smooth (hf : ContDiff ℝ 1 f) :
    (∫ x in R.K, trilinear (fderiv ℝ f x) b c) =
      ∑ i, ∫ z in square, (R.T i).density f b c 0 z := by
  have hl := R.thin_integral (trilinear_continuous b c hf)
  have hr := tendsto_finsetSum Finset.univ (fun i _ => R.band_limit b c hf i)
  rw [Finset.sum_neg_distrib] at hr
  have hz : (∫ x in R.K, trilinear (fderiv ℝ f x) b c) +
      -(∑ i, ∫ z in square, (R.T i).density f b c 0 z) = 0 := by
    apply tendsto_nhds_unique (hl.add hr)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd
    have hχ := R.thin_smooth hd.1 hd.2
    have hc := R.thin_compact hd.1 hd.2
    have hi := trilinear_integrable b c hf hχ hc
    have he := trilinear_zero b c hf hχ hc
    have hoff : ∀ x ∉ ⋃ i, (R.T i).band, f x * trilinear (fderiv ℝ (R.thin δ) x) b c = 0 := by
      intro x hx
      obtain ⟨v,hv⟩ := R.thin_off hd.1 hd.2 (show R.depth x ∉ Icc 0 1 from
        fun h => hx (mem_iUnion.mpr (R.belongs h)))
      simp [hv.fderiv_eq,trilinear,triple]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
      integral_iUnion_fintype (fun i => (R.T i).band_measurable) R.bands_disjoint
        (fun _ => hi.integrableOn)] at he
    exact he.symm
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
