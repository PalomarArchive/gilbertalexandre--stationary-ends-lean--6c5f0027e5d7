module

public import StationaryEnds.RiemannianAppendix.SlicePeriods

/-!
# The integral of a cutoff and two circle differentials

On one collar the normal derivative of the cutoff separates from
the angular wedge product. The slice integral is constant and equals
the determinant of the two winding rows. Integrating in the normal
direction leaves just the endpoint jump of the cutoff.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

def integrand (χ : E3 → ℝ) (θ ψ : E3 → Circle) (x : E3) : ℝ :=
  trilinear (fderiv ℝ χ x) (differential θ x) (differential ψ x)

namespace Tube

theorem tile_integral (f : Plane → ℝ) : (∫ z in tile, f z) = ∫ z in square, f z := by
  have he : (volume : Measure Plane).restrict tile = volume.restrict square := by
    change (volume.prod volume).restrict tile = (volume.prod volume).restrict square
    rw [show square = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from (Icc_prod_Icc _ _ _ _).symm,
      tile,← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ico_ae_eq_Icc]
  rw [he]

variable (T : Tube) {χ : E3 → ℝ} {θ ψ : E3 → Circle} {k : ℝ → ℝ}

def pull (f : E3 → ℝ) (p : ℝ × Plane) : ℝ :=
  |(fderiv ℝ T.φ (join p.1 p.2)).det| • f (T.slice p.1 p.2)

theorem change_variables {f : E3 → ℝ} (h : IntegrableOn f T.band) :
    (∫ x in T.band, f x) =
      ∫ t in Icc (0:ℝ) 1, ∫ z in square, T.pull f (t,z) := by
  have hd : ∀ x ∈ slab, HasFDerivWithinAt T.φ (fderiv ℝ T.φ x) slab x :=
    fun _ _ => (T.smooth.differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
  have hh := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    slab_measurable hd T.inj f).mp h
  have he : (fun x => |(fderiv ℝ T.φ x).det| • f (T.φ x)) = T.pull f ∘ splitL := by
    funext x
    simp only [Function.comp_apply,pull,slice,join_split]
  have h' : IntegrableOn (T.pull f) (Icc (0:ℝ) 1 ×ˢ tile) (volume.prod volume) := by
    change IntegrableOn (T.pull f) (Icc (0:ℝ) 1 ×ˢ tile) volume
    rw [← split_volume.integrableOn_comp_preimage splitM.measurableEmbedding,← he]
    exact hh
  rw [band,integral_image_eq_integral_abs_det_fderiv_smul volume slab_measurable hd T.inj,
    he,slab,Function.comp_def,split_volume.setIntegral_preimage_emb splitM.measurableEmbedding (T.pull f)]
  change (∫ p in Icc (0:ℝ) 1 ×ˢ tile, T.pull f p ∂(volume.prod volume)) = _
  rw [setIntegral_prod _ h']
  exact integral_congr_ae (ae_of_all _ fun t => tile_integral (fun z => T.pull f (t,z)))

theorem angular {f : Plane → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hθ : T.Regular θ) (hf : Continuous f) (he : ∀ z, (f z:Circle) = θ (T.slice t z))
    (z v : Plane) :
    fderiv ℝ f z v = differential θ (T.slice t z)
      (fderiv ℝ T.φ (join t z) (join 0 v)) := by
  have hh := (hθ _ (T.slice_mem ht z)).pullback (u := T.slice t)
    (T.slice_smooth t).contDiffAt hf.continuousAt (Eventually.of_forall he)
  rw [hh,slice,fderiv_comp z (T.smooth.differentiable (by simp) _)
    ((join_smooth t).differentiable (by simp) _),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,join_deriv]

/-- The cutoff has a prescribed normal profile on the band, including
a neighborhood on both sides at each endpoint. -/
def Profile (χ : E3 → ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z, (χ ∘ T.φ) =ᶠ[𝓝 (join t z)] fun x => k (splitL x).1

theorem normal {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hχ : ContDiff ℝ 1 χ)
    (h : T.Profile χ k) (hk : ContDiff ℝ 1 k) (z : Plane) (v : E3) :
    fderiv ℝ χ (T.slice t z) (fderiv ℝ T.φ (join t z) v) = (splitL v).1 * deriv k t := by
  have hh := (h t ht z).fderiv_eq (𝕜 := ℝ)
  let L := (ContinuousLinearMap.fst ℝ ℝ Plane).comp splitL.toContinuousLinearMap
  have hd := (hk.differentiable one_ne_zero (L (join t z))).hasDerivAt.hasFDerivAt.comp
    (join t z) L.hasFDerivAt
  have hz : L (join t z) = t := by
    change (splitL (join t z)).1 = t
    rw [split_join]
  rw [fderiv_comp _ (hχ.differentiable one_ne_zero _) (T.smooth.differentiable (by simp) _)] at hh
  have he := DFunLike.congr_fun (hh.trans hd.fderiv) v
  rw [hz] at he
  exact he

theorem pulled {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hχ : ContDiff ℝ 1 χ) (h : T.Profile χ k) (hk : ContDiff ℝ 1 k)
    (hθ : T.Regular θ) (hψ : T.Regular ψ)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, (f z:Circle) = θ (T.slice t z)) (he' : ∀ z, (g z:Circle) = ψ (T.slice t z))
    (z : Plane) :
    T.pull (integrand χ θ ψ) (t,z) = deriv k t * wedge f g z := by
  have hv : join 0 (1,0) = axes 1 := splitL.injective ((split_join _ _).trans split_one.symm)
  have hw : join 0 (0,1) = axes 2 := splitL.injective ((split_join _ _).trans split_two.symm)
  dsimp only [pull,integrand]
  rw [abs_of_pos (T.positive _ (join_mem (time_lt ht) z)),smul_eq_mul,← transform]
  simp only [trilinear,triple,skew,ContinuousLinearMap.comp_apply,T.normal ht hχ h hk,
    split_zero,split_one,split_two,zero_mul,one_mul,add_zero,wedge,T.angular ht hθ hf he,
    T.angular ht hψ hg he',hv,hw]

theorem stokes {v w : Row} (hχ : ContDiff ℝ 1 χ) (h : T.Profile χ k)
    (hk : ContDiff ℝ 1 k) (hθ : T.Regular θ) (hψ : T.Regular ψ)
    (hv : T.Indices θ v) (hw : T.Indices ψ w) (hi : IntegrableOn (integrand χ θ ψ) T.band) :
    (∫ x in T.band, integrand χ θ ψ x) = (k 1 - k 0) * (det₂ v w : ℝ) := by
  rw [T.change_variables hi]
  have he : ∀ t ∈ Icc (0:ℝ) 1, (∫ z in square, T.pull (integrand χ θ ψ) (t,z)) =
      deriv k t * (det₂ v w:ℝ) := by
    intro t ht
    obtain ⟨f,hf,he⟩ := hv t ht
    obtain ⟨g,hg,he'⟩ := hw t ht
    simp_rw [T.pulled ht hχ h hk hθ hψ hf.smooth.continuous hg.smooth.continuous he he']
    rw [integral_const_mul,hf.determinant hg]
    rfl
  rw [setIntegral_congr_fun measurableSet_Icc (show EqOn _ (fun t => deriv k t * (det₂ v w:ℝ))
    (Icc (0:ℝ) 1) from fun _ ht => he _ ht),integral_mul_const,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
    (hk.differentiable one_ne_zero t).hasDerivAt)
    ((hk.continuous_deriv le_rfl).intervalIntegrable _ _)]

end Tube

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
