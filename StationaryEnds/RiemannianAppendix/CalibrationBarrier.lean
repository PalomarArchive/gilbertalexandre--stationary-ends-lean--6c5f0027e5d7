module

public import StationaryEnds.RiemannianAppendix.MetricLaplacian

/-!
# A strict subharmonic perturbation on compact sets

An exponential of a sufficiently steep coordinate has uniformly
positive Laplacian. Only compactness of the given set is used, so
its amplitude need not be uniform across the exhausting sequence.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection Blowdown
variable {g : E3 → Bil3} {f k : E3 → ℝ} {x : E3} (C : MetricConnection g)

theorem laplace_sub (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) (x : E3) :
    C.laplace (f-k) x = C.laplace f x - C.laplace k x := by
  have he : C.gradient (f-k) = C.gradient f - C.gradient k := by
    funext z
    simp only [MetricConnection.gradient,fderiv_sub (hf.differentiable (by simp) z)
      (hk.differentiable (by simp) z),map_sub,Pi.sub_apply]
  have ha := (C.gradient_smooth (hf.contDiffAt (x := x))).differentiableAt (by simp)
  have hb := (C.gradient_smooth (hk.contDiffAt (x := x))).differentiableAt (by simp)
  have hd : C.covD (C.gradient (f-k)) x =
      C.covD (C.gradient f) x - C.covD (C.gradient k) x := by
    unfold covD
    rw [he,fderiv_sub ha hb,Pi.sub_apply,map_sub]
    abel
  rw [laplace,hd,laplace,laplace,ContinuousLinearMap.toLinearMap_sub,map_sub]

theorem laplace_smul (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : E3) :
    C.laplace (a • f) x = a * C.laplace f x := by
  have he : C.gradient (a • f) = a • C.gradient f := by
    funext z
    simp only [MetricConnection.gradient,fderiv_const_smul (hf.differentiable (by simp) z),map_smul,Pi.smul_apply]
  have ha := (C.gradient_smooth (hf.contDiffAt (x := x))).differentiableAt (by simp)
  have hd : C.covD (C.gradient (a • f)) x = a • C.covD (C.gradient f) x := by
    unfold covD
    rw [he,fderiv_const_smul ha,Pi.smul_apply,map_smul,smul_add]
  rw [laplace,hd,laplace,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]

theorem laplace_exp (hf : ContDiff ℝ ∞ f) (x : E3) :
    C.laplace (fun z => Real.exp (f z)) x =
      Real.exp (f x) * (C.laplace f x + C.gradientSq f x) := by
  have he : C.gradient (fun z => Real.exp (f z)) =
      (fun z => Real.exp (f z)) • C.gradient f := by
    funext z
    rw [MetricConnection.gradient,fderiv_exp (hf.differentiable (by simp) z),map_smul]
    rfl
  have ha := (C.gradient_smooth (hf.contDiffAt (x := x))).differentiableAt (by simp)
  have hb := hf.differentiable (by simp) x
  have hd : C.covD (C.gradient (fun z => Real.exp (f z))) x =
      Real.exp (f x) • (C.covD (C.gradient f) x +
        (fderiv ℝ f x).smulRight (C.gradient f x)) := by
    unfold covD
    rw [he,fderiv_smul hb.exp ha,fderiv_exp hb,Pi.smul_apply',map_smul]
    ext v : 1
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
      smul_add,mul_smul]
    abel
  rw [laplace,hd,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul,
    ContinuousLinearMap.toLinearMap_add,map_add,
    show ((fderiv ℝ f x).smulRight (C.gradient f x)).toLinearMap =
      (fderiv ℝ f x).toLinearMap.smulRight (C.gradient f x) from rfl,
    LinearMap.trace_smulRight]
  exact congrArg (fun a => Real.exp (f x) * (C.laplace f x + a)) (C.gradientPair_self f x)

theorem laplace_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (C.laplace f) := by
  have he : ContDiff ℝ ∞ (C.gradient f) :=
    contDiff_iff_contDiffAt.mpr (fun _ => C.gradient_smooth hf.contDiffAt)
  have hd : ContDiff ℝ ∞ (C.covD (C.gradient f)) :=
    (he.fderiv_right (by simp)).add (C.smoothΓ.clm_apply he)
  let tr : (E3 →L[ℝ] E3) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E3).comp (ContinuousLinearMap.coeLM _)
  exact tr.toContinuousLinearMap.contDiff.comp hd

theorem gradient_smul_sq (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : E3) :
    C.gradientSq (a • f) x = a^2 * C.gradientSq f x := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  rw [C.gradientSq_frame _ _ hW,C.gradientSq_frame _ _ hW,Finset.mul_sum,
    fderiv_const_smul (hf.differentiable (by simp) x)]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply,smul_eq_mul,mul_pow]

theorem affine_data : ∃ f : E3 → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, 0 < C.gradientSq f x := by
  let L := InnerProductSpace.toDual ℝ E3 (axes 0)
  refine ⟨L,L.contDiff,fun x => C.pos _ _ ?_⟩
  intro h
  have he := C.gradient_pair L x (axes 0)
  rw [h,map_zero,zero_apply,L.fderiv] at he
  simp [L,InnerProductSpace.toDual_apply_apply] at he
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr (axes.ne_zero 0))) he.symm

theorem strict_barrier {S : Set E3} (hc : IsCompact S) (hs : S.Nonempty) :
    ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ ∀ x ∈ S, 24 < C.laplace φ x := by
  obtain ⟨f,hf,hg⟩ := affine_data C
  have hg' : Continuous (C.gradientSq f) :=
    continuous_iff_continuousAt.mpr (fun _ => (C.gradientSq_smooth hf.contDiffAt).continuousAt)
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn
    (((laplace_smooth C hf).continuous.div hg' (fun x => (hg x).ne')).continuousOn)
  let a := |K|+1
  have ha : 0 < a := by unfold a; positivity
  let F := fun z => Real.exp ((a • f) z)
  have hF : ContDiff ℝ ∞ F := (contDiff_const.smul hf).exp
  have hpos (x : E3) (hx : x ∈ S) : 0 < C.laplace F x := by
    have hk : -(C.laplace f x / C.gradientSq f x) < a :=
      (neg_le_abs _).trans_lt ((hK x hx).trans_lt (by unfold a; linarith [le_abs_self K]))
    rw [← neg_div,div_lt_iff₀ (hg x)] at hk
    unfold F
    rw [laplace_exp C (show ContDiff ℝ ∞ (a • f) from contDiff_const.smul hf),
      laplace_smul C hf,gradient_smul_sq C hf]
    apply mul_pos (Real.exp_pos _)
    nlinarith [mul_lt_mul_of_pos_left hk ha]
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hs (laplace_smooth C hF).continuous.continuousOn
  let b := 25 / C.laplace F x
  have hb : 0 < b := div_pos (by norm_num) (hpos x hx)
  refine ⟨b • F,contDiff_const.smul hF,fun y => (mul_pos hb (Real.exp_pos _)).le,?_⟩
  intro y hy
  rw [laplace_smul C hF]
  exact lt_of_lt_of_le (by unfold b; rw [div_mul_cancel₀ _ (hpos x hx).ne']; norm_num)
    (mul_le_mul_of_nonneg_left (hmin hy) hb.le)

end StationaryEnds.RiemannianAppendix.Cut.Calibration
