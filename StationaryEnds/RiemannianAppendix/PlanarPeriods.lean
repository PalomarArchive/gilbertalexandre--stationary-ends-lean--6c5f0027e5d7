module

public import StationaryEnds.RiemannianAppendix.EdgeReplacement

/-!
# The integral of two circle differentials on a torus

Apply the planar divergence theorem to `(F G_y, -F G_x)` for real lifts
on the universal cover. Symmetry of the Hessian cancels the mixed terms.
Opposite sides differ by a period times a tangential derivative, and
the resulting integral is the integer determinant of the two periods.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory


namespace Cut

abbrev Plane := ℝ × ℝ

def square := Icc (0:Plane) (1,1)

def wedge (F G : Plane → ℝ) (z : Plane) :=
  fderiv ℝ F z (1,0) * fderiv ℝ G z (0,1) -
    fderiv ℝ F z (0,1) * fderiv ℝ G z (1,0)

theorem wedge_cont {F G : Plane → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    Continuous (wedge F G) := by
  have hf := hF.continuous_fderiv (by simp)
  have hg := hG.continuous_fderiv (by simp)
  unfold wedge
  fun_prop

structure PeriodicLift (F : Plane → ℝ) (a b : ℤ) : Prop where
  smooth : ContDiff ℝ 2 F
  first : ∀ z, F (z + (1,0)) = F z + a
  second : ∀ z, F (z + (0,1)) = F z + b

namespace PeriodicLift

variable {F G : Plane → ℝ} {a b c d : ℤ} (hF : PeriodicLift F a b) (hG : PeriodicLift G c d)

theorem derivative_shift {v : Plane} {t : ℝ} (h : ∀ z, F (z+v) = F z + t) (z : Plane) :
    fderiv ℝ F (z+v) = fderiv ℝ F z := by
  rw [← fderiv_comp_add_right,funext h,fderiv_add_const]

include hF

theorem integral_first : (∫ t : ℝ in 0..1, fderiv ℝ F (t,0) (1,0)) = a := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => F (s,0)) (fderiv ℝ F (t,0) (1,0)) t := by
    intro t
    have h := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))
    exact ((hF.smooth.differentiable (by simp)) (t,0)).hasFDerivAt.comp_hasDerivAt t h
  have hc := hF.smooth.continuous_fderiv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => fderiv ℝ F (t,0) (1,0)) by fun_prop).intervalIntegrable _ _)]
  have e := hF.first (0,0)
  simp at e
  linarith

theorem integral_second : (∫ t : ℝ in 0..1, fderiv ℝ F (0,t) (0,1)) = b := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => F (0,s)) (fderiv ℝ F (0,t) (0,1)) t := by
    intro t
    have h := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
    exact ((hF.smooth.differentiable (by simp)) (0,t)).hasFDerivAt.comp_hasDerivAt t h
  have hc := hF.smooth.continuous_fderiv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => fderiv ℝ F (0,t) (0,1)) by fun_prop).intervalIntegrable _ _)]
  have e := hF.second (0,0)
  simp at e
  linarith

def flux (F G : Plane → ℝ) (v : Plane) (z : Plane) := F z * fderiv ℝ G z v

include hG

theorem flux_deriv (v z : Plane) :
    HasFDerivAt (flux F G v)
      (F z • (fderiv ℝ (fderiv ℝ G) z).flip v + (fderiv ℝ G z v) • fderiv ℝ F z) z := by
  have hc := ((hG.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z)
  have h := ((hF.smooth.differentiable (by simp)) z).hasFDerivAt.mul
    (hc.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  simpa only [ContinuousLinearMap.comp_zero,zero_add] using! h

theorem flux_diff (v : Plane) : Differentiable ℝ (flux F G v) :=
  fun z => (hF.flux_deriv hG v z).differentiableAt

theorem divergence (z : Plane) :
    fderiv ℝ (flux F G (0,1)) z (1,0) + fderiv ℝ (-flux F G (1,0)) z (0,1) =
      wedge F G z := by
  have hs := hG.smooth.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)
  rw [fderiv_neg,(hF.flux_deriv hG _ _).fderiv,(hF.flux_deriv hG _ _).fderiv]
  simp only [add_apply,neg_apply,smul_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,wedge,hs.eq (1,0) (0,1)]
  ring

theorem determinant : (∫ z in square, wedge F G z) = ((a*d-b*c:ℤ) : ℝ) := by
  let V := flux F G (0,1)
  let W := -flux F G (1,0)
  have hV : Differentiable ℝ V := hF.flux_diff hG _
  have hW : Differentiable ℝ W := (hF.flux_diff hG _).neg
  have ht : (∫ z in square, wedge F G z) =
      (((∫ t : ℝ in 0..1, W (t,1)) - ∫ t : ℝ in 0..1, W (t,0)) +
        ∫ t : ℝ in 0..1, V (1,t)) - ∫ t : ℝ in 0..1, V (0,t) := by
    have e : (fun z => fderiv ℝ V z (1,0) + fderiv ℝ W z (0,1)) = wedge F G :=
      funext (hF.divergence hG)
    rw [← e]
    exact integral_divergence_prod_Icc_of_hasFDerivAt_of_le V W (fderiv ℝ V) (fderiv ℝ W)
      (0,0) (1,1) ⟨zero_le_one,zero_le_one⟩ hV.continuous.continuousOn
      hW.continuous.continuousOn (fun z _ => (hV z).hasFDerivAt) (fun z _ => (hW z).hasFDerivAt)
      (by rw [e]; exact (wedge_cont hF.smooth hG.smooth).integrableOn_Icc)
  have htV : ∀ t : ℝ, V (1,t) - V (0,t) = (a:ℝ) * fderiv ℝ G (0,t) (0,1) := by
    intro t
    have e := hF.first (0,t)
    have e' := derivative_shift hG.first (0,t)
    simp at e e'
    simp only [V,flux,e,e']
    ring
  have htW : ∀ t : ℝ, W (t,1) - W (t,0) = -(b:ℝ) * fderiv ℝ G (t,0) (1,0) := by
    intro t
    have e := hF.second (t,0)
    have e' := derivative_shift hG.second (t,0)
    simp at e e'
    simp only [W,Pi.neg_apply,flux,e,e']
    ring
  have hiV (x : ℝ) := (show Continuous (fun t : ℝ => V (x,t)) from
    hV.continuous.comp (by fun_prop)).intervalIntegrable (μ := volume) 0 1
  have hiW (x : ℝ) := (show Continuous (fun t : ℝ => W (t,x)) from
    hW.continuous.comp (by fun_prop)).intervalIntegrable (μ := volume) 0 1
  rw [ht,add_sub_assoc,← intervalIntegral.integral_sub (hiW 1) (hiW 0),
    ← intervalIntegral.integral_sub (hiV 1) (hiV 0),funext htV,funext htW,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hG.integral_first,hG.integral_second]
  push_cast
  ring

theorem determinant_zero {A : Plane → ℝ} {K : ℝ} (hA : IntegrableOn A square)
    (hw : ∀ z ∈ square, |wedge F G z| ≤ K * A z) (hs : K * (∫ z in square, A z) < 1) :
    a*d - b*c = 0 := by
  have hi : IntegrableOn (wedge F G) square :=
    (wedge_cont hF.smooth hG.smooth).integrableOn_Icc
  have hm := integral_mono_ae hi.abs (hA.const_mul K)
    ((ae_restrict_mem (show MeasurableSet square from measurableSet_Icc)).mono hw)
  rw [integral_const_mul] at hm
  have ht := norm_integral_le_integral_norm (μ := volume.restrict square) (wedge F G)
  simp only [Real.norm_eq_abs] at ht
  rw [hF.determinant hG] at ht
  have h : |a*d-b*c| < 1 := by exact_mod_cast ht.trans_lt (hm.trans_lt hs)
  rw [abs_lt] at h
  omega


end PeriodicLift

end Cut

end StationaryEnds.RiemannianAppendix
