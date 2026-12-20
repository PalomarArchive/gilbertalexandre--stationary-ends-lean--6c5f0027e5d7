module

public import StationaryEnds.RiemannianAppendix.SpinLinkTorus

/-!
# Symmetric secant coordinates on the torus
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

private def shear : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1-z.2/2,z.1+z.2/2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro t y; ext <;> simp <;> ring }

private theorem shear_apply (z : Plane) : shear z = (z.1-z.2/2,z.1+z.2/2) := rfl

private theorem tangent_shear (p : E3) (D : Plane →L[ℝ] E3) :
    Degree.triple p (D (shear (1,0))) (D (shear (0,1))) =
      Degree.triple p (D (1,0)) (D (0,1)) := by
  have he : shear (1,0) = (1,0) + ((0,1):Plane) := by simp [shear_apply]
  have hf : shear (0,1) = (-(1/2):ℝ) • ((1,0):Plane) + (1/2:ℝ) • ((0,1):Plane) := by
    ext <;> simp [shear_apply]
  rw [he,hf,map_add,map_add,map_smul,map_smul]
  simp only [Degree.triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem omega_shear {U : Plane → E3} (h : Differentiable ℝ U) (z : Plane) :
    omega (U ∘ shear) z (1,0) (0,1) = omega U (shear z) (1,0) (0,1) := by
  rw [omega,omega,fderiv_comp z (h _) shear.differentiableAt,shear.hasFDerivAt.fderiv]
  exact tangent_shear _ _

private theorem symmetric_integral {F : Plane → ℝ} (hF : Continuous F)
    (h₁ : Function.Periodic F (1,0)) (h₂ : Function.Periodic F (0,1)) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F (s,t)) =
      ∫ t in (-1/2:ℝ)..(1/2), ∫ s in (0:ℝ)..1, F (s-t/2,s+t/2) := by
  let G : Plane → ℝ := fun z => F (z.1,z.1+z.2)
  have hg : Continuous G := by unfold G; fun_prop
  have hfst (s : ℝ) : (∫ t in (0:ℝ)..1, F (s,t)) =
      ∫ t in (-1/2:ℝ)..(1/2), G (s,t) := by
    have hp : Function.Periodic (fun t => F (s,t)) 1 :=
      fun t => by simpa using h₂ (s,t)
    have ht := intervalIntegral.integral_comp_add_left (a := (-1/2:ℝ)) (b := 1/2)
      (fun t => F (s,t)) s
    rw [show s + 1/2 = s + -1/2 + 1 by ring,hp.intervalIntegral_add_eq _ 0,zero_add] at ht
    exact ht.symm
  have hsnd (t : ℝ) : (∫ s in (0:ℝ)..1, G (s,t)) =
      ∫ s in (0:ℝ)..1, F (s-t/2,s+t/2) := by
    have hp : Function.Periodic (fun s => G (s,t)) 1 := by
      intro s
      simpa [G,add_assoc,add_comm,add_left_comm] using (h₁.add_period h₂) (s,s+t)
    have ht := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1)
      (fun s => G (s,t)) (-(t/2))
    rw [zero_add,add_comm 1,hp.intervalIntegral_add_eq _ 0,zero_add] at ht
    rw [← ht]
    apply intervalIntegral.integral_congr
    intro s _
    simp [G,sub_eq_add_neg,show -(t/2)+t=t/2 by ring,add_assoc]
  have hi : IntegrableOn G (Icc ((0:ℝ),-1/2) (1,1/2)) := hg.integrableOn_Icc
  have he := integral_rectangle (by norm_num) hi
  rw [Measure.volume_eq_prod,← Set.Icc_prod_Icc] at hi he
  rw [setIntegral_prod _ hi] at he
  have hh : (∫ s in (0:ℝ)..1, ∫ t in (-1/2:ℝ)..(1/2), G (s,t)) =
      ∫ t in (-1/2:ℝ)..(1/2), ∫ s in (0:ℝ)..1, G (s,t) := by
    refine Eq.trans ?_ he
    simp_rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2),←integral_Icc_eq_integral_Ioc]
  simp_rw [hfst]
  rw [hh]
  simp_rw [hsnd]

/-- Writing the two circle parameters as midpoint and difference. -/
theorem symmetric_swept {U : Plane → E3} (hU : ContDiff ℝ 1 U)
    (h₁ : Function.Periodic U (1,0)) (h₂ : Function.Periodic U (0,1)) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, omega U (s,t) (1,0) (0,1)) =
      swept (fun z => U (z.1-z.2/2,z.1+z.2/2)) (-1/2) (1/2) := by
  let F := fun z => omega U z (1,0) (0,1)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun _ =>
    continuous_omega hU.contDiffAt _ _
  have hp (v : Plane) (h : Function.Periodic U v) : Function.Periodic F v := by
    intro z
    simp only [F,omega,h z,periodic_derivative h (hU.differentiable one_ne_zero _)]
  refine (symmetric_integral hF (hp _ h₁) (hp _ h₂)).trans ?_
  change _ = swept (U ∘ shear) _ _
  unfold swept areaFn
  simp_rw [omega_shear (hU.differentiable one_ne_zero)]
  rfl

theorem link_swept {p γ : ℝ → E3} (hp : ContDiff ℝ 2 p) (hγ : ContDiff ℝ 2 γ)
    (hpp : Function.Periodic p 1) (hpγ : Function.Periodic γ 1)
    (h : ∀ s t, γ t ≠ p s) :
    Link p γ = swept (fun z : Plane => normal (γ (z.1+z.2/2) - p (z.1-z.2/2)))
      (-1/2) (1/2) := by
  let U := fun z : Plane => normal (γ z.2 - p z.1)
  have hU : ContDiff ℝ 2 U := contDiff_iff_contDiffAt.mpr fun z =>
    ((smooth_normal (sub_ne_zero.mpr (h z.1 z.2))).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp
      z (f := fun w : Plane => γ w.2 - p w.1) (by fun_prop)
  refine symmetric_swept (hU.of_le (by simp)) ?_ ?_
  · intro z
    simp [hpp z.1]
  · intro z
    simp [hpγ z.2]

end StationaryEnds.RiemannianAppendix.Cut.Spin
