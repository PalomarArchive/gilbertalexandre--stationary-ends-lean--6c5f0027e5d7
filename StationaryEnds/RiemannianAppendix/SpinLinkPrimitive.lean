module

public import StationaryEnds.RiemannianAppendix.SpinLinkTorus

/-!
# Primitive of a pulled-back closed form on the torus cover
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

def pullback (Y : Plane → E3) (A : Stokes.Form E3) (z : Plane) : Plane →L[ℝ] ℝ :=
  (A (Y z)).comp (fderiv ℝ Y z)

variable {Y : Plane → E3} {A : Stokes.Form E3}

theorem pullback_closed (hY : ContDiff ℝ 2 Y) (z : Plane)
    (hA : Stokes.ClosedAt A (Y z)) :
    Stokes.ClosedAt (pullback Y A) z := by
  have h₁ := (hY.of_le (by simp : (1:ℕ∞ω) ≤ 2)).contDiffAt (x := z)
  have h₂ := hY.contDiffAt (x := z) |>.fderiv_right (m := 1) (by norm_num)
  have hc := hA.1.comp z h₁
  refine ⟨hc.clm_comp h₂,?_⟩
  intro u v
  have hh := ((hA.1.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (h₁.differentiableAt one_ne_zero).hasFDerivAt).clm_comp
      (h₂.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hY.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => (A (Y y)).comp (fderiv ℝ Y y)) z u v = _
  erw [hh.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,hs u v,
    hA.2 (fderiv ℝ Y z u) (fderiv ℝ Y z v)]

theorem covering_primitive (hY : ContDiff ℝ 2 Y)
    (hA : ∀ z, Stokes.ClosedAt A (Y z)) :
    ∃ F : Plane → ℝ, ContDiff ℝ 2 F ∧ ∀ z, HasFDerivAt F (pullback Y A z) z := by
  have hc (z : Plane) := pullback_closed hY z (hA z)
  have h₁ : ContDiff ℝ 1 (pullback Y A) := contDiff_iff_contDiffAt.mpr fun z => (hc z).1
  obtain ⟨F,hF⟩ := (convex_univ (𝕜 := ℝ) (E := Plane)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (h₁.differentiable one_ne_zero).differentiableOn (fun z _ => (hc z).2)
  have hd (z : Plane) := hF z (mem_univ z)
  refine ⟨F,?_,hd⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨fun z => (hd z).differentiableAt,by simp,?_⟩
  rwa [show fderiv ℝ F = pullback Y A from funext fun z => (hd z).fderiv]

theorem covering_shift (hY : ContDiff ℝ 2 Y) {v : Plane} (hp : Function.Periodic Y v)
    {F : Plane → ℝ} (hF : ∀ z, HasFDerivAt F (pullback Y A z) z) (z : Plane) :
    F (z+v) = F z + (F v - F 0) := by
  have hc : Differentiable ℝ F := fun y => (hF y).differentiableAt
  have hd : Differentiable ℝ (fun y => F (y+v)) := by fun_prop
  have he (y : Plane) : fderiv ℝ (fun y => F (y+v) - F y) y = 0 := by
    rw [fderiv_fun_sub (hd y) (hc y),fderiv_comp_add_right,(hF _).fderiv,
      (hF y).fderiv,pullback,pullback,hp,periodic_derivative hp (hY.differentiable (by simp) _),
      sub_self]
  have hh := is_const_of_fderiv_eq_zero (hd.sub hc) he z 0
  simp only [Pi.sub_apply,zero_add] at hh
  linarith

end StationaryEnds.RiemannianAppendix.Cut.Spin
