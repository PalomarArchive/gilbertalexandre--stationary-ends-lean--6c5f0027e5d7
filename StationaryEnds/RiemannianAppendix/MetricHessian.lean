module

public import StationaryEnds.RiemannianAppendix.MetricGradient

/-!
# Symmetry of the metric Hessian

Directional derivatives of the metric pairing give the Hessian and
the derivative of the gradient norm. The normalized gradient moves a
regular level at unit speed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {f : E3 → ℝ} {x : E3}

/-- Covariant derivative of a vector field. -/
def covD (V : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ V x + C.Γ x (V x)

theorem covD_apply (V : E3 → E3) (x u : E3) :
    C.covD V x u = fderiv ℝ V x u + C.Γ x u (V x) := by
  rw [covD,add_apply,C.torsion]

def hessian (f : E3 → ℝ) (x u v : E3) := g x (C.covD (C.gradient f) x u) v

theorem along_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hf : DifferentiableAt ℝ f x) (a : E3) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f x a) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have h : DifferentiableAt ℝ f (x + (0:ℝ) • a) := by simpa
  simpa [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 hd

theorem hessian_eq (hf : ContDiffAt ℝ ∞ f x) (u v : E3) :
    C.hessian f x u v = fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x (C.Γ x u v) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hg := along_at ((C.gradient_smooth hf).differentiableAt (by simp)) u
  have hh := C.product_rule hd hg (hasDerivAt_const (0:ℝ) v)
  have hf' := (along_at ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) u).clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [C.gradient_pair,zero_smul,add_zero,zero_add,map_zero] at hf' hh
  rw [hessian,C.covD_apply,eq_sub_iff_add_eq]
  exact hh.unique hf'

theorem hessian_symm (hf : ContDiffAt ℝ ∞ f x) (u v : E3) :
    C.hessian f x u v = C.hessian f x v u := by
  rw [C.hessian_eq hf,C.hessian_eq hf,C.torsion x u v,hf.isSymmSndFDerivAt (by simp) u v]

theorem gradientSq_deriv (hf : ContDiffAt ℝ ∞ f x) (u : E3) :
    fderiv ℝ (C.gradientSq f) x u = 2 * C.hessian f x u (C.gradient f x) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hg := along_at ((C.gradient_smooth hf).differentiableAt (by simp)) u
  have hh := C.product_rule hd hg hg
  simp only [zero_smul,add_zero] at hh
  rw [hessian,C.covD_apply,two_mul]
  rw [C.symm x (C.gradient f x)] at hh
  exact (along_at ((C.gradientSq_smooth hf).differentiableAt (by simp)) u).unique hh

def normalized (f : E3 → ℝ) (x : E3) : E3 :=
  (C.gradientSq f x)⁻¹ • C.gradient f x

theorem normalized_smooth (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) :
    ContDiffAt ℝ ∞ (C.normalized f) x :=
  ((C.gradientSq_smooth hf).inv hp.ne').smul (C.gradient_smooth hf)

theorem normalized_speed (hp : 0 < C.gradientSq f x) :
    fderiv ℝ f x (C.normalized f x) = 1 := by
  rw [normalized,map_smul,smul_eq_mul,C.gradientPair_self,inv_mul_cancel₀ hp.ne']

theorem normalized_deriv (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) (u : E3) :
    C.covD (C.normalized f) x u = (C.gradientSq f x)⁻¹ • C.covD (C.gradient f) x u +
      (-(2 * C.hessian f x u (C.gradient f x)) / C.gradientSq f x ^ 2) • C.gradient f x := by
  have hg := along_at ((C.gradient_smooth hf).differentiableAt (by simp)) u
  have hh := along_at ((C.gradientSq_smooth hf).differentiableAt (by simp)) u
  have h := (hh.inv (by simp [hp.ne'])).smul hg
  simp only [Pi.inv_apply,zero_smul,add_zero,C.gradientSq_deriv hf] at h
  have hd := (along_at ((C.normalized_smooth hf hp).differentiableAt (by simp)) u).unique h
  rw [C.covD_apply,C.covD_apply,hd,normalized,map_smul,smul_add]
  abel

theorem normalized_pair (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) (u v : E3) :
    g x (C.covD (C.normalized f) x u) v = C.hessian f x u v / C.gradientSq f x -
      (2 * C.hessian f x u (C.gradient f x) * g x (C.gradient f x) v) / C.gradientSq f x ^ 2 := by
  rw [C.normalized_deriv hf hp,map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  unfold hessian
  ring

end MetricConnection

end StationaryEnds.RiemannianAppendix
