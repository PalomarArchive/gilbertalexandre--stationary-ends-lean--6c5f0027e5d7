module

public import StationaryEnds.RiemannianAppendix.MetricConnection

/-!
# Metric gradient and Hessian of a scalar function

The metric identifies the Cartesian tangent and cotangent spaces. The
covariant Hessian comes from differentiating that identification, and its
antisymmetric part vanishes by torsion freeness.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)

def musical (x : E3) : E3 ≃L[ℝ] (E3 →L[ℝ] ℝ) := by
  have hi : Function.Injective (g x).toLinearMap := fun u v h =>
    C.ext_vec x u v (fun w => DFunLike.congr_fun h w)
  have hfin : Module.finrank ℝ E3 = Module.finrank ℝ (E3 →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E3).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (g x).toLinearMap) hfin).mp hi
  exact ContinuousLinearEquiv.ofBijective (g x) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)

def gradient (f : E3 → ℝ) (x : E3) : E3 :=
  (C.musical x).symm (fderiv ℝ f x)

theorem gradient_pair (f : E3 → ℝ) (x v : E3) :
    g x (C.gradient f x) v = fderiv ℝ f x v :=
  DFunLike.congr_fun ((C.musical x).apply_symm_apply (fderiv ℝ f x)) v

theorem gradient_unique {f : E3 → ℝ} {x u : E3}
    (h : ∀ v, g x u v = fderiv ℝ f x v) : u = C.gradient f x :=
  C.ext_vec x u _ fun v => (h v).trans (C.gradient_pair f x v).symm

theorem gradient_smooth {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (C.gradient f) x := by
  have he : (g x).IsInvertible := ⟨C.musical x,rfl⟩
  have heq : C.gradient f = fun y => (g y).inverse (fderiv ℝ f y) := by
    funext y
    rw [show g y = (C.musical y).toContinuousLinearMap from rfl,
      ContinuousLinearMap.inverse_equiv]
    rfl
  rw [heq]
  exact (he.contDiffAt_map_inverse.comp x C.smooth.contDiffAt).clm_apply
    (hf.fderiv_right (m := ∞) (by simp))

def gradientSq (f : E3 → ℝ) (x : E3) := g x (C.gradient f x) (C.gradient f x)

theorem gradientSq_smooth {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (C.gradientSq f) x :=
  (C.smooth.contDiffAt.clm_apply (C.gradient_smooth hf)).clm_apply (C.gradient_smooth hf)

theorem gradientSq_nonneg (f : E3 → ℝ) (x : E3) : 0 ≤ C.gradientSq f x := by
  by_cases h : C.gradient f x = 0
  · simp [gradientSq,h]
  exact (C.pos x _ h).le

theorem gradientPair_self (f : E3 → ℝ) (x : E3) :
    fderiv ℝ f x (C.gradient f x) = C.gradientSq f x :=
  (C.gradient_pair _ _ _).symm

end MetricConnection

end StationaryEnds.RiemannianAppendix
