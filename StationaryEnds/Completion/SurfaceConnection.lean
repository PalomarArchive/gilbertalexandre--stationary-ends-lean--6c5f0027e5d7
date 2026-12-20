module

public import StationaryEnds.Completion.SurfaceSymbol

/-!
# The connection on the tangent planes

The corrected ambient connection agrees on tangent sections with
orthogonal projection of the metric covariant derivative. Composing
twice identifies its commutator with the physical surface curvature.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f : E3 → ℝ} {x : E3} {A : ChristoffelField} {V : E3 → E3}

def alongField (A : ChristoffelField) (V : E3 → E3) (a x : E3) :=
  fderiv ℝ V x a + A x a (V x)

def commutator (A : ChristoffelField) (x a b z : E3) :=
  fderiv ℝ A x a b z - fderiv ℝ A x b a z + A x a (A x b z) - A x b (A x a z)

theorem alongField_deriv (hA : ContDiffAt ℝ ∞ A x) (hV : ContDiffAt ℝ ∞ V x) (a b : E3) :
    fderiv ℝ (alongField A V b) x a = fderiv ℝ (fderiv ℝ V) x a b +
      (fderiv ℝ A x a b (V x) + A x b (fderiv ℝ V x a)) := by
  have h₁ := (((hV.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b x))
  have h₂ := (((hA.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const b x)).clm_apply (hV.differentiableAt (by simp)).hasFDerivAt)
  unfold alongField
  rw [(h₁.fun_add h₂).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,zero_apply,
    map_zero,zero_add]
  abel

theorem alongField_commute (hA : ContDiffAt ℝ ∞ A x) (hV : ContDiffAt ℝ ∞ V x) (a b : E3) :
    alongField A (alongField A V b) a x - alongField A (alongField A V a) b x =
      commutator A x a b (V x) := by
  conv_lhs => lhs; rw [alongField]
  conv_lhs => rhs; rw [alongField]
  rw [alongField_deriv hA hV,alongField_deriv hA hV,
    hV.isSymmSndFDerivAt (by simp) a b]
  simp only [alongField,map_add,commutator]
  abel

theorem adjustment_formula (C : MetricConnection g) (f : E3 → ℝ) (x a b : E3) :
    adjustmentL C f x a b = C.Γ x a b +
      (fderiv ℝ (fderiv ℝ f) x a b - fderiv ℝ f x (C.Γ x a b)) • C.normalized f x := rfl

theorem adjustment_normal (C : MetricConnection g) (hp : 0 < C.gradientSq f x) (a b : E3) :
    fderiv ℝ f x (adjustmentL C f x a b) = fderiv ℝ (fderiv ℝ f) x a b := by
  rw [adjustment_formula,map_add,map_smul,C.normalized_speed hp,smul_eq_mul,mul_one]
  ring

theorem adjustment_symm (C : MetricConnection g) (hf : ContDiffAt ℝ ∞ f x) (a b : E3) :
    adjustmentL C f x a b = adjustmentL C f x b a := by
  rw [adjustment_formula,adjustment_formula,C.torsion,hf.isSymmSndFDerivAt (by simp) a b]

theorem alongField_eq (C : MetricConnection g) (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hV : DifferentiableAt ℝ V x) (ht : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (V y) = 0) (a : E3) :
    alongField (adjustmentL C f) V a x = C.surfaceD f V a x := by
  have he : (fun y => fderiv ℝ f y (V y)) =ᶠ[𝓝 x] fun _ => 0 := ht
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(hf.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv,fderiv_const_apply] at hh
  have hw := DFunLike.congr_fun hh a
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply] at hw
  rw [alongField,adjustment_formula,surfaceD,MetricConnection.tangent,MetricConnection.project,
    covAlong,C.covD_apply,map_add]
  rw [eq_neg_of_add_eq_zero_right hw]
  module

theorem MetricLevel.alongField_eq (M : MetricLevel C f S) (hx : x ∈ S)
    (hV : ContDiffAt ℝ ∞ V x) (ht : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (V y) = 0) (a : E3) :
    alongField (adjustmentL C f) V a =ᶠ[𝓝 x] C.surfaceD f V a := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ f) x := (M.smoothLevel _ hx).fderiv_right (by simp)
  filter_upwards [hf.eventually (by simp),
    (hV.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),ht.eventually_nhds]
    with y hy hv he
  exact Surface.alongField_eq C (hy.differentiableAt one_ne_zero)
    (hv.differentiableAt one_ne_zero) he a

theorem MetricLevel.alongField_twice (M : MetricLevel C f S) (hx : x ∈ S)
    (hV : ContDiffAt ℝ ∞ V x) (ht : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (V y) = 0)
    (a b : E3) :
    alongField (adjustmentL C f) (alongField (adjustmentL C f) V b) a x =
      C.surfaceD f (C.surfaceD f V b) a x := by
  have hf := M.smoothLevel x hx
  have hp := M.positive x hx
  have he := M.alongField_eq hx hV ht b
  have hh : ContDiffAt ℝ ∞ (C.surfaceD f V b) x :=
    C.tangent_smooth hf hp (C.covAlong_smooth hV b)
  have hk : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (C.surfaceD f V b y) = 0 :=
    ((C.gradientSq_smooth hf).continuousAt.eventually (lt_mem_nhds hp)).mono
      (fun _ h => C.projected_tangent h _)
  rw [← (M.alongField_eq hx hh hk a).self_of_nhds,alongField,he.fderiv_eq,he.self_of_nhds]
  rfl

theorem MetricLevel.commutator_eq (M : MetricLevel C f S) (hx : x ∈ S)
    {z : E3} (hz : fderiv ℝ f x z = 0) (a b : E3) :
    commutator (adjustmentL C f) x a b z = C.surfaceCurvature f x a b z := by
  let V := C.tangent f (fun _ => z)
  have hf := M.smoothLevel x hx
  have hp := M.positive x hx
  have hV : ContDiffAt ℝ ∞ V x := C.tangent_smooth hf hp contDiffAt_const
  have ht : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (V y) = 0 :=
    ((C.gradientSq_smooth hf).continuousAt.eventually (lt_mem_nhds hp)).mono
      (fun _ h => C.projected_tangent h _)
  have hv : V x = z := C.project_eq hz
  have he := alongField_commute (adjustmentL_smooth C f hf hp) hV a b
  rw [M.alongField_twice hx hV ht,M.alongField_twice hx hV ht,hv] at he
  exact he.symm

theorem MetricLevel.commutator_tangent (M : MetricLevel C f S) (hx : x ∈ S)
    {z : E3} (hz : fderiv ℝ f x z = 0) (a b : E3) :
    fderiv ℝ f x (commutator (adjustmentL C f) x a b z) = 0 := by
  rw [M.commutator_eq hx hz,surfaceCurvature]
  simp only [surfaceD,MetricConnection.tangent,map_sub,C.projected_tangent (M.positive _ hx),
    sub_zero]

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
