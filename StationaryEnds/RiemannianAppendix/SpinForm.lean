module

public import StationaryEnds.RiemannianAppendix.SpinRampLocal
public import StationaryEnds.RiemannianAppendix.SpinLinkParity

/-!
# Relative three-dimensional degree

Stokes on the physical domain relates the weighted Jacobian
to integrals over the parametrized boundary tori.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Degree hiding triple det3

variable {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}

def capFlux (d : Quat) (b : ℝ → ℝ) (F : Plane → Quat) : ℝ :=
  ∫ z in square, b (height3 d (F z)) *
    jac3 d (F z) (fderiv ℝ F z (1,0)) (fderiv ℝ F z (0,1))

def Alternating (W : E3 → E3 → ℝ) : Prop :=
  ∃ L : E3 →L[ℝ] E3 →L[ℝ] ℝ, ∀ u v, W u v = L u v ∧ W u v = -W v u

theorem alternating_of {W : E3 → E3 → ℝ}
    (ha : ∀ u v w, W (u+v) w = W u w + W v w)
    (hs : ∀ (r:ℝ) u v, W (r • u) v = r * W u v)
    (ht : ∀ u v, W u v = -W v u) : Alternating W := by
  let M := LinearMap.mk₂ ℝ W ha hs
    (by intro u v w; rw [ht,ha,ht u v,ht u w]; ring)
    (by intro r u v; rw [ht,hs,ht u v,smul_eq_mul]; ring)
  exact ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp M),
    fun u v => ⟨rfl,ht u v⟩⟩

theorem form3_alternating (d : Quat) (b : ℝ → ℝ) (U : E3 → Quat) (x : E3) :
    Alternating (form3 d b U x) := by
  apply alternating_of
  · intro u v w
    simp [form3,jac3,det3]
    ring
  · intro r u v
    simp [form3,jac3,det3]
    ring
  · intro u v
    unfold form3
    rw [jac3_swap, mul_neg]

theorem BoundaryStokes.scalar (h : BoundaryStokes S Y sign)
    (hS : MeasurableSet S) (hy : ∀ i z, Y i z ∈ S) (hY : ∀ i, Differentiable ℝ (Y i))
    {U : E3 → Quat} (hU : ∀ x ∈ S, ContDiffAt ℝ 2 U x)
    (hu : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, unit (U y))
    {d : Quat} (hd : unit d) {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) :
    (∫ x in S, multiplier 3 b (height3 d (U x)) * chartJac3 U x) =
      ∑ i, (sign i : ℝ) * capFlux d b (U ∘ Y i) := by
  refine Eq.trans ?_ ((h (form3 d b U) (fun x hx => form3_smooth _ hb (hU x hx))
    (fun x _ => form3_alternating _ _ _ x)).trans ?_)
  · exact setIntegral_congr_fun hS
      (fun x hx => (form3_derivative hd hb (hU x hx) (hu x hx) _ _ _).symm)
  · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    unfold capFlux
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    rw [fderiv_comp z ((hU _ (hy i z)).differentiableAt (by norm_num)) (hY i z)]
    rfl

end Spin

end StationaryEnds.RiemannianAppendix.Cut
