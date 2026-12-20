module

public import StationaryEnds.RiemannianAppendix.SurfaceVariation

/-!
# Physical Hessian bound and the normal component of a derivative
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace
open Blowdown MetricConnection

namespace MetricConnection


variable {g : E3 → Bil3} (C : MetricConnection g) {f : E3 → ℝ} {x : E3}

theorem hessian_bound {B : ℝ}
    (hm : ∀ i j, |C.components f x i j| ≤ B) (u w : E3) :
    |C.hessian f x u w| ≤ 9 * B * normAt g (x,u) * normAt g (x,w) := by
  obtain ⟨v,rfl⟩ := frame_onto (C.adapted_ortho f x) u
  obtain ⟨y,rfl⟩ := frame_onto (C.adapted_ortho f x) w
  have h (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v i
  simp only [normAt,frame_pairing (C.adapted_ortho f x),real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  conv_lhs => rw [← axes.sum_repr v,← axes.sum_repr y]
  have hr (v : E3) (i : Fin 3) : axes.repr v i = v i := by simp [axes]
  simp only [hessian,hr,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖y‖ * (‖v‖ * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (h _ _) (mul_le_mul (h _ _) (hm _ _) (abs_nonneg _) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    _ = _ := by simp; ring

end MetricConnection

namespace Cut.MetricFace

open Calibration
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w L : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} (B : MetricFace C Φ μ P)
include B

theorem hessian_le (hb : T.Bounds C Φ L) {x : E3} (hx : x ∈ T.strip Φ) (u v : E3) :
    |C.hessian (T.pull Φ) x u v| ≤
      9 * (L/R^2) * normAt g (x,u) * normAt g (x,v) := by
  refine C.hessian_bound (fun i j => ?_) u v
  have h := hb.hessian x hx i j
  rw [RegularCut.metricHessian,Φ.symm_apply_apply,abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_comm] at h
  exact (le_div_iff₀ (pow_pos B.scale 2)).mpr h

theorem normalized_bound (hD : 0 < D) {x : E3} (hx : x ∈ T.strip Φ) :
    normAt g (x,C.normalized (T.pull Φ) x) ≤ cost D w * R := by
  rw [← (B.F.agree x hx).eq_of_nhds]
  exact vertical_speed B hD hx

end Cut.MetricFace

end StationaryEnds.RiemannianAppendix
