module

public import StationaryEnds.RiemannianAppendix.TurnComponents

/-!
# Pointwise physical control by the gradient and second fundamental form
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace MetricConnection


variable {g : E3 → Bil3} (C : MetricConnection g) {f : E3 → ℝ} {x : E3}
  {t s d : ℝ} {V : E3}

theorem norm_split (hp : 0 < C.gradientSq f x) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hd : normAt g (x,C.normalized f x) ≤ d) (hn : |fderiv ℝ f x V| ≤ s)
    (h : ∀ Y, fderiv ℝ f x Y = 0 → |g x V Y| ≤ t * normAt g (x,Y)) :
    normAt g (x,V) ≤ t + s*d := by
  have hdn : 0 ≤ d := (sqrt_nonneg _).trans hd
  by_cases hv : V = 0
  · simpa [hv,normAt] using add_nonneg ht (mul_nonneg hs hdn)
  have hx := C.pos x V hv
  have hvp : 0 < normAt g (x,V) := sqrt_pos.mpr hx
  have he : g x V V = g x V (C.project f x V) +
      fderiv ℝ f x V * g x V (C.normalized f x) := by
    rw [project,map_sub,map_smul,smul_eq_mul,sub_add_cancel]
  have h₁ : normAt g (x,C.project f x V) ≤ normAt g (x,V) :=
    Real.sqrt_le_sqrt (C.orthogonal_projection hp V)
  have h₂ := (h _ (C.projected_tangent hp V)).trans (mul_le_mul_of_nonneg_left h₁ ht)
  have h₃ := (C.abs_metric_le x V (C.normalized f x)).trans
    (mul_le_mul_of_nonneg_left hd hvp.le)
  apply (mul_le_mul_iff_left₀ hvp).mp
  calc
    _ = |g x V V| := by simp only [normAt,Real.mul_self_sqrt hx.le,abs_of_pos hx]
    _ ≤ _ := by
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact (add_le_add h₂ (mul_le_mul hn h₃ (abs_nonneg _) hs)).trans_eq (by ring)

end MetricConnection

namespace Cut.Angles

open Calibration Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)

variable [BorelSpace X] [LocallyConnectedSpace X]
  {L : ℝ} {u : E3 → ℝ} {M : Plane ≃L[ℝ] Plane}
include B

theorem turnRate_bound (hD : 0 < D) (hb : T.Bounds C Φ L)
    (h : A.FlatGram g u M) {z : Plane} (hu : DifferentiableAt ℝ u (A.u z)) (v : Plane) :
    R * normAt g (A.u z,A.turnRate C z v) ≤
      (2*R*gradNorm C (T.pull Φ) u (A.u z) + 9*L*cost D w) *
      normAt g (A.u z,fderiv ℝ A.u z v) := by
  have hR := B.scale
  have hs := A.in_strip B z
  have hv : 0 ≤ normAt g (A.u z,fderiv ℝ A.u z v) := sqrt_nonneg _
  have hn := B.hessian_le hb hs (fderiv ℝ A.u z v) (A.unitTangent g z)
  rw [A.unit_length C,mul_one,← abs_neg,← A.turnRate_normal h hu B] at hn
  have ht : 0 ≤ 2 * gradNorm C (T.pull Φ) u (A.u z) *
      normAt g (A.u z,fderiv ℝ A.u z v) :=
    mul_nonneg (mul_nonneg (by norm_num) (gradNorm_nonneg _ _ _ _)) hv
  have he := C.norm_split (B.F.positive _ hs) ht ((abs_nonneg _).trans hn)
    (B.normalized_bound hD hs) hn (fun _ => A.turnRate_tangent h hu B v)
  refine (mul_le_mul_of_nonneg_left he hR.le).trans_eq ?_
  field_simp

end Cut.Angles

end StationaryEnds.RiemannianAppendix
