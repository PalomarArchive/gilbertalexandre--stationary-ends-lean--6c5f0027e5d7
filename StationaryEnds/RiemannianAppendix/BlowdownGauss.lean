module

public import StationaryEnds.RiemannianAppendix.BlowdownMetricCone
public import StationaryEnds.RiemannianAppendix.BlowdownLinkMetric

/-!
# Scalar and radial curvature identities for a saturated column

The scalar contraction in the orthonormal frame is twice the sum of
three sectional curvatures. Inserting the radial vanishing and the
Gauss identity gives the required physical scalar limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Chart Completion.Coupled.Ernst

variable {X Y : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {e : Plane → Y}
  {t : ℝ} {H : E3 → Bil3}

namespace Slice

variable (A : Slice Φ o g S U e t H)

include A in
lemma sectional (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (h₀ : H 0 = flatMetric) (i j : Fin 3) :
    dual i (R H 0 (base i) (base j) (base j)) = dual j (R H 0 (base j) (base i) (base i)) := by
  have hh := A.skew C hS (base i) (base j) (base j) (base i)
  rw [(A.symmetric C).self_of_nhds _ (base i),h₀,flat_dual,flat_dual] at hh
  rw [R_swap H 0 (base j),map_neg]
  linarith

include A in
theorem scalar (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (h₀ : H 0 = flatMetric) :
    Scal H 0 = 2 * (Ric H 0 (base 0) (base 0) + dual 1 (R H 0 (base 1) (base 2) (base 2))) := by
  have he (i : Fin 3) : raised (H 0) (dual i) = base i := by
    apply (nondegenerate A.pos).injective
    refine ContinuousLinearMap.ext fun u => ?_
    rw [raised_pair A.pos,h₀,flat_dual]
  simp only [Scal,he,Ric,Fin.sum_univ_three,R_zero,map_zero]
  linarith [A.sectional C hS h₀ 0 1,A.sectional C hS h₀ 0 2,A.sectional C hS h₀ 2 1]

end Slice

namespace Column

variable [MetricSpace Y] {y : Y} {A : Column Φ o g S U y}

def curvature (A : Column Φ o g S U y) := K (A.H 1)

theorem Cone.gauss (hc : A.Cone) (C : MetricConnection g) (hS : Tendsto S atTop atTop) :
    Scal (A.H 1) 0 = 2 * (A.curvature - 1) := by
  have h₀ := A.flat C
  have h := (A.slice 1 band_one).radial C one_pos hS
  have he := Radial.gauss h h₀ (hc.umbilic 1 band_one _ (by simp))
    (hc.umbilic 1 band_one _ (by simp))
  rw [(A.slice 1 band_one).scalar C hS h₀,hc.zero _ band_one,curvature,he]
  ring

lemma Cone.radial (hc : A.Cone) (ht : t ∈ band) {v : E3} (hv : transverse v = 0) :
    Ric (A.H t) 0 v v = 0 := by
  have he : v = dual 0 v • base 0 := by
    rwa [← sub_eq_zero,← tangent_eq,tangent_eq_transverse]
  have hh := hc.zero t ht
  unfold Ric at hh ⊢
  conv_lhs => rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul,← Finset.mul_sum,hh,mul_zero]

theorem Cone.radial_limit (hc : A.Cone) (C : MetricConnection g)
    (hS : Tendsto S atTop atTop) (ht : t ∈ band)
    {a : ℕ × E3 → E3} {a₀ : E3} (ha : Tendsto a (around 0) (𝓝 a₀))
    (hr : transverse a₀ = 0) :
    let T := fun n => U n ∘ normalMap t A.e
    Tendsto (fun p => C.ricci (T p.1 p.2) (fderiv ℝ (T p.1) p.2 (a p))) (around 0)
      (𝓝 0) := by
  have hh := (A.slice _ ht).ricci C hS ha
  simpa only [hc.radial ht hr] using hh

theorem Cone.scalar_limit (hc : A.Cone) (C : MetricConnection g)
    (hS : Tendsto S atTop atTop) {v w : E3 → ℝ}
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    let T := fun n => U n ∘ normalMap 1 A.e
    Tendsto (fun p => S p.1^2 * C.ernstEnergy v w (T p.1 p.2)) (around 0)
      (𝓝 (2 * (A.curvature - 1))) := by
  rw [← hc.gauss C hS]
  exact (A.slice 1 band_one).trace C one_pos hS he

end Column

end StationaryEnds.RiemannianAppendix.Blowdown
