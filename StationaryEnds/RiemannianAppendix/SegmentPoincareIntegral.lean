module

public import StationaryEnds.RiemannianAppendix.SegmentPoincarePolar

/-!
# Integrating from a fixed center

Use polar coordinates for a fixed endpoint. Fubini exchanges the
direction vector and the affine parameter on the outer half of the
ray. The exceptional set is independent of the parameter.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.SegmentPoincare

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x y z : X} {r t : ℝ}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {f G : X → ℝ}
  {v : E3}


open RadialMap
variable {o : X} {r₀ : ℝ} {F : RadialMap y}


variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma weight_continuous (h : Physical μ Φ g) (A : C.Exponential Φ y) (ha : A.Reaches) :
    Continuous ((A.radialMap h ha).weight Φ g) := by
  unfold RadialMap.weight
  rw [A.coordinates]
  exact (ContinuousLinearMap.continuous_det.comp
    (A.smooth.continuous_fderiv (by simp))).abs.mul
      (density_continuous.comp (h.smooth.continuous.comp A.smooth.continuous))

omit [IsFiniteMeasureOnCompacts μ] in
lemma interchange (h : Physical μ Φ g) (A : C.Exponential Φ y) (ha : A.Reaches)
    (hr : 0 < r) (hG : ContinuousOn G (ball x (4*r))) :
    let F := A.radialMap h ha
    (∫⁻ v in directions F μ x r, ∫⁻ t in Ioo (1/2:ℝ) 1,
      ENNReal.ofReal (F.weight Φ g v) * major x r G (F.exp (t • v))) =
    ∫⁻ t in Ioo (1/2:ℝ) 1, ∫⁻ v in directions F μ x r,
      ENNReal.ofReal (F.weight Φ g v) * major x r G (F.exp (t • v)) := by
  let F := A.radialMap h ha
  have h₁ : Continuous (fun p : E3 × ℝ => F.weight Φ g p.1) :=
    (weight_continuous h A ha).comp continuous_fst
  have h₂ : Continuous (fun p : E3 × ℝ => F.exp (p.2 • p.1)) :=
    F.cont.comp (continuous_snd.smul continuous_fst)
  apply MeasureTheory.lintegral_lintegral_swap
  exact (h₁.measurable.ennreal_ofReal.mul
    ((major_measurable hr hG).comp h₂.measurable)).aemeasurable

variable [ProperSpace X]

lemma center (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ z, r₀ < dist (Φ z) o → ∀ u, 0 ≤ C.ricci z u)
    (he : ∀ z ∈ ball x (4*r), r₀ < dist z o) (hy : y ∈ ball x r)
    (hG : ContinuousOn G (ball x (4*r))) (hn : ∀ z ∈ ball x (4*r), 0 ≤ G z)
    (hu : UpperGradient C Φ x r f G) :
    (∫⁻ z in ball x r, cost x r f (y,z) ∂μ) ≤
      ENNReal.ofReal (8*r) * ∫⁻ z, major x r G z ∂μ := by
  obtain ⟨A⟩ := Exponential.nonempty h C y
  have hm := A.reaches h ha
  let F := A.radialMap h hm
  have H : F.GeodesicVariations Φ g o r₀ := A.variations h hm hric
  have hr := dist_nonneg.trans_lt (mem_ball.mp hy)
  let M := major x r G
  let U := directions F μ x r
  let W := fun v => ENNReal.ofReal (F.weight Φ g v)
  let I := Ioo (1/2:ℝ) 1
  rw [integrate_directions h H]
  calc
    _ ≤ ENNReal.ofReal (2*r) * ∫⁻ v in U, ∫⁻ t in I, W v * M (F.exp (t • v)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurable_directions (fun v hv => ?_)
      rw [lintegral_const_mul' (W v) _ ENNReal.ofReal_ne_top,mul_left_comm]
      exact mul_le_mul_right (cost_ray h ha A hm hy hG hn hu hv.1 hv.2.1 (direction_pos hv)) _
    _ ≤ ENNReal.ofReal (2*r) * ∫⁻ _ in I, (8 * ∫⁻ z, M z ∂μ) := by
      have hint := interchange h A hm hr hG
      refine mul_le_mul_right (hint.le.trans ?_) _
      exact setLIntegral_mono' measurableSet_Ioo (fun _ ht => contraction h H hy he ht M)
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioo]
      have h₀ : ENNReal.ofReal (8*r) =
          ENNReal.ofReal (2*r) * 8 * ENNReal.ofReal (1-1/2) := by
        rw [← ENNReal.ofReal_ofNat (n := 8),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [h₀]
      unfold M
      ring

lemma pairs (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ z, r₀ < dist (Φ z) o → ∀ u, 0 ≤ C.ricci z u)
    (hr : 0 < r) (he : ∀ z ∈ ball x (4*r), r₀ < dist z o)
    (hf : ContinuousOn f (ball x (4*r))) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ z ∈ ball x (4*r), 0 ≤ G z) (hu : UpperGradient C Φ x r f G) :
    (∫⁻ y in ball x r, ∫⁻ z in ball x r, ENNReal.ofReal |f y - f z| ∂μ ∂μ) ≤
      ENNReal.ofReal (16*r) * μ (ball x r) * ∫⁻ z, major x r G z ∂μ := by
  let B := ball x r
  let J := fun y z => cost x r f (y,z)
  let L := ∫⁻ z, major x r G z ∂μ
  have hJ : Measurable (Function.uncurry J) := cost_measurable hr hf
  have hj (y : X) : Measurable (J y) := hJ.comp (measurable_const.prodMk measurable_id)
  have hI : Measurable (fun y => ∫⁻ z in B, J y z ∂μ) := hJ.lintegral_prod_right
  have hm : (∫⁻ y in B, ∫⁻ z in B, J y z ∂μ ∂μ) ≤ ENNReal.ofReal (8*r) * L * μ B := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball (fun _ hy => center C h ha hric he hy hG hn hu)
  have hs : (∫⁻ y in B, ∫⁻ z in B, J z y ∂μ ∂μ) =
      ∫⁻ z in B, ∫⁻ y in B, J z y ∂μ ∂μ :=
    (lintegral_lintegral_swap (f := J) hJ.aemeasurable).symm
  calc
    _ ≤ ∫⁻ y in B, ∫⁻ z in B, J y z + J z y ∂μ ∂μ := by
      refine setLIntegral_mono' measurableSet_ball (fun y hy =>
        setLIntegral_mono' measurableSet_ball (fun z hz => ?_))
      obtain ⟨A⟩ := Exponential.nonempty h C y
      exact oscillation_le_cost (A.radialMap h (A.reaches h ha)) hy hz f
    _ ≤ ENNReal.ofReal (8*r)*L*μ B + ENNReal.ofReal (8*r)*L*μ B := by
      simp_rw [lintegral_add_left (hj _)]
      rw [lintegral_add_left hI,hs]
      exact add_le_add hm hm
    _ = _ := by
      rw [show (16:ℝ)*r = 8*r + 8*r by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
      unfold B L
      ring

end StationaryEnds.RiemannianAppendix.SegmentPoincare
