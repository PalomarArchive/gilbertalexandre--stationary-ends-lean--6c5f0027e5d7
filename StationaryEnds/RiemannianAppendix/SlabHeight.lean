module

public import StationaryEnds.RiemannianAppendix.PatchSlab
public import StationaryEnds.RiemannianAppendix.CalibrationCollar

/-!
# Physical height and the projection of a narrow slab
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable (F : GradientFlow C Φ T)

namespace MetricFace

open Calibration

variable (B : MetricFace C Φ μ P)

theorem vertical_dist (hD : 0 < D) {x : X} (hx : x ∈ frontier P.U)
    {t : ℝ} (ht : |t| ≤ width w) :
    dist (B.F.toFlow.H t x) x ≤ cost D w * R * |t| := by
  let z := Φ.symm x
  let p := fun s : ℝ => B.F.Y.map (z,s)
  let v := B.F.V ∘ p
  have hp : Continuous p := B.F.Y.smooth.continuous.comp
    (show Continuous (fun s : ℝ => (z,s)) by fun_prop)
  have hx' : |T.pull Φ z - T.t| ≤ width w := by
    simp only [RegularCut.pull,Function.comp_apply,z,Φ.apply_symm_apply,
      T.boundary B.scale (P.frontier_subset (T.closed B.scale) hx),sub_self,abs_zero]
    exact (width_pos B.regular).le
  have hh (s r : ℝ) (hs : -width w ≤ s) (hr : r ≤ width w) (hsr : s ≤ r) :
      dist (Φ (p r)) (Φ (p s)) ≤ cost D w * R * |r-s| := by
    have ha : IndexForm.Admissible s r p v :=
      ⟨fun y _ => B.F.Y.solve z y,(B.F.smooth.continuous.comp hp).continuousOn⟩
    refine (B.physical.segment_length hsr ha).trans ((Real.le_norm_self _).trans
      (intervalIntegral.norm_integral_le_of_norm_le_const ?_))
    intro y hy
    rw [uIoc_of_le hsr] at hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact vertical_speed B hD (B.F.narrow_flow B.regular hx'
      (abs_le.mpr ⟨hs.trans hy.1.le,hy.2.trans hr⟩))
  have he : Φ (p 0) = x := by simp [p,z,B.F.Y.zero]
  change dist (Φ (p t)) x ≤ _
  rcases le_total 0 t with ht' | ht'
  · simpa only [he,sub_zero] using hh 0 t (by linarith [(width_pos B.regular)])
      (abs_le.mp ht).2 ht'
  · rw [dist_comm]
    simpa only [he,zero_sub,abs_neg] using hh t 0 (abs_le.mp ht).1
      (width_pos B.regular).le ht'

def height (D w b : ℝ) := min (width w) (b/2 / cost D w)

theorem height_pos (hD : 0 < D) (hw : 0 < w) {b : ℝ} (hb : 0 < b) : 0 < height D w b :=
  lt_min (width_pos hw) (div_pos (half_pos hb) (cost_pos hD hw))

theorem slab_near (hD : 0 < D) {b : ℝ} :
    ∀ z ∈ B.F.slab P (height D w b), ∃ y ∈ frontier P.U, dist z y ≤ b*R/2 := by
  rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
  have hd : |t| ≤ height D w b := abs_le.mpr ht
  refine ⟨y,hy,(B.vertical_dist hD hy (hd.trans (min_le_left _ _))).trans ?_⟩
  have hc := (le_div_iff₀ (cost_pos hD B.regular)).mp (hd.trans (min_le_right _ _))
  linarith [mul_le_mul_of_nonneg_left hc B.scale.le]

end MetricFace

end Cut

end StationaryEnds.RiemannianAppendix
