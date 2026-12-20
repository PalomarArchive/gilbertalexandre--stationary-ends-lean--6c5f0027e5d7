module

public import StationaryEnds.Completion.FrameBlend
public import StationaryEnds.Completion.CoframeCorrection
public import StationaryEnds.Completion.FlatGeometry

/-!
# Global frame and improved exterior chart

The blended coframe retains the metric and covariant derivative
estimates on each sector. Torsion freeness bounds its exterior
derivative, so the radial correction and integration results apply.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6


open Elliptic Coupled.Ernst
open scoped RealInnerProductSpace

namespace Frame

variable {S : Scale R3} {Q : MetricField} {Γ : R3 → Acceleration}
  {F G H : R3 → SpatialEnd}

theorem Close.bound (h : Close S H F) (hf : Transported S (physicalForm Q) Γ id F)
    (n : ℕ) : Estimate S n 0 H :=
  (((h.rate n).weaken (show -(3/2:ℝ) ≤ 0 by norm_num)).add (hf.bound n)).congr
    (Eventually.of_forall fun x => sub_add_cancel _ _)

theorem Close.metric (h : Close S H F) (hf : Transported S (physicalForm Q) Γ id F)
    (n : ℕ) (i j : Fin 3) :
    Estimate S n (-(3/2)) (fun x => ⟪H x (ev i), H x (ev j)⟫ - Q x i j) := by
  have ha (i : Fin 3) := (h.rate n).map (ContinuousLinearMap.apply ℝ R3 (ev i))
  have hb := (hf.bound n).map (ContinuousLinearMap.apply ℝ R3 (ev i))
  have hc := (h.bound hf n).map (ContinuousLinearMap.apply ℝ R3 (ev j))
  have h₁ := hb.bilinear (ha j) (innerSL ℝ)
  have h₂ := (ha i).bilinear hc (innerSL ℝ)
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  apply (h₁.add h₂).congr
  filter_upwards [hf.metric] with x hx
  have he : ⟪F x (ev i), F x (ev j)⟫ = Q x i j := by
    rw [← gram_apply,hx,id_eq,physical_entry]
  change ⟪F x (ev i), (H x - F x) (ev j)⟫ + ⟪(H x - F x) (ev i), H x (ev j)⟫ = _
  rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,he]
  ring

theorem Close.error_estimate {U : Set R3} {hu : IsOpen U}
    (h : Close (cartesian.onOpen hu) H F)
    (hf : Transported (cartesian.onOpen hu) (physicalForm Q) Γ id F)
    (hg : Geometry (physicalForm Q) Γ)
    (n : ℕ) : Estimate (cartesian.onOpen hu) n (-(5/2)) (error Γ id H) := by
  have hb := (h.rate (n+1)).derivative
  rw [show -(3/2:ℝ) - 1 = -(5/2) by norm_num] at hb
  have hc := ((h.rate n).map (ContinuousLinearMap.mul ℝ SpatialEnd)).clm_comp
    ((hg.connection n).onOpen hu)
  rw [show -(3/2:ℝ) + -1 = -(5/2) by norm_num] at hc
  apply (((hf.derivative n).add hb).sub hc).congr
  filter_upwards [hf.smooth,h.smooth] with x hx hy
  rw [fderiv_fun_sub (hy.differentiableAt (by simp)) (hx.differentiableAt (by simp))]
  apply ContinuousLinearMap.ext
  intro u
  simp only [sub_apply,add_apply,error_apply,fderiv_id,ContinuousLinearMap.id_apply,id_eq,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ F x u - F x * Γ x u + (fderiv ℝ H x u - fderiv ℝ F x u) -
    (H x - F x) * Γ x u = _
  rw [sub_mul]
  abel

theorem Geometry.curl (hg : Geometry (physicalForm Q) Γ)
    (hd : ∀ n, Estimate cartesian n (-(5/2)) (error Γ id H)) (n : ℕ) :
    Estimate cartesian n (-(5/2)) (fun x => fderiv ℝ H x - (fderiv ℝ H x).flip) := by
  apply ((hd n).sub ((hd n).map AlmostClosedCoframe.flipMap)).congr
  filter_upwards [hg.symmetric] with x hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change error Γ id H x u v - error Γ id H x v u = _
  simp only [error_apply,fderiv_id,id_eq,ContinuousLinearMap.id_apply,sub_apply,
    ContinuousLinearMap.flip_apply]
  change (fderiv ℝ H x u v - H x (Γ x u v)) - (fderiv ℝ H x v u - H x (Γ x v u)) = _
  rw [hx u v]
  abel

theorem Geometry.small_derivative (hg : Geometry (physicalForm Q) Γ)
    (hb : Estimate cartesian 0 0 H) (hd : Estimate cartesian 0 (-(5/2)) (error Γ id H)) :
    Tendsto (fun x => ‖x‖ * ‖fderiv ℝ H x‖) infinity (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := hb.growth
  have hh := ((radius_estimates 0).1.smul hd).growth.tendsToZero (by norm_num)
  have ht := (hg.small.const_mul C).add hh.norm
  simp only [norm_smul,norm_norm,norm_zero,mul_zero,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [hc] with x hx
  rw [Real.rpow_zero,mul_one] at hx
  have hm : ‖ContinuousLinearMap.mul ℝ SpatialEnd (H x)‖ ≤ C :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (H x))
      (fun v => norm_mul_le (H x) v)).trans hx
  rw [derivative_id Γ H x,← mul_assoc C,mul_comm C,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) _)) (norm_nonneg _)

/-- The two local parallel frames determine an almost-closed coframe
on the entire end. -/
theorem Geometry.glue_frames (hg : Geometry (physicalForm Q) Γ)
    (hf : Transported (cartesian.onOpen (sector_open (ev 0))) (physicalForm Q) Γ id F)
    (hk : Transported (cartesian.onOpen (sector_open (ev 1))) (physicalForm Q) Γ id G)
    (he : ∀ᶠ r : ℝ in atTop, F (r • ev 1) = G (r • ev 1)) :
    ∃ H, AlmostClosedCoframe Q H := by
  obtain ⟨h₁,h₂⟩ := hg.blend_close hf hk he
  have hb (n : ℕ) : Estimate cartesian n 0 (blend F G) :=
    (h₁.bound hf n).cover (h₂.bound hk n) cover_sectors rfl rfl
  have hd (n : ℕ) : Estimate cartesian n (-(5/2)) (error Γ id (blend F G)) :=
    (h₁.error_estimate hf hg n).cover (h₂.error_estimate hk hg n) cover_sectors rfl rfl
  exact ⟨blend F G,(eventually_sup.mpr ⟨h₁.smooth,h₂.smooth⟩).filter_mono cover_sectors,
    hg.curl hd,hb,hg.small_derivative (hb 0) (hd 0),
    fun n i j => (h₁.metric hf n i j).cover (h₂.metric hk n i j) cover_sectors rfl rfl⟩

end Frame

open StationaryEnds.Completion.Frame

/-- The sector transport data give a smooth global chart on a target
exterior with the improved all-orders metric decay. -/
theorem Coupled.Ernst.FlatChart.glue_frames {Q : MetricField} {Γ : R3 → Acceleration}
    {F G : R3 → SpatialEnd} (h : FlatChart Q) (hg : Geometry (physicalForm Q) Γ)
    (hf : Transported (cartesian.onOpen (sector_open (ev 0))) (physicalForm Q) Γ id F)
    (hk : Transported (cartesian.onOpen (sector_open (ev 1))) (physicalForm Q) Γ id G)
    (he : ∀ᶠ r : ℝ in atTop, F (r • ev 1) = G (r • ev 1)) :
    ∃ e : OpenPartialHomeomorph R3 R3, ImprovedExterior Q e := by
  obtain ⟨H,hH⟩ := hg.glue_frames hf hk he
  obtain ⟨e,he,_⟩ := hH.chart h
  exact ⟨e,he⟩

end StationaryEnds.Completion
