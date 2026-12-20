module

public import StationaryEnds.RiemannianAppendix.BlowdownAngles

/-!
# The differential of the polar development

Radial and azimuthal metric speeds determine two columns of the
angular differential. The distance to the pole cannot change faster
than length along any linear combination of those columns. Varying that
combination gives their orthogonality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

private lemma three_norm (u v w : E3) (a b c : ℝ) :
    ‖a • u + b • v + c • w‖^2 =
      a^2 * ‖u‖^2 + b^2 * ‖v‖^2 + c^2 * ‖w‖^2 +
      2*a*b*⟪u,v⟫ + 2*a*c*⟪u,w⟫ + 2*b*c*⟪v,w⟫ := by
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

private lemma cross_zero (v w : E3) (hv : ‖v‖^2 = 1)
    (h : ∀ b : ℝ, b^2 ≤ ‖b • v + w‖^2) : ⟪v,w⟫ = 0 := by
  by_contra hne
  let b := -(‖w‖^2+1) / (2*⟪v,w⟫)
  have he : 2*b*⟪v,w⟫ = -(‖w‖^2+1) := by
    unfold b
    field_simp
  have hb := h b
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hv,
    real_inner_smul_left] at hb
  linarith

private lemma combine_columns {u v w : E3} {t s : ℝ}
    (huv : ∀ a b : ℝ, ‖a • u + b • v‖^2 = (a/t)^2 + b^2)
    (huw : ∀ a : ℝ, ‖a • u + w‖^2 = (a/t)^2 + s^2)
    (hvw : ∀ b : ℝ, b^2 ≤ ‖b • v + w‖^2) (a b c : ℝ) :
    ‖a • u + b • v + c • w‖^2 = (a/t)^2 + b^2 + (c*s)^2 := by
  have hu : ‖u‖^2 = (1/t)^2 := by simpa using huv 1 0
  have hv : ‖v‖^2 = 1 := by
    have h := huv 0 1
    rw [zero_smul,zero_add,one_smul,zero_div,zero_pow (by norm_num),one_pow,zero_add] at h
    exact h
  have hw : ‖w‖^2 = s^2 := by simpa using huw 0
  have h₁ := huv 1 1
  have h₂ := huw 1
  rw [one_smul,one_smul,norm_add_sq_real,hu,hv] at h₁
  rw [one_smul,norm_add_sq_real,hu,hw] at h₂
  have h₃ : ⟪u,v⟫ = 0 := by linarith
  have h₄ : ⟪u,w⟫ = 0 := by linarith
  rw [three_norm,hu,hv,hw,h₃,h₄,cross_zero v w hv hvw]
  ring

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ} {L : PolarLink Y K}
  {t θ φ : ℝ} {f : E3 → E3}

lemma AngleLift.columns (hf : AngleLift L (sph t θ φ) f)
    (hm : L.Minimizing) (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hθ : θ ∈ Ioo 0 π) (hφ : φ ∈ azimuths) (ht : 0 < t) (a b c : ℝ) :
    ‖fderiv ℝ f (sph t θ φ) (frame θ φ a (t*b) (t*c))‖^2 =
      (a/t)^2 + b^2 + (c * sin θ)^2 := by
  let J := fderiv ℝ f (sph t θ φ)
  let u := J (sph 1 θ φ)
  let v := t • J (sphT 1 θ φ)
  let w := t • J (sphP 1 θ φ)
  have he (a b c : ℝ) :
      J (frame θ φ a (t*b) (t*c)) = a • u + b • v + c • w := by
    simp only [frame,map_add,map_smul,u,v,w,smul_smul,mul_comm b t,mul_comm c t]
  have hr (a b c : ℝ) : Tendsto (angularRate L θ φ b c) (𝓝[≠] 0)
      (𝓝 (‖a • u + b • v + c • w‖^2 - (a/t)^2)) := by
    rw [← he]
    exact hf.rate hm hK hθ ht a b c
  rw [show fderiv ℝ f (sph t θ φ) = J from rfl,he]
  apply combine_columns
  · intro r s
    have h := tendsto_nhds_unique (hr r s 0) (rate_meridian ha hK hφ hθ s)
    rw [zero_smul,add_zero] at h
    linarith
  · intro r
    have h := tendsto_nhds_unique (hr r 0 1) (rate_angular ha hK hφ hθ)
    rw [zero_smul,add_zero,one_smul] at h
    linarith
  · intro b
    have h := ge_of_tendsto (hr 0 b 1) (rate_lower hm hK hθ φ b 1)
    simpa using h

theorem AngleLift.isometric (hf : AngleLift L (sph t θ φ) f)
    (hm : L.Minimizing) (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hθ : θ ∈ Ioo 0 π) (hφ : φ ∈ azimuths) (ht : 0 < t) (z : E3) :
    t^2 * ‖fderiv ℝ f (sph t θ φ) z‖^2 = ‖z‖^2 := by
  obtain ⟨a,b,c,rfl⟩ := frame_surjective hθ φ z
  have he := hf.columns hm ha hK hθ hφ ht a (b/t) (c/t)
  rw [mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne'] at he
  rw [he,norm_frame]
  field_simp

end StationaryEnds.RiemannianAppendix.Blowdown
