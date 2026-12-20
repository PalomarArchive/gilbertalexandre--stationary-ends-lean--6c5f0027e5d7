module

public import StationaryEnds.RiemannianAppendix.BlowdownAngles

/-!
# Rigidity of angle parametrizations

The initial directions of meridians are parametrized without assuming
an orientation. The unit speed upper bound in chord distance, periodicity
and surjectivity onto the tangent circle determine every inner product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open InnerProductGeometry

lemma chord_formula {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x-y‖ = angle x y * sinc (angle x y / 2) := by
  let d := angle x y
  have hp : 0 ≤ d := angle_nonneg _ _
  have hd : d ≤ π := angle_le_pi _ _
  have he : ‖x-y‖ = 2 * sin (d/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])))).mp
    rw [mul_pow,sin_sq_eq_half_sub,mul_div_cancel₀ _ two_ne_zero,norm_sub_sq_real,hx,hy]
    dsimp only [d]
    rw [cos_angle,hx,hy]
    ring
  rw [he]
  change 2 * sin (d/2) = d * sinc (d/2)
  by_cases h : d = 0
  · simp [h]
  rw [sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
  field_simp

lemma chord_angle {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = arccos (1 - ‖x-y‖^2 / 2) := by
  have h : 1 - ‖x-y‖^2 / 2 = cos (angle x y) := by
    rw [norm_sub_sq_real,cos_angle,hx,hy]
    ring
  rw [h,arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]

lemma small_chord {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y : Plane, ‖x‖ = 1 → ‖y‖ = 1 → ‖x-y‖ < δ →
      angle x y ≤ (1+ε) * ‖x-y‖ := by
  let f (r : ℝ) := (1+ε) * sinc (arccos (1-r^2/2)/2)
  have hc : Continuous f := continuous_const.mul (continuous_sinc.comp
    ((continuous_arccos.comp (continuous_const.sub
      ((continuous_id.pow 2).div_const 2))).div_const 2))
  have he' : 1 < f 0 := by simp [f,he]
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0).eventually (lt_mem_nhds he'))
  refine ⟨δ,hδ,fun x y hx hy hv => ?_⟩
  have h : 1 < f ‖x-y‖ := hh (show ‖x-y‖ ∈ ball (0:ℝ) δ by simpa using hv)
  unfold f at h
  rw [← chord_angle hx hy] at h
  rw [chord_formula hx hy]
  nlinarith [mul_le_mul_of_nonneg_left h.le (angle_nonneg x y)]

lemma azimuth_zero : (0 : ℝ) ∈ azimuths := ⟨le_rfl,by positivity⟩

lemma azimuth_full : 2 * π ∈ azimuths := ⟨by positivity,le_rfl⟩

lemma azimuth_right : π/2 ∈ azimuths := ⟨by positivity,by linarith [pi_pos]⟩

structure CircleTrace (u : ℝ → Plane) : Prop where
  unit : ∀ φ ∈ azimuths, ‖u φ‖ = 1
  periodic : u 0 = u (2*π)
  chord : ∀ φ ∈ azimuths, ∀ ψ ∈ azimuths, ‖u φ-u ψ‖ ≤ |φ-ψ|
  onto : ∀ x : Plane, ‖x‖ = 1 → ∃ φ ∈ azimuths, u φ = x

namespace CircleTrace

variable {u v : ℝ → Plane} {φ ψ : ℝ}

lemma nz (h : CircleTrace u) (hφ : φ ∈ azimuths) : u φ ≠ 0 :=
  norm_pos_iff.mp (by rw [h.unit φ hφ]; exact one_pos)

lemma partition (h : CircleTrace u) (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths)
    (hle : φ ≤ ψ) {ε : ℝ} (he : 0 < ε) :
    angle (u φ) (u ψ) ≤ (1+ε) * (ψ-φ) := by
  obtain ⟨δ,hδ,hc⟩ := small_chord he
  obtain ⟨n,hn⟩ := exists_nat_gt ((ψ-φ)/δ)
  have hn' := (div_nonneg (sub_nonneg.mpr hle) hδ.le).trans_lt hn
  let d := (ψ-φ)/n
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hle) hn'.le
  have hd' : d < δ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
  have he' : φ + n*d = ψ := by unfold d; field_simp; ring
  have hm (i : ℕ) (hi : i ≤ n) : φ + i*d ∈ azimuths := by
    have h₁ := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hi) hd
    exact ⟨add_nonneg hφ.1 (by positivity),le_trans (by linarith) hψ.2⟩
  have ht (i : ℕ) (hi : i ≤ n) : angle (u φ) (u (φ+i*d)) ≤ (1+ε) * (i*d) := by
    induction i with
    | zero => simp [angle_self (h.nz hφ)]
    | succ i ih =>
      have hi' : i ≤ n := (Nat.le_succ i).trans hi
      have ha := h.chord _ (hm _ hi') _ (hm _ hi)
      rw [show φ + i*d - (φ + (i+1:ℕ)*d) = -d by push_cast; ring,abs_neg,abs_of_nonneg hd] at ha
      have hb := hc _ _ (h.unit _ (hm _ hi')) (h.unit _ (hm _ hi)) (ha.trans_lt hd')
      have hc' := hb.trans (mul_le_mul_of_nonneg_left ha (by positivity))
      refine (angle_le_angle_add_angle (u φ) (u (φ+i*d)) _).trans ?_
      push_cast at hc' ⊢
      linarith [ih hi']
  have h₀ := ht n le_rfl
  rw [he'] at h₀
  exact h₀.trans_eq (by congr 1; linarith)

lemma angular_le (h : CircleTrace u) (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    angle (u φ) (u ψ) ≤ |φ-ψ| := by
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), angle (u φ) (u ψ) ≤ (1+ε)*|φ-ψ| := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    rcases le_total φ ψ with h₁|h₁
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact h.partition hφ hψ h₁ he
    rw [angle_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact h.partition hψ hφ h₁ he
  have hc : Continuous (fun ε : ℝ => (1+ε)*|φ-ψ|) := by fun_prop
  simpa only [add_zero,one_mul] using ge_of_tendsto (hc.continuousWithinAt.tendsto) hh

def arcLength (φ ψ : ℝ) := min |φ-ψ| (2*π-|φ-ψ|)

lemma arc_cos (φ ψ : ℝ) : cos (arcLength φ ψ) = cos (φ-ψ) := by
  unfold arcLength
  rcases min_choice |φ-ψ| (2*π-|φ-ψ|) with h|h
  · rw [h,cos_abs]
  rw [h,cos_two_pi_sub,cos_abs]

lemma arc_sum {τ : ℝ} (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths)
    (hτ : τ ∈ azimuths) (he : |φ-τ| = π) :
    arcLength φ ψ + arcLength ψ τ = π := by
  unfold arcLength
  rcases hφ with ⟨h₁,h₂⟩
  rcases hψ with ⟨h₃,h₄⟩
  rcases hτ with ⟨h₅,h₆⟩
  rw [abs_eq (by exact pi_pos.le)] at he
  simp only [abs_eq_max_neg]
  rcases he with he|he <;> grind

lemma bound (h : CircleTrace u) (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    angle (u φ) (u ψ) ≤ arcLength φ ψ := by
  refine le_min (h.angular_le hφ hψ) ?_
  have h₀ (x y) (hx : x ∈ azimuths) (hy : y ∈ azimuths) :
      angle (u x) (u y) ≤ x + (2*π-y) := by
    apply (angle_le_angle_add_angle (u x) (u 0) (u y)).trans
    apply add_le_add
    · simpa only [sub_zero,abs_of_nonneg hx.1] using h.angular_le hx azimuth_zero
    rw [h.periodic]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hy.2)] using h.angular_le azimuth_full hy
  rcases le_total φ ψ with hle|hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [h₀ _ _ hφ hψ]
  rw [angle_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith [h₀ _ _ hψ hφ]

lemma inner (h : CircleTrace u) (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    ⟪u φ,u ψ⟫ = cos (φ-ψ) := by
  obtain ⟨τ,hτ,he⟩ := h.onto (-u φ) (by rw [norm_neg,h.unit _ hφ])
  have ha : angle (u φ) (u τ) = π :=
    angle_eq_pi_iff.mpr ⟨h.nz hφ,-1,by norm_num,by simpa⟩
  have hb := h.bound hφ hτ
  rw [ha,arcLength,le_min_iff] at hb
  have hd : |φ-τ| = π := by linarith
  have hc := angle_le_angle_add_angle (u φ) (u ψ) (u τ)
  have hi : angle (u φ) (u ψ) = arcLength φ ψ :=
    le_antisymm (h.bound hφ hψ) (by linarith [h.bound hψ hτ,arc_sum hφ hψ hτ hd])
  rw [← arc_cos φ ψ,← hi,cos_angle,h.unit _ hφ,h.unit _ hψ,one_mul,div_one]

def changeBasis (u v : ℝ → Plane) : Plane →L[ℝ] Plane :=
  ((innerSL ℝ (u 0)).smulRight (v 0)) +
    ((innerSL ℝ (u (π/2))).smulRight (v (π/2)))

theorem changeBasis_apply (hu : CircleTrace u) (hv : CircleTrace v)
    (hφ : φ ∈ azimuths) : changeBasis u v (u φ) = v φ := by
  have h₀ := hu.inner azimuth_zero hφ
  have h₁ := hu.inner azimuth_right hφ
  have h₂ := hv.inner azimuth_zero hφ
  have h₃ := hv.inner azimuth_right hφ
  have h₄ := hv.inner azimuth_zero azimuth_right
  simp only [zero_sub,cos_neg,cos_pi_div_two,cos_pi_div_two_sub] at h₀ h₁ h₂ h₃ h₄
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
  have hs (a b : Plane) : innerSL ℝ a b = ⟪a,b⟫ := rfl
  simp only [changeBasis,add_apply,ContinuousLinearMap.smulRight_apply,hs,
    h₀,h₁,norm_sub_sq_real,norm_add_sq_real,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,h₂,h₃,h₄,norm_smul,Real.norm_eq_abs,
    hv.unit _ azimuth_zero,hv.unit _ azimuth_right,hv.unit _ hφ,
    mul_one,sq_abs]
  linear_combination -sin_sq_add_cos_sq φ

end CircleTrace

end StationaryEnds.RiemannianAppendix.Blowdown
