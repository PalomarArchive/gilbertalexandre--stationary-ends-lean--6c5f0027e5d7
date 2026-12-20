module

public import StationaryEnds.RiemannianAppendix.BlowdownPoles
public import StationaryEnds.RiemannianAppendix.BlowdownEuclidean

/-!
# The round normal atlas

A minimizing arc starting at a unit vector has velocity fixed by its
endpoint. Its path before the endpoint follows from the cosine formula.
The differential of the angular exponential gives the normal speed law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

lemma disk_val (x : Round) {v : Plane} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    (normalDisk x (r • v)).val = cos r • x.val + sin r • tangent x v := by
  change rotate x (r • v) = _
  rw [rotate_eq,norm_smul_of_nonneg hr,hv,mul_one,map_smul,smul_smul]
  by_cases he : r = 0
  · simp [he]
  rw [sinc_of_ne_zero he,div_mul_cancel₀ _ he]

lemma straight (x z : Round) {v : Plane} (hv : ‖v‖ = 1) {r d : ℝ}
    (hd : d ∈ Ioo 0 π) (hr : r ∈ Icc 0 d) (hx : dist z x = r)
    (hz : dist z (normalDisk x (d • v)) = |r-d|) : z = normalDisk x (r • v) := by
  have hx' : ⟪z.val,x.val⟫ = cos r := by rw [← cos_dist,hx]
  have he := cos_dist z (normalDisk x (d • v))
  rw [hz,cos_abs,cos_sub,disk_val x hv hd.1.le,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,hx'] at he
  have hv' : ⟪z.val,tangent x v⟫ = sin r :=
    mul_left_cancel₀ (sin_pos_of_pos_of_lt_pi hd.1 hd.2).ne' (by linarith)
  apply dist_eq_zero.mp
  rw [dist_eq,disk_val x hv hr.1,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,hx',hv',← sq,← sq,add_comm,sin_sq_add_cos_sq,arccos_one]

lemma segments (x : Round) :
    ∃ d > (0:ℝ), d < π ∧ ∀ γ : ℝ → Round, γ 0 = x →
    (∀ r ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (γ r) (γ t) = |r-t|) →
    ∃ v : Plane, ‖v‖ = 1 ∧ ∀ r ∈ Icc 0 d, γ r = normalDisk x (r • v) := by
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp (disk_inverse x)
  obtain ⟨d,hd,h₀⟩ := exists_between (lt_min hδ pi_pos)
  rw [lt_min_iff] at h₀
  refine ⟨d,hd,h₀.2,?_⟩
  intro γ hγ hi
  have hr (r) (hr : r ∈ Icc 0 d) : dist (γ r) x = r := by
    simpa only [hγ,sub_zero,abs_of_nonneg hr.1] using hi _ hr _ (left_mem_Icc.mpr hd.le)
  have hd' := hr _ (right_mem_Icc.mpr hd.le)
  obtain ⟨he,hn⟩ := h (show γ d ∈ closedBall x δ from
    mem_closedBall.mpr (hd'.le.trans h₀.1.le))
  let v := d⁻¹ • angularPart (invChart x (γ d).val)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul_of_nonneg (inv_pos.mpr hd).le,← hn,hd',inv_mul_cancel₀ hd.ne']
  refine ⟨v,hv,fun r h' => straight x (γ r) hv ⟨hd,h₀.2⟩ h' (hr _ h') ?_⟩
  rw [show d • v = _ from smul_inv_smul₀ hd.ne' _,he]
  exact hi _ h' _ (right_mem_Icc.mpr hd.le)

lemma initial (x : Round) (v w : Plane) :
    Tendsto (fun r : ℝ => dist (normalDisk x (r • v)) (normalDisk x (r • w)) / r)
      (𝓝[>] 0) (𝓝 ‖v-w‖) := by
  let d (r : ℝ) := dist (normalDisk x (r • v)) (normalDisk x (r • w))
  have hc : Continuous d := by
    unfold d
    exact ((continuous_normalDisk x).comp (continuous_id.smul continuous_const)).dist
      ((continuous_normalDisk x).comp (continuous_id.smul continuous_const))
  have hh : Continuous (fun r => sinc (d r / 2)) :=
    continuous_sinc.comp (hc.div_const 2)
  have ht : Tendsto (fun r => sinc (d r / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [d] using hh.continuousWithinAt.tendsto (s := Ioi 0) (x := 0)
  have h (a : Plane) : HasDerivAt (fun r : ℝ => rotate x (r • a)) (tangent x a) 0 := by
    have ha : HasDerivAt (fun r : ℝ => r • a) a 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
    have hd : HasFDerivAt (rotate x) (tangent x) ((0:ℝ) • a) := by
      rw [zero_smul]
      exact rotate_deriv x
    exact hd.comp_hasDerivAt 0 ha
  have hs := ((h v).sub (h w)).tendsto_slope.norm.mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ {(0:ℝ)}ᶜ from fun _ hy => ne_of_gt hy))
  rw [← map_sub,tangent_norm] at hs
  have hd := hs.div ht one_ne_zero
  rw [div_one] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds zero_lt_one)] with r hr hn
  change 0 < r at hr
  have hv := chord_formula (normalDisk x (r • v)).unit (normalDisk x (r • w)).unit
  change ‖rotate x (r • v) - rotate x (r • w)‖ = d r * sinc (d r / 2) at hv
  change 0 < sinc (d r / 2) at hn
  simp only [Pi.div_apply,Pi.sub_apply,slope_def_module,sub_zero,zero_smul,sub_self,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hr,hv]
  change _ = d r / r
  field_simp

theorem atlas : PolarAtlas link normalDisk where
  normal x := ⟨segments x,initial x⟩
  smooth θ φ := by
    let x := exp θ φ
    let z := fun a : E3 => exp (θ + a 1) (φ + a 2)
    let f := fun a : E3 => (z a).val
    have h : ContDiff ℝ ∞ f := by
      change ContDiff ℝ ∞ (fun a : E3 => sph 1 (θ + a 1) (φ + a 2))
      rw [contDiff_piLp 2]
      intro i
      fin_cases i <;> simp [sph,sv] <;> fun_prop
    have hz : z 0 = x := by simp [z,x]
    have ht : Tendsto z (𝓝 0) (𝓝 x) := by
      rw [← hz]
      exact continuous_round h.continuous |>.continuousAt |>.tendsto
    have ht' : Tendsto f (𝓝 0) (𝓝 x.val) :=
      continuous_val.continuousAt.tendsto.comp ht
    refine ⟨angularPart ∘ invChart x ∘ f,?_,?_⟩
    · simp [f,hz,inv_origin]
    filter_upwards [ht.eventually (disk_inverse x),
      ht'.eventually ((inv_smooth x).eventually (by simp))] with a ha hv
    exact ⟨angularPart.contDiff.contDiffAt.comp a
      ((hv.of_le (show (∞:ℕ∞ω) ≤ ω from le_top)).comp a h.contDiffAt),ha.1.symm⟩

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
