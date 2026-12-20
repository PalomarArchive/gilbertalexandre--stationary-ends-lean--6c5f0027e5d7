module

public import StationaryEnds.RiemannianAppendix.BlowdownLength
public import StationaryEnds.RiemannianAppendix.ExteriorVariations

/-!
# Minimizing curves and their coordinate speeds

For the original metric, the Jacobi identification of the radial
column gives unit speed along the whole open minimizing interval.
An upper length bound for smooth curves also controls distances
along differentiable curves without continuity of their velocities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
  {o : X} {r₀ : ℝ}

def UnitSegments (Φ : E3 ≃ₜ X) (g : E3 → Bil3) : Prop :=
  ∀ x y : E3, x ≠ y → ∃ γ : ℝ → E3, Continuous γ ∧ γ 0 = x ∧
    γ (dist (Φ x) (Φ y)) = y ∧ ∀ t ∈ Ioo 0 (dist (Φ x) (Φ y)),
      ∃ v : E3, HasDerivAt γ v t ∧ g (γ t) v v = 1

lemma radial_fixed {T : ℝ} (P : JacobiPair T) (s : ℝ) :
    P.radial s (axes 0) = axes 0 := by
  change Matrix.toLin axes axes (P.columns s) (axes 0) = _
  rw [Matrix.toLin_self]
  simp [Fin.sum_univ_three,JacobiPair.columns]

theorem unitSegments_of_variations
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    UnitSegments Φ g := by
  intro x y hxy
  obtain ⟨G,A⟩ := hvar (Φ x)
  obtain ⟨v,hv,hd⟩ := G.minimizing (Φ y)
  rw [dist_comm] at hd
  have hT : 0 < ‖v‖ := hd ▸ dist_pos.mpr (Φ.injective.ne hxy)
  let u := ‖v‖⁻¹ • v
  obtain ⟨hu,he⟩ := RadialMap.unit_vector hT
  have hr : ‖v‖ • u ∈ G.short := by
    rw [show ‖v‖ • u = v from he]
    change dist (G.exp v) (Φ x) = ‖v‖
    rw [hv,dist_comm,hd]
  obtain ⟨P,U,_,_,_,hU,hP⟩ := A.variation u hu _ hT hr
  rw [hd]
  let c (t : ℝ) := t • u
  refine ⟨G.coord Φ ∘ c,A.diff.continuous.comp (by unfold c; fun_prop),?_,?_,?_⟩
  · simp [c,RadialMap.coord,G.center]
  · simp [c,u,he,RadialMap.coord,hv]
  intro t ht
  obtain ⟨W,hW,hL⟩ := (hP t ht).2
  have hc : HasDerivAt c u t := by simpa [c] using (hasDerivAt_id' t).smul_const u
  have hz : fderiv ℝ (G.coord Φ) (c t) u = W (axes 0) := by
    have h := congrArg (fun L : E3 →L[ℝ] E3 => L (axes 0)) hL
    simpa only [ContinuousLinearMap.comp_apply,hU,radial_fixed] using h
  refine ⟨_,(A.diff (c t)).hasFDerivAt.comp_hasDerivAt t hc,?_⟩
  rw [hz]
  change ((g (G.coord Φ (t • u))).bilinearComp W W) (axes 0) (axes 0) = 1
  rw [hW,flatMetric_apply,real_inner_self_eq_norm_sq]
  simp [axes]

variable [MeasurableSpace X] {μ : Measure X}

namespace Physical

/-- A constant speed bound along the coordinate chord is enough. -/
lemma chord (h : Physical μ Φ g) {x v : E3} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, g (x + t • v) v v ≤ C^2) :
    dist (Φ (x + v)) (Φ x) ≤ C := by
  let γ (t : ℝ) := x + t • v
  have hd (t : ℝ) : deriv γ t = v := by
    simpa only [γ,one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x).deriv
  have hc : Continuous (fun t => √(g (γ t) v v)) := by
    have hm := h.smooth.continuous
    unfold γ
    fun_prop
  have he := h.length γ (fun _ _ => by unfold γ; fun_prop)
  simp_rw [hd] at he
  have hu := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := C))
    (fun t ht => Real.sqrt_le_iff.mpr ⟨hC,hv t ht⟩)
  simpa [γ,intervalIntegral.integral_const] using he.trans hu

lemma slope_chord (h : Physical μ Φ g) {γ : ℝ → E3} {v : E3} {t C : ℝ}
    (hd : HasDerivAt γ v t) (hC : 0 < C) (hv : g (γ t) v v < C^2) :
    ∀ᶠ z in 𝓝[>] t, dist (Φ (γ z)) (Φ (γ t)) ≤ (z-t) * C := by
  have hf : Continuous (fun p : E3 × E3 => g p.1 p.2 p.2) := by
    have hm := h.smooth.continuous
    fun_prop
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp ((hf.tendsto (γ t,v)).eventually (gt_mem_nhds hv))
  have hs : Tendsto (slope γ t) (𝓝[>] t) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ ha => ne_of_gt ha))
  have hc := hd.continuousAt.continuousWithinAt (s := Ioi t)
  filter_upwards [eventually_mem_nhdsWithin,hs.eventually (ball_mem_nhds v hδ),
    hc.tendsto.eventually (ball_mem_nhds _ hδ)] with z hz hz' hz''
  have hzt : 0 < z-t := sub_pos.mpr hz
  let w := slope γ t z
  have he : (z-t) • w = γ z - γ t := sub_smul_slope γ t z
  have hr : γ z = γ t + (z-t) • w := by rw [he,add_sub_cancel]
  rw [hr]
  apply h.chord (mul_nonneg hzt.le hC.le)
  intro u hu
  have hu' : dist (γ t + u • ((z-t) • w)) (γ t) < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,he,norm_smul_of_nonneg hu.1,← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hu.2).trans_lt (mem_ball.mp hz'')
  have hb : (γ t + u • ((z-t) • w),w) ∈ ball (γ t,v) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu',mem_ball.mp hz'⟩
  have hq : g (γ t + u • ((z-t) • w)) w w < C ^ 2 := hg hb
  simp only [map_smul,smul_apply,smul_eq_mul,mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left hq.le (sq_nonneg _)

lemma slope_bound (h : Physical μ Φ g) {γ : ℝ → E3} {v : E3} {t C : ℝ}
    (hd : HasDerivAt γ v t) (hC : 0 ≤ C) (hv : g (γ t) v v ≤ C^2)
    (x : X) {r : ℝ} (hr : C < r) :
    ∃ᶠ z in 𝓝[>] t, slope (fun u => dist (Φ (γ u)) x) t z < r := by
  obtain ⟨d,hd₀,hd₁⟩ := exists_between hr
  have hd₂ := hv.trans_lt (pow_lt_pow_left₀ hd₀ hC (by norm_num))
  apply Eventually.frequently
  filter_upwards [h.slope_chord hd (hC.trans_lt hd₀) hd₂,eventually_mem_nhdsWithin] with z hz hzt
  rw [slope_def_field]
  apply (div_lt_iff₀ (sub_pos.mpr (show t < z from hzt))).mpr
  linarith [dist_triangle (Φ (γ z)) (Φ (γ t)) x,
    mul_lt_mul_of_pos_left hd₁ (sub_pos.mpr (show t < z from hzt))]

/-- The derivative of the curve can jump. The only input along the
open interval is the speed estimate. -/
theorem distance_of_speed (h : Physical μ Φ g) {γ : ℝ → E3} {C T : ℝ}
    (hc : ContinuousOn γ (Icc 0 T)) (hT : 0 < T) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt γ v t ∧ g (γ t) v v ≤ C^2) :
    dist (Φ (γ T)) (Φ (γ 0)) ≤ C * T := by
  let f (t : ℝ) := dist (Φ (γ t)) (Φ (γ 0))
  have hf : ContinuousOn f (Icc 0 T) :=
    fun _ hx => (Φ.continuous.comp_continuousOn hc _ hx).dist continuousWithinAt_const
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 T] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [eventually_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hT)] with x hx hx'
      exact ⟨le_of_lt hx,hx'.le⟩
    simpa only [Function.comp_id,show f 0 = 0 by simp [f]] using
      (hf _ (left_mem_Icc.mpr hT.le)).tendsto.comp hr
  have he : Tendsto (fun t => f t + C * (T-t)) (𝓝[>] 0) (𝓝 (C*T)) := by
    simpa using h0.add ((tendsto_const_nhds (x := T) |>.sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).const_mul C)
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hT)] with t ht ht'
  let B (u : ℝ) := f t + C * (u-t)
  have htf : ContinuousOn f (Icc t T) := hf.mono (Icc_subset_Icc (le_of_lt ht) le_rfl)
  have hder (u : ℝ) : HasDerivAt B C u := by
    simpa [B] using ((((hasDerivAt_id' u).sub_const t).const_mul C).const_add (f t))
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := fun _ => C)
    htf (by simp [B]) (by unfold B; fun_prop)
    (fun u _ => (hder u).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ht'.le)
  intro u hu r hr
  obtain ⟨v,hd,hv⟩ := hv u ⟨lt_of_lt_of_le ht hu.1,hu.2⟩
  exact h.slope_bound hd hC hv _ hr

end Physical

end StationaryEnds.RiemannianAppendix.Blowdown
