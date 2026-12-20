module

public import StationaryEnds.VacuumEnd.HansenFalloff
public import StationaryEnds.RiemannianAppendix.AnnularCoverageAndChart
public import StationaryEnds.RiemannianAppendix.MetricTransition

/-!
# Constructed exterior charts and changes of physical coordinates

The operator in the chart theorem is the actual orbit metric obtained by
Kelvin inversion. For an isometry between two such tails, comparison of
quadratic forms controls both first derivatives. The inverse map then gives
linear growth, and differentiating the metric identity controls the second
derivative. Neither estimate on a transition is required as input.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Matrix Filter Set Topology RiemannianAppendix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The continuous bilinear field associated to a coordinate metric. -/
noncomputable def form (q : Coefficients) (x : E3) : Bil3 :=
  matBil (q (WithLp.ofLp x))

/-- The coordinate metric as a self-map of Euclidean space. -/
noncomputable def operator (q : Coefficients) (x : E3) : E3 →L[ℝ] E3 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (q (WithLp.ofLp x))

theorem inner_operator (q : Coefficients) (x v w : E3) :
    ⟪v, operator q x w⟫ = form q x v w := by
  rw [operator, Matrix.inner_toEuclideanCLM, form, matBil_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_identity (v w : E3) :
    matBil 1 v w = ⟪v, w⟫ := by
  have h := inner_operator (fun _ => 1) 0 v w
  simpa only [operator, form, map_one, one_apply_eq_self] using h.symm

theorem operator_sub_le (q : Coefficients) (x : E3) :
    ‖operator q x - 1‖ ≤ ‖form q x - matBil 1‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w := (operator q x - 1) v
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  have he : (form q x - matBil 1) w v = ⟪w, w⟫ := by
    rw [_root_.sub_apply, _root_.sub_apply, form_identity, ← inner_operator, ← inner_sub_right]
    rfl
  have h := (form q x - matBil 1).le_opNorm₂ w v
  rw [he, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith

theorem form_symm {q : Coefficients} {x : E3} (h : (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x))
    (v w : E3) : form q x v w = form q x w v := by
  simp only [form, matBil_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h' := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) h
  simp only [Matrix.transpose_apply] at h'
  rw [h', mul_comm (v j)]

namespace MetricFalloff

variable {q : Coefficients} {p : ℕ} (h : MetricFalloff p q)

include h

theorem form_dev : Scaled p (fun x => form q x - matBil 1) := by
  have he (i j : Fin 3) :
      Scaled p (fun x => (q (WithLp.ofLp x) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) • eij i j) :=
    (h.deviation i j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (eij i j))
  simp only [form, ← matBil_sub]
  simp only [matBil, Matrix.sub_apply]
  apply Scaled.sum
  intro i
  exact Scaled.sum (he i)

theorem form_deriv : Scaled (p + 1) (fderiv ℝ (form q)) := by
  exact h.form_dev.derivative.congr (Eventually.of_forall fun _ => fderiv_sub_const _)

theorem form_smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (form q) x := by
  filter_upwards [h.form_dev.smooth] with x hx
  simpa using hx.add (contDiffAt_const (c := matBil 1))

theorem operator_decay : Decays p (fun x => operator q x - 1) := by
  obtain ⟨C, hC, he⟩ := h.form_dev.decays
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with x hx
  exact (operator_sub_le q x).trans hx

theorem near (hs : ∀ᶠ x in infinity, (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x)) :
    ∀ᶠ x in infinity, RiemannianAppendix.MetricNear (form q) (1 / 4) x := by
  have hv := h.form_dev.decays.tendsToZero h.positive
  have hd := h.form_deriv.decays.tendsToZero (Nat.succ_pos p)
  filter_upwards [hs, h.form_smooth, Metric.tendsto_nhds.mp hv (1 / 4) (by norm_num),
    Metric.tendsto_nhds.mp hd (1 / 4) (by norm_num)] with y hsym hsm h₀ h₁
  rw [dist_zero_right] at h₀ h₁
  refine ⟨⟨by norm_num, by norm_num, form_symm hsym, fun v => ?_⟩,
    hsm.differentiableAt (by simp), h₁.le⟩
  have h' := (form q y - matBil 1).le_opNorm₂ v v
  rw [_root_.sub_apply, _root_.sub_apply, form_identity, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, mul_assoc, ← sq] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right h₀.le (sq_nonneg _))

end MetricFalloff

/-- The exact input to the chart uniqueness theorem, up to any requested
enlargement of the inner radius. -/
theorem MetricFalloff.chart {q : Coefficients} (h : MetricFalloff 2 q) (R : ℝ) :
    ∃ A : ExteriorChartDecay, A.γ = operator q ∧ R < A.R₀ := by
  obtain ⟨C, hC, he⟩ := h.operator_decay
  obtain ⟨r, hr, hb⟩ := eventually_iff.mp he
  have hr' : r < max R r + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  exact ⟨⟨operator q, max R r + 1, C, hr.trans hr', hC, fun y hy => hb _ (hr'.trans_le hy)⟩,
    rfl, (le_max_left _ _).trans_lt (lt_add_one _)⟩

theorem RadialAsymptotics.chart {ρ m : ℝ} {U : Pot2} {A : Tensor 1}
    (h : RadialAsymptotics ρ U m A) (R : ℝ) :
    ∃ B : ExteriorChartDecay, B.γ = operator (undilGamma ρ U) ∧ R < B.R₀ :=
  h.orbit.chart R

/-- A fact valid sufficiently far out also holds in a neighborhood of each
sufficiently distant point. -/
theorem eventually_local {P : E3 → Prop} (h : ∀ᶠ x in infinity, P x) :
    ∀ᶠ x in infinity, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨R, _, ht⟩ := eventually_iff.mp h
  filter_upwards [eventually_gt R] with x hx
  exact Filter.eventually_of_mem ((isOpen_exterior R).mem_nhds hx) ht

/-- An eventually bounded derivative controls radial growth. -/
theorem growth_of_derivative {F : E3 → E3}
    (h : ∀ᶠ x in infinity, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ 2) :
    ∀ᶠ x in infinity, ‖F x‖ ≤ 3 * ‖x‖ := by
  obtain ⟨r, hr, htail⟩ := eventually_iff.mp h
  let R := r + 1
  have hR : r < R := lt_add_one _
  have hc : ContinuousOn F (Metric.sphere 0 R) := by
    intro y hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    exact (htail y (by rwa [hy])).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) R).exists_bound_of_continuousOn hc
  filter_upwards [eventually_gt R, eventually_gt C] with x hx hxC
  have hx0 : 0 < ‖x‖ := hr.trans (hR.trans hx)
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hnorm (a : ℝ) (ha : R ≤ a) : ‖a • u‖ = a := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ((hr.trans hR).trans_le ha)]
  have huC : ‖F (R • u)‖ ≤ C := hC _ (by rw [Metric.mem_sphere, dist_zero_right, hnorm _ le_rfl])
  have hseg : ∀ y ∈ segment ℝ (R • u) x, r < ‖y‖ := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    have hbx : b • x = (b * ‖x‖) • u := by
      rw [mul_smul, show ‖x‖ • u = x from smul_inv_smul₀ hx0.ne' x]
    have h' : R ≤ a * R + b * ‖x‖ := by nlinarith
    rw [hbx, smul_smul, ← add_smul, hnorm _ h']
    exact hR.trans_le h'
  have hsub := (convex_segment (R • u) x).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (htail y (hseg y hy)).1)
    (fun y hy => (htail y (hseg y hy)).2)
    (left_mem_segment ℝ (R • u) x) (right_mem_segment ℝ (R • u) x)
  have hlength : ‖x - R • u‖ = ‖x‖ - R := by
    have he : x - R • u = (‖x‖ - R) • u := by
      rw [sub_smul, show ‖x‖ • u = x from smul_inv_smul₀ hx0.ne' x]
    rw [he, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx)]
  linarith [norm_sub_norm_le (F x) (F (R • u))]

/-- A C² orbit isometry identifying spatial infinities, represented by opposite
maps on full tails. The identities and smoothness are only needed there. -/
structure ExteriorIsometry (q q' : Coefficients) (F G : E3 → E3) : Prop where
  sends : Tendsto F infinity infinity
  returns : Tendsto G infinity infinity
  left : G ∘ F =ᶠ[infinity] id
  right : F ∘ G =ᶠ[infinity] id
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ 2 F x
  inverse_smooth : ∀ᶠ y in infinity, DifferentiableAt ℝ G y
  pull : ∀ᶠ x in infinity, ∀ v w, form q x v w = form q' (F x) (fderiv ℝ F x v) (fderiv ℝ F x w)

namespace ExteriorIsometry

variable {q q' : Coefficients} {F G : E3 → E3} (h : ExteriorIsometry q q' F G)

include h

theorem local_identity : ∀ᶠ x in infinity, MetricIdentity (form q) (form q' ∘ F) F x :=
  eventually_local h.pull

theorem adjoint : ∀ᶠ x in infinity,
    (fderiv ℝ F x).adjoint ∘L (operator q' (F x) ∘L fderiv ℝ F x) = operator q x := by
  filter_upwards [h.pull] with x hx
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, inner_operator, inner_operator, hx]

theorem inverse_identity : ∀ᶠ y in infinity, MetricIdentity (form q') (form q ∘ G) G y := by
  apply eventually_local
  filter_upwards [h.returns.eventually h.pull, h.returns.eventually h.smooth, h.inverse_smooth,
    eventually_local h.right] with y hp hF hG hFG
  have he : fderiv ℝ F (G y) ∘L fderiv ℝ G y = ContinuousLinearMap.id ℝ E3 := by
    rw [← fderiv_comp y (hF.differentiableAt (by norm_num)) hG,
      (show F ∘ G =ᶠ[𝓝 y] id from hFG).fderiv_eq, fderiv_id]
  have hId (v : E3) : fderiv ℝ F (G y) (fderiv ℝ G y v) = v :=
    DFunLike.congr_fun he v
  intro v w
  change form q' y v w = form q (G y) _ _
  rw [hp, hId v, hId w, show F (G y) = y from hFG.self_of_nhds]

variable (ha : MetricFalloff 2 q) (hb : MetricFalloff 2 q')
  (hqa : ∀ᶠ x in infinity, (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x))
  (hqb : ∀ᶠ x in infinity, (q' (WithLp.ofLp x))ᵀ = q' (WithLp.ofLp x))

include ha hb hqa hqb

/-- Linear growth of the transition follows from the isometry in the opposite direction. -/
theorem grows : ∀ᶠ x in infinity, (1 / 3) * ‖x‖ ≤ ‖F x‖ := by
  have h₀ : ∀ᶠ y in infinity, DifferentiableAt ℝ G y ∧ ‖fderiv ℝ G y‖ ≤ 2 := by
    filter_upwards [h.inverse_smooth, h.inverse_identity, hb.near hqb, h.returns.eventually
      (ha.near hqa)] with y hd hi hg hh
    exact ⟨hd, hi.opNorm_of_quad hg.toQuadNear hh.toQuadNear⟩
  filter_upwards [h.left, h.sends.eventually (growth_of_derivative h₀)] with x hx hg
  change G (F x) = x at hx
  rw [hx] at hg
  linarith

/-- The connection transformation law yields third-order decay of the Hessian. -/
theorem second : Decays 3 (fderiv ℝ (fderiv ℝ F)) := by
  obtain ⟨C, hC, hdec⟩ := ha.form_deriv.decays
  obtain ⟨D, hD, hdec'⟩ := hb.form_deriv.decays
  have hlim := hb.form_deriv.decays.tendsToZero (by decide)
  refine ⟨6 * (C + 4 * (D * 27 * 2)), by positivity, ?_⟩
  filter_upwards [h.local_identity, h.smooth, ha.near hqa, h.sends.eventually (hb.near hqb),
    hdec, h.sends.eventually hdec', h.grows ha hb hqa hqb, eventually_gt 0,
    h.sends.eventually (Metric.tendsto_nhds.mp hlim (1 / 4) (by norm_num))]
    with x he hF hg hh ht ht' hgrow hx hsmall
  have hd := hF.differentiableAt (by norm_num)
  have hnorm := he.opNorm_of_quad hg.toQuadNear hh.toQuadNear
  have hcomp : ‖fderiv ℝ (form q' ∘ F) x‖ ≤ ‖fderiv ℝ (form q') (F x)‖ * 2 := by
    rw [fderiv_comp x hh.diff hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hnear : RiemannianAppendix.MetricNear (form q' ∘ F) (1 / 2) x := by
    refine ⟨⟨by norm_num, le_rfl, hh.symm, fun v => ?_⟩, hh.diff.comp x hd, ?_⟩
    · exact (hh.quad v).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    · rw [dist_zero_right] at hsmall
      exact hcomp.trans (by linarith)
  have hd' : D / ‖F x‖ ^ 3 ≤ D * 27 / ‖x‖ ^ 3 := by
    calc
      _ ≤ D / ((1 / 3) * ‖x‖) ^ 3 := by gcongr
      _ = _ := by ring
  have hcomp' := hcomp.trans (mul_le_mul_of_nonneg_right (ht'.trans hd') (by norm_num))
  calc
    _ ≤ 6 * (‖fderiv ℝ (form q) x‖ + 4 * ‖fderiv ℝ (form q' ∘ F) x‖) :=
      he.second_exact hg hnear hF
    _ ≤ 6 * (C / ‖x‖ ^ 3 + 4 * (D * 27 / ‖x‖ ^ 3 * 2)) := by gcongr
    _ = _ := by ring

/-- Rigidity to first order at infinity, derived from the metric pullback on full tails. -/
theorem rigid :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3,
      Decays 2 (fun x => fderiv ℝ F x - O) ∧ Decays 1 (fun x => F x - (O x + c)) := by
  obtain ⟨C, _, hC⟩ := h.second ha hb hqa hqb
  obtain ⟨r, _, ht⟩ := eventually_iff.mp
    (h.smooth.and (hC.and ((h.grows ha hb hqa hqb).and h.adjoint)))
  obtain ⟨A, hA, hrA⟩ := ha.chart r
  obtain ⟨B, hB, _⟩ := hb.chart r
  have hr : r < max A.R₀ B.R₀ := hrA.trans_le (le_max_left _ _)
  obtain ⟨O, ho, c, K, hK⟩ := A.transition_rigid B (F := F) (c₀ := 1 / 3) (C₂ := C)
    (by norm_num)
    (fun x hx => (ht x (hr.trans_le hx)).1.differentiableAt (by norm_num))
    (fun x hx => ((ht x (hr.trans_le hx)).1.fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by simp))
    (fun x hx => (ht x (hr.trans_le hx)).2.1)
    (fun x hx => (ht x (hr.trans_le hx)).2.2.1)
    (fun x hx => by rw [hA, hB]; exact (ht x (hr.trans_le hx)).2.2.2)
  refine ⟨O, ho, c, ⟨max K 0, le_max_right _ _, ?_⟩, ⟨max K 0, le_max_right _ _, ?_⟩⟩
  · filter_upwards [eventually_gt (4 * max A.R₀ B.R₀)] with x hx
    exact (hK x hx.le).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · filter_upwards [eventually_gt (4 * max A.R₀ B.R₀)] with x hx
    rw [pow_one]
    exact (hK x hx.le).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end ExteriorIsometry

/-- Applied to any two of the exact constructed orbit metrics. -/
theorem constructed_transition {ρ σ m m' : ℝ} {U W : Pot2} {A B : Tensor 1} {F G : E3 → E3}
    (hU : ‖U‖ ≤ delta0) (hW : ‖W‖ ≤ delta0)
    (h : RadialAsymptotics ρ U m A) (h' : RadialAsymptotics σ W m' B)
    (he : ExteriorIsometry (undilGamma ρ U) (undilGamma σ W) F G) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3,
      Decays 2 (fun x => fderiv ℝ F x - O) ∧ Decays 1 (fun x => F x - (O x + c)) :=
  he.rigid h.orbit h'.orbit
    (Eventually.of_forall fun y => undilGamma_symmetric hU ρ (WithLp.ofLp y))
    (Eventually.of_forall fun y => undilGamma_symmetric hW σ (WithLp.ofLp y))

end StationaryEnds.ADM
