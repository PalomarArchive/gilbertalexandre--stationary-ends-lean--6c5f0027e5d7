module

public import StationaryEnds.Completion.RayTailOperator

/-!
# Smooth parameter dependence of outgoing geodesics

The parameter y is an arbitrary large Cartesian vector. We solve for the
geodesic s y + w(s) with velocity y + v(s), s ≥ 1. Joint estimates in y
and the profile (w,v) give the required order of every Cartesian derivative
without separately differentiating in radius and angle.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set MeasureTheory ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

abbrev Acceleration := E3 →L[ℝ] E3 →L[ℝ] E3

noncomputable def rayConstant : E3 →L[ℝ] ForceProfile := by
  let L : E3 →ₗ[ℝ] ForceProfile := {
    toFun := fun y => ContinuousMap.const _ y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 fun y => (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  rw [one_mul]
  exact le_rfl

/-- The normalized position y + τ w(τ). -/
noncomputable def profilePosition : E3 × RayProfile →L[ℝ] ForceProfile :=
  rayConstant ∘L ContinuousLinearMap.fst ℝ _ _ +
    pointwise RayTime (E3 × E3) E3
      ⟨fun τ => (τ : ℝ) • ContinuousLinearMap.fst ℝ E3 E3,
        continuous_subtype_val.smul continuous_const⟩ ∘L ContinuousLinearMap.snd ℝ _ _

/-- The velocity y + v(τ). -/
noncomputable def profileVelocity : E3 × RayProfile →L[ℝ] ForceProfile :=
  rayConstant ∘L ContinuousLinearMap.fst ℝ _ _ +
    pointwise RayTime (E3 × E3) E3 (ContinuousMap.const _ (ContinuousLinearMap.snd ℝ E3 E3)) ∘L
      ContinuousLinearMap.snd ℝ _ _

theorem profilePosition_apply (z : E3 × RayProfile) (τ : RayTime) :
    profilePosition z τ = z.1 + (τ : ℝ) • (z.2 τ).1 := rfl

theorem profileVelocity_apply (z : E3 × RayProfile) (τ : RayTime) :
    profileVelocity z τ = z.1 + (z.2 τ).2 := rfl

theorem profilePosition_lower (z : E3 × RayProfile) (τ : RayTime) :
    ‖z.1‖ - ‖z.2‖ ≤ ‖profilePosition z τ‖ := by
  have h : ‖(τ : ℝ) • (z.2 τ).1‖ ≤ ‖z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg τ.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) τ.2.2).trans
      ((norm_fst_le _).trans (z.2.norm_coe_le_norm τ))
  rw [profilePosition_apply]
  have h₁ := norm_sub_norm_le z.1 (-((τ : ℝ) • (z.2 τ).1))
  rw [norm_neg, sub_neg_eq_add] at h₁
  exact (sub_le_sub_left h _).trans h₁

theorem profileVelocity_estimate (n : ℕ) :
    Estimate (cartesian.joint RayProfile) n 1 profileVelocity := by
  refine Estimate.linear _ ⟨3, by norm_num, Scale.joint_iff.mpr ?_⟩ n
  filter_upwards [cartesian.large_one] with x hx
  intro u hu
  change ‖profileVelocity (x, u)‖ ≤ 3 * ‖x‖ ^ (1 : ℝ)
  rw [Real.rpow_one]
  change 1 ≤ ‖x‖ at hx
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [profileVelocity_apply]
  exact (norm_add_le ..).trans ((add_le_add le_rfl
    ((norm_snd_le _).trans (u.norm_coe_le_norm t))).trans (by dsimp; linarith))

variable {Γ : E3 → Acceleration} {R : ℝ} {n : ℕ}
  {h : ExteriorBounds R (-(5 / 2)) n Γ}

noncomputable def geodesicForce (h : ExteriorBounds R (-(5 / 2)) n Γ)
    (z : E3 × RayProfile) : ForceProfile :=
  pointwise RayTime E3 E3
    (pointwise RayTime E3 (E3 →L[ℝ] E3)
      (superpose h.family (profilePosition z)) (profileVelocity z)) (profileVelocity z)

theorem geodesicForce_estimate (h : ExteriorBounds R (-(5 / 2)) n Γ) :
    Estimate (cartesian.joint RayProfile) n (-(1 / 2)) (geodesicForce h) := by
  have hl : ∀ᶠ z in (cartesian.joint RayProfile).tail, ∀ t,
      (cartesian.joint RayProfile).radius z / 2 ≤ ‖profilePosition z t‖ := by
    refine Scale.joint_iff.mpr ?_
    filter_upwards [ADM.eventually_gt 4] with x hx
    intro u hu t
    exact le_trans (show ‖x‖ / 2 ≤ ‖x‖ - ‖u‖ by linarith) (profilePosition_lower (x, u) t)
  have hg := h.profile_estimate (by norm_num) hl
  have hv := profileVelocity_estimate n
  have h₁ := (hg.bilinear hv (pointwise RayTime E3 (E3 →L[ℝ] E3))).bilinear
    hv (pointwise RayTime E3 E3)
  rw [show -(5 / 2 : ℝ) + 1 + 1 = -(1 / 2) by norm_num] at h₁
  exact h₁

private theorem undo_weight {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E3 → Y} {s : ℝ} (hs : 1 ≤ s) (x w : E3) :
    (max s 1) ^ (-(9 / 4 : ℝ)) • rayCoefficient (-(5 / 2)) f (rayTime s)
      (x + (rayTime s : ℝ) • w) = f (s • x + w) := by
  have h₀ := zero_lt_one.trans_le hs
  rw [max_eq_left hs, rayCoefficient, ite_eq_right (rayTime_positive s).ne',
    rayTime_coe hs, inv_inv, smul_add, smul_inv_smul₀ h₀.ne',
    show -(5 / 2 : ℝ) + 1 / 4 = -(9 / 4) by norm_num, Real.inv_rpow h₀.le,
    smul_inv_smul₀ (Real.rpow_pos_of_pos h₀ _).ne']

theorem geodesicForce_eval (h : ExteriorBounds R (-(5 / 2)) n Γ)
    (z : E3 × RayProfile) (τ : RayTime) :
    geodesicForce h z τ =
      h.family (τ, profilePosition z τ) (profileVelocity z τ) (profileVelocity z τ) := rfl

/-- The scaled force evaluates to the Christoffel acceleration on each
actual point of the ray. -/
theorem geodesicForce_apply (h : ExteriorBounds R (-(5 / 2)) n Γ) {x : E3} {u : RayProfile}
    (hx : R + 4 < ‖x‖) (hu : ‖u‖ ≤ 1) {s : ℝ} (hs : 1 ≤ s) :
    rayForce (geodesicForce h (x, u)) s =
      Γ (s • x + (u (rayTime s)).1) (x + (u (rayTime s)).2) (x + (u (rayTime s)).2) := by
  have hP : R + 2 < ‖profilePosition (x, u) (rayTime s)‖ :=
    lt_of_lt_of_le (show R + 2 < ‖x‖ - ‖u‖ by linarith) (profilePosition_lower (x, u) (rayTime s))
  rw [rayForce, geodesicForce_eval, h.family_apply hP, profilePosition_apply,
    profileVelocity_apply]
  exact congrArg (fun A : Acceleration => A (x + (u (rayTime s)).2) (x + (u (rayTime s)).2))
    (undo_weight (f := Γ) hs x (u (rayTime s)).1)

noncomputable def profileOperator (h : ExteriorBounds R (-(5 / 2)) n Γ)
    (z : E3 × RayProfile) : RayProfile := rayTail (geodesicForce h z)

theorem profileOperator_estimate (h : ExteriorBounds R (-(5 / 2)) n Γ) :
    Estimate (cartesian.joint RayProfile) n (-(1 / 2)) (profileOperator h) :=
  (geodesicForce_estimate h).map rayTail

theorem profileOperator_scale (h : ExteriorBounds R (-(5 / 2)) n Γ)
    {x : E3} {u : RayProfile} (hx : R + 4 < ‖x‖) {a : ℝ} (ha : 1 ≤ a)
    (hu : ‖u‖ ≤ 1) (hv : ‖stretch ha u‖ ≤ 1) :
    profileOperator h (a • x, stretch ha u) = stretch ha (profileOperator h (x, u)) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hx' : R + 4 < ‖a • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha₀.le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) ha)
  apply rayTail_scale
  intro s hs
  have h₁ := one_le_mul_of_one_le_of_one_le ha hs
  rw [geodesicForce_apply h hx' hv hs, geodesicForce_apply h hx hu h₁, stretch_apply ha hs]
  dsimp only
  rw [smul_smul, mul_comm s a, ← smul_add, map_smul, map_smul, _root_.smul_apply,
    smul_smul, sq]

variable {W : E3 → RayProfile}

theorem ContractiveBranch.scale_compatibility
    (hb : ContractiveBranch (profileOperator h) W) :
    ∀ᶠ x in infinity, ∀ a : ℝ, ∀ ha : 1 ≤ a, W (a • x) = stretch ha (W x) := by
  have hsmall : ∀ᶠ x in infinity, ‖geodesicForce h (x, W x)‖ < 1 / 4 := by
    have ht := ((geodesicForce_estimate h).tendsToZero (by norm_num)).comp hb.graph
    simpa [Function.comp_def, mem_ball, cartesian] using ht.eventually
      (ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨r, _, hr⟩ := ADM.eventually_iff.mp hb
  filter_upwards [hb, hsmall, ADM.eventually_gt r, ADM.eventually_gt (R + 4)]
    with x h₁ h₂ hx hx'
  intro a ha
  have ha₀ := zero_lt_one.trans_le ha
  have hax : r < ‖a • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha₀.le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) ha)
  have hsu : ‖stretch ha (W x)‖ ≤ 1 := by
    rw [← h₁.2.1]
    exact (stretch_bound ha (geodesicForce h (x, W x))).trans (by linarith)
  symm
  refine (hr (a • x) hax).2.2 _ hsu ?_
  rw [profileOperator_scale h hx' ha h₁.1.le hsu, h₁.2.1]

/-- Evaluate the physical position and velocity errors at s = 1. -/
noncomputable def positionError (W : E3 → RayProfile) (x : E3) : E3 := (W x (rayTime 1)).1
noncomputable def velocityError (W : E3 → RayProfile) (x : E3) : E3 := (W x (rayTime 1)).2

theorem positionError_estimate {p : ℝ} (hW : Estimate cartesian n p W) :
    Estimate cartesian n p (positionError W) :=
  hW.map (ContinuousLinearMap.fst ℝ E3 E3 ∘L ContinuousMap.evalCLM ℝ (rayTime 1))

theorem velocityError_estimate {p : ℝ} (hW : Estimate cartesian n p W) :
    Estimate cartesian n p (velocityError W) :=
  hW.map (ContinuousLinearMap.snd ℝ E3 E3 ∘L ContinuousMap.evalCLM ℝ (rayTime 1))

theorem ContractiveBranch.error_profiles (hb : ContractiveBranch (profileOperator h) W) :
    ∀ᶠ x in infinity, ∀ a : ℝ, 1 ≤ a →
      positionError W (a • x) = (W x (rayTime a)).1 ∧
      velocityError W (a • x) = a • (W x (rayTime a)).2 := by
  filter_upwards [hb.scale_compatibility] with x hx
  intro a ha
  rw [positionError, velocityError, hx a ha, stretch_apply ha le_rfl, mul_one]
  exact ⟨rfl, rfl⟩

theorem ContractiveBranch.radial_derivatives (hb : ContractiveBranch (profileOperator h) W) :
    ∀ᶠ x in infinity, ∀ s : ℝ, 1 < s →
      HasDerivAt (fun t => displaced (positionError W) (t • x))
        (x + (W x (rayTime s)).2) s ∧
      HasDerivAt (fun t => x + (W x (rayTime t)).2)
        (-Γ (displaced (positionError W) (s • x)) (x + (W x (rayTime s)).2)
          (x + (W x (rayTime s)).2)) s := by
  filter_upwards [hb, hb.error_profiles, ADM.eventually_gt (R + 4)] with x hW he hx
  intro s hs
  have hfix : rayTail (geodesicForce h (x, W x)) = W x := hW.2.1
  obtain ⟨hw, hv⟩ := rayTail_derivatives (geodesicForce h (x, W x)) hs
  rw [hfix] at hw hv
  rw [geodesicForce_apply h hx hW.1.le hs.le] at hv
  have hlin : HasDerivAt (fun t : ℝ => t • x) x s := by
    simpa using (hasDerivAt_id s).smul_const x
  constructor
  · refine (hlin.add hw).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact congrArg (fun u => t • x + u) (he t (le_of_lt ht)).1
  · rw [displaced, (he s hs.le).1]
    exact hv.const_add x

/-- The outgoing ray equation for a change of Cartesian coordinates. -/
def GeodesicChange (Γ : E3 → Acceleration) (Y : E3 → E3) : Prop :=
  ∀ᶠ x in infinity, ∀ s : ℝ, 1 < s →
    HasDerivAt (fun t => fderiv ℝ Y (t • x) x)
      (-Γ (Y (s • x)) (fderiv ℝ Y (s • x) x) (fderiv ℝ Y (s • x) x)) s

theorem ContractiveBranch.radial_first (hb : ContractiveBranch (profileOperator h) W)
    (hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (displaced (positionError W)) x) :
    ∀ᶠ x in infinity, ∀ s : ℝ, 1 < s →
      fderiv ℝ (displaced (positionError W)) (s • x) x = x + (W x (rayTime s)).2 := by
  obtain ⟨r, _, hr⟩ := ADM.eventually_iff.mp hs
  filter_upwards [hb.radial_derivatives, ADM.eventually_gt r] with x hd hx
  intro s hs'
  have h₀ := zero_lt_one.trans hs'
  have h₁ : r < ‖s • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg h₀.le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) hs'.le)
  have hlin : HasDerivAt (fun t : ℝ => t • x) x s := by
    simpa using (hasDerivAt_id s).smul_const x
  exact ((hr (s • x) h₁).hasFDerivAt.comp_hasDerivAt (l := displaced (positionError W)) s hlin).unique (hd s hs').1

theorem ContractiveBranch.geodesic_change (hb : ContractiveBranch (profileOperator h) W)
    (hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (displaced (positionError W)) x) :
    GeodesicChange Γ (displaced (positionError W)) := by
  filter_upwards [hb.radial_first hs, hb.radial_derivatives] with x hr hd
  intro s hs'
  rw [hr s hs']
  refine (hd s hs').2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs'] with t ht
  exact hr t ht

/-- The displacement is the weighted tail integral, with its integrability
included. The variable s is affine time along the ray t ↦ t x. -/
def RayIntegralEquation (Γ : E3 → Acceleration) (w : E3 → E3) : Prop :=
  ∀ᶠ x in infinity, ∀ s : ℝ, 1 ≤ s →
    let A := fun t : ℝ => Γ (displaced w (t • x))
      (fderiv ℝ (displaced w) (t • x) x) (fderiv ℝ (displaced w) (t • x) x)
    IntegrableOn (fun t => (t - s) • A t) (Ioi s) ∧
      w (s • x) = -(∫ t in Ioi s, (t - s) • A t)

theorem ContractiveBranch.integral_equation (hb : ContractiveBranch (profileOperator h) W)
    (hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (displaced (positionError W)) x) :
    RayIntegralEquation Γ (positionError W) := by
  filter_upwards [hb, hb.error_profiles, hb.radial_first hs, ADM.eventually_gt (R + 4)]
    with x hW he hr hx
  intro s hs'
  let A := fun t : ℝ => Γ (displaced (positionError W) (t • x))
    (fderiv ℝ (displaced (positionError W)) (t • x) x)
    (fderiv ℝ (displaced (positionError W)) (t • x) x)
  let H := geodesicForce h (x, W x)
  have hA : EqOn (fun t => (t - s) • A t) (fun t => (t - s) • rayForce H t) (Ioi s) := by
    intro t ht
    have ht' := hs'.trans_lt (show s < t from ht)
    change (t - s) • A t = (t - s) • rayForce H t
    rw [show H = geodesicForce h (x, W x) from rfl, geodesicForce_apply h hx hW.1.le ht'.le]
    simp only [A, hr t ht', displaced, (he t ht'.le).1]
  constructor
  · exact (rayForce_diff_integrable H hs').congr_fun hA.symm measurableSet_Ioi
  · rw [(he s hs').1, setIntegral_congr_fun measurableSet_Ioi hA,
      ← show rayTail H = W x from hW.2.1, rayTail_apply H hs', rayIntegral_apply H hs']

/-- The conclusions in Cartesian coordinates are simultaneous on one end. -/
structure Straightens (n : ℕ) (Γ : E3 → Acceleration) (w : E3 → E3) : Prop where
  decay : Estimate cartesian n (-(1 / 2)) w
  diffeo : Nonempty (ExteriorDiffeo n (displaced w))
  geodesic : GeodesicChange Γ (displaced w)
  integral : RayIntegralEquation Γ w

/-- Geodesic straightening with parameter derivatives through every given
finite order. Applied at order six this yields the coordinate regularity
and full decay required after seven derivatives of the original metric. -/
theorem smooth_straightening (hg : Estimate cartesian (n + 1) (-(5 / 2)) Γ) :
    ∃ w, Straightens (n + 1) Γ w := by
  obtain ⟨R, h⟩ := hg.exterior_bounds
  obtain ⟨W, hb, hW⟩ := fixed_point_decay (profileOperator_estimate h) (by norm_num)
  have hw := positionError_estimate hW
  have hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (displaced (positionError W)) x :=
    hw.smooth.mono fun x hx => differentiableAt_id.add (hx.differentiableAt (by simp))
  exact ⟨positionError W, hw, exterior_diffeomorphism (by simp) hw.smooth
    (hw.tendsToZero (by norm_num)) (hw.derivative.tendsToZero (by norm_num)),
    hb.geodesic_change hs, hb.integral_equation hs⟩

end StationaryEnds.Completion
