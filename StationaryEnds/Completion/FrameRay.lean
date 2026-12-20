module

public import StationaryEnds.Completion.FrameGeometry

/-! # A parallel coframe along a radial half-line

An initial isometry of the two tangent spaces is transported along
the complete outward coordinate ray. Its norm is controlled by the
metric itself. Spatial estimates follow recursively from the ODE.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {S : Scale R3} {g : R3 → SpatialForm} {Γ : R3 → Acceleration}
    {P : R3 → R3} {F : R3 → SpatialEnd}

theorem estimate_of_basis {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : R3 → R3 →L[ℝ] Y} {p : ℝ} {n : ℕ}
    (h : ∀ i, Estimate S n p (fun x => U x (ev i))) : Estimate S n p U := by
  have hs := Estimate.sum fun i => (h i).map
    (ContinuousLinearMap.smulRightL ℝ R3 Y (cproj i))
  apply hs.congr
  filter_upwards with x
  ext1 v
  have hv : (∑ i, v i • ev i) = v := by
    ext j
    simp [ev,Pi.single_apply]
  conv_rhs => rw [← hv,map_sum]
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

theorem op_norm_le {U : SpatialEnd} (h : ‖gram U‖ ≤ 2) : ‖U‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  have hh := (gram U).le_opNorm₂ u u
  rw [gram_apply,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at hh
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)]

/-- Convert bounds on the covariant derivative into bounds for all
ordinary derivatives, using the metric to control the zeroth order. -/
theorem Geometry.transported (h : Geometry g Γ) (hp : Endpoint S P)
    (ht : Tendsto P S.tail infinity) (hr : ∀ᶠ x in S.tail, S.radius x / 2 ≤ ‖P x‖)
    (hs : ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ F x)
    (hm : ∀ᶠ x in S.tail, gram (F x) = g (P x))
    (he : ∀ n, Estimate S n (-(5/2)) (error Γ P F)) : Transported S g Γ P F := by
  have hb : Growth S 0 F := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [hm,ht.eventually h.bound] with x hx hx'
    rw [Real.rpow_zero,mul_one]
    exact op_norm_le (hx.symm ▸ hx')
  refine ⟨hs,?_,hm,he⟩
  intro n
  induction n with
  | zero => exact Estimate.zero (hs.mono fun _ hx => hx.of_le (by simp)) hb
  | succ n ih =>
    apply Estimate.succ (hs.mono fun _ hx => hx.differentiableAt (by simp)) hb
    have hc := ((h.connection n).comp (hp.bound n) (by norm_num) ht hr).clm_comp
      (hp.bound (n+1)).derivative
    have hd := (ih.map (ContinuousLinearMap.mul ℝ SpatialEnd)).clm_comp hc
    rw [sub_self,add_zero,zero_add] at hd
    rw [zero_sub]
    apply (((he n).weaken (show -(5/2:ℝ) ≤ -1 by norm_num)).add hd).congr
    filter_upwards with x
    exact sub_add_cancel _ _

/-- Point on the ray of direction p at the same radius as x. -/
noncomputable def pole (p x : R3) := ‖x‖ • p

variable {p : R3}

theorem pole_norm (hp : ‖p‖ = 1) (x : R3) : ‖pole p x‖ = ‖x‖ := by
  rw [pole,norm_smul,hp,mul_one,norm_norm]

theorem pole_tendsto (hp : ‖p‖ = 1) : Tendsto (pole p) infinity infinity := by
  rw [ADM.infinity,tendsto_comap_iff]
  simp only [Function.comp_def,pole_norm hp]
  exact cartesian.large

theorem pole_endpoint (p : R3) : Endpoint cartesian (pole p) := by
  constructor
  · filter_upwards [ADM.eventually_gt 0] with x hx
    exact (contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)).smul contDiffAt_const
  · intro n
    have he := (radius_estimates n).1.smul (Estimate.const cartesian n p)
    rw [add_zero] at he
    exact he

theorem pole_derivative {x : R3} (hx : x ≠ 0) (u : R3) :
    fderiv ℝ (pole p) x u = (‖x‖⁻¹ * ⟪x,u⟫) • p := by
  have h := (Green.hasFDerivAt_radius hx).smul_const p
  rw [show pole p = fun y => ‖y‖ • p from rfl,h.fderiv]
  rfl

theorem Geometry.ray (h : Geometry g Γ) (hp : ‖p‖ = 1) :
    ∃ F, Transported cartesian g Γ (pole p) F := by
  let : CompleteSpace SpatialEnd := FiniteDimensional.completeSpace ℝ SpatialEnd
  let r := fun t : ℝ => t • p
  let A := fun t => Γ (r t) p
  have hd (t : ℝ) : HasDerivAt r p t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const p
  have hs : ContDiff ℝ ∞ A :=
    (h.smooth.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const
  have hb : ∀ᶠ y in infinity, ‖Γ y‖ ≤ 1/2 := by
    have ht := ((h.connection 0).tendsToZero (by norm_num)).norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨R,hR,ht⟩ := ADM.eventually_iff.mp
    (h.coframe.and (hb.and (h.regular.and h.compatible)))
  let a := R + 2
  have h₁ (t : ℝ) (ht' : a - 1 ≤ t) : R < ‖r t‖ := by
    have hpos : 0 < t := by unfold a at ht'; linarith
    unfold r
    rw [norm_smul,hp,mul_one,Real.norm_of_nonneg hpos.le]
    unfold a at ht'
    linarith
  have h₂ (t : ℝ) (ht' : a - 1 ≤ t) : ‖A t‖ ≤ 1/2 := by
    exact ((Γ (r t)).le_opNorm p).trans (by
      rw [hp,mul_one]
      exact (ht _ (h₁ _ ht')).2.1)
  obtain ⟨U,hU⟩ := (ht _ (h₁ a (by linarith))).1
  obtain ⟨f,hf,hdf⟩ := RayTransport.global_solution
    (A:=A) (a:=a) (fun _ _ => hs.continuous.continuousAt) h₂ U
  have hfs := RayTransport.smooth_solution (A:=A) hs.contDiffOn hdf
  let F := fun x : R3 => f ‖x‖
  refine ⟨F,h.transported (pole_endpoint p) (pole_tendsto hp)
    (Eventually.of_forall (fun x => by rw [pole_norm hp]; exact half_le_self (norm_nonneg x))) ?_ ?_ ?_⟩

  · filter_upwards [ADM.eventually_gt a] with x hx
    have hm : a-1 < ‖x‖ := by linarith
    have h0 := norm_pos_iff.mp (show 0 < ‖x‖ by unfold a at hx; linarith)
    exact (hfs.contDiffAt (Ioi_mem_nhds hm)).comp x (contDiffAt_id.norm ℝ h0)
  · filter_upwards [ADM.eventually_gt a] with x hx
    have he (t : ℝ) (ht' : a ≤ t) :=
      (ht _ (h₁ t (show a-1 ≤ t by linarith))).2.2
    have hc : ContinuousOn (g ∘ r) (Icc a ‖x‖) :=
      fun t ht' => ((he t ht'.1).1.continuousAt.comp (hd t).continuousAt).continuousWithinAt
    have hfc : ContinuousOn f (Icc a ‖x‖) := hfs.continuousOn.mono
      (fun _ ht' => show a-1 < _ by linarith [ht'.1])
    apply preserved (U:=f) (G:=g ∘ r) hx.le hs.continuous.continuousOn
      (fun t ht' => h₂ t (by linarith [ht'.1])) hfc hc
      (fun t ht' => hdf t (by linarith [ht'.1]))
    · intro t ht'
      have hf' := (he t ht'.1.le).1.hasFDerivAt.comp_hasDerivAt t (hd t)
      rw [(he t ht'.1.le).2] at hf'
      exact hf'
    · rw [hf]; exact hU
  · intro n
    apply (Estimate.zero_fun cartesian n (-(5/2)) (Y:=Acceleration)).congr
    filter_upwards [ADM.eventually_gt a] with x hx
    have hm : a-1 < ‖x‖ := by linarith
    have h0 := norm_pos_iff.mp (show 0 < ‖x‖ by unfold a at hx; linarith)
    have hh := (hdf ‖x‖ hm).hasFDerivAt.comp x (Green.hasFDerivAt_radius h0)
    ext1 u
    rw [error_apply,pole_derivative h0,show F = f ∘ norm from rfl,hh.fderiv,map_smul,
      mul_smul_comm]
    exact (sub_self _).symm

end StationaryEnds.Completion.Frame
