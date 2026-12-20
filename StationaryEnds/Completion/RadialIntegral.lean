module

public import StationaryEnds.Completion.OutgoingProfiles

/-!
# Exterior radial moments

For a field decaying with its derivatives at rate `R^(-k-3/2)`, its
`k`th radial moment from one to infinity converges and has the same
decay. Compactifying by reciprocal radius realizes the integral as a
bounded linear map on continuous profiles and gives its derivative.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6



variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E3 → Y} {x : E3} {R p : ℝ} {n : ℕ}

/-- Given smoothness on a fixed tail, the estimate at each derivative
order extends inwards to one common (slightly smaller) tail. -/
theorem uniform_exterior_bounds (hs : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ f x)
    (he : ∀ n, Estimate cartesian n p f) :
    ∃ R, ∀ n, ExteriorBounds R p n f := by
  obtain ⟨r,hr,h⟩ := ADM.eventually_iff.mp hs
  refine ⟨r+1,fun n => ⟨by linarith,fun x hx => (h x (by linarith)).of_le (by simp),?_⟩⟩
  intro j hj
  obtain ⟨C,hC,hc⟩ := (he n).iterated hj
  obtain ⟨s,_,hh⟩ := ADM.eventually_iff.mp hc
  let K := closedBall (0:E3) s ∩ {x : E3 | r+1 ≤ ‖x‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let g := fun x => ‖iteratedFDeriv ℝ j f x‖ / ‖x‖^(p-j)
  have hg : ContinuousOn g K := by
    intro x hx
    have hx' : r+1 ≤ ‖x‖ := hx.2
    have hx₀ : 0 < ‖x‖ := by linarith
    have hd := (h x (by linarith)).continuousAt_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ ∞ by simp)
    exact (hd.norm.div (continuous_norm.continuousAt.rpow_const (Or.inl hx₀.ne'))
      (Real.rpow_pos_of_pos hx₀ _).ne').continuousWithinAt
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hg
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro x hx
  have hx₀ : 0 < ‖x‖ := by linarith
  rcases le_or_gt ‖x‖ s with hx' | hx'
  · have hdx : |g x| ≤ D := by simpa using hD x ⟨mem_closedBall_zero_iff.mpr hx',hx.le⟩
    have hle : g x ≤ max C D := (le_abs_self _).trans (hdx.trans (le_max_right _ _))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx₀ _)).mp hle
  · exact (hh x hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_pos_of_pos hx₀ _).le)

theorem ExteriorBounds.profile_regular (h : ExteriorBounds R p n f) (hx : R + 3 < ‖x‖) :
    ContDiffAt ℝ n (fun z => superpose h.family (rayConstant z)) x := by
  induction n generalizing Y p with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨univ,univ_mem,
      ((superpose h.family).continuous.comp rayConstant.continuous).continuousOn⟩
  | succ n ih =>
    let L := (ContinuousLinearMap.compL ℝ E3 C(RayTime,E3) C(RayTime,Y)).flip rayConstant
    let D := fun y => L (pointwise RayTime E3 Y (superpose h.derivative.family (rayConstant y)))
    rw [Nat.cast_succ]
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨D,?_,?_⟩
    · refine ⟨{z | R + 3 < ‖z‖},continuous_norm.continuousAt.eventually (lt_mem_nhds hx),
        fun y hy => ?_⟩
      exact (h.profile_derivative (u:=rayConstant y) fun _ => hy).comp y rayConstant.hasFDerivAt
    exact L.contDiff.contDiffAt.comp _
      ((pointwise RayTime E3 Y).contDiff.contDiffAt.comp _ (ih h.derivative))

namespace RadialIntegral

/-- On the compact profile the residual weight is integrable. -/
noncomputable def weighted (H : C(RayTime,Y)) (t : ℝ) : Y :=
  (max t 1)^(-(5/4:ℝ)) • H (rayTime t)

theorem weighted_continuous (H : C(RayTime,Y)) : Continuous (weighted H) :=
  ((continuous_id.max continuous_const).rpow_const
    (fun s => Or.inl (zero_lt_one.trans_le (le_max_right s (1 : ℝ))).ne')).smul
    (H.continuous.comp continuous_rayTime)

theorem weighted_bound (H : C(RayTime,Y)) {t : ℝ} (ht : 1 ≤ t) :
    ‖weighted H t‖ ≤ ‖H‖ * t^(-(5/4:ℝ)) := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [weighted,max_eq_left ht,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (H.norm_coe_le_norm _) (by positivity)

theorem weighted_integrable (H : C(RayTime,Y)) : IntegrableOn (weighted H) (Ioi 1) := by
  refine Integrable.mono' (g := fun t : ℝ => ‖H‖ * t^(-(5/4:ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1)
      zero_lt_one).const_mul ‖H‖) (weighted_continuous H).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => weighted_bound H (le_of_lt ht)

noncomputable def average (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] :
    C(RayTime,Y) →L[ℝ] Y := by
  let L : C(RayTime,Y) →ₗ[ℝ] Y := {
    toFun := fun H => ∫ t in Ioi (1:ℝ), weighted H t
    map_add' := fun H K => by
      have he : weighted (H+K) = fun t => weighted H t + weighted K t := by
        funext t
        simp [weighted,smul_add]
      rw [he,integral_add (weighted_integrable _) (weighted_integrable _)]
    map_smul' := fun c H => by
      have he : weighted (c • H) = fun t => c • weighted H t := by
        funext t
        exact smul_comm _ _ _
      rw [he,integral_smul]
      rfl }
  refine L.mkContinuous 4 fun H => ?_
  change ‖∫ t in Ioi (1:ℝ), weighted H t‖ ≤ 4 * ‖H‖
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ)< -1)
      zero_lt_one).const_mul ‖H‖)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => weighted_bound H (le_of_lt ht))).trans ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one,Real.one_rpow]
  linarith

theorem average_apply [CompleteSpace Y] (H : C(RayTime,Y)) :
    average Y H = ∫ t in Ioi (1:ℝ), weighted H t := rfl

/-- The `k`th improper radial moment. -/
noncomputable def moment [CompleteSpace Y] (k : ℕ) (f : E3 → Y) (x : E3) : Y :=
  ∫ t in Ioi (1:ℝ), t^k • f (t • x)

variable [CompleteSpace Y] {k : ℕ}

omit [CompleteSpace Y] in
theorem scaled (h : ExteriorBounds R p n f) (hx : R+2 < ‖x‖) (hp : p = -k - 3/2)
    {t : ℝ} (ht : 1 ≤ t) :
    weighted (superpose h.family (rayConstant x)) t = t^k • f (t • x) := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [weighted,max_eq_left ht,superpose_apply,show rayConstant x (rayTime t) = x from rfl,
    h.family_apply hx,rayCoefficient,ite_eq_right (rayTime_positive _).ne',rayTime_coe ht,inv_inv,
    smul_smul,Real.inv_rpow ht₀.le,← Real.rpow_neg ht₀.le,← Real.rpow_add ht₀]
  rw [show -(5/4:ℝ) + -(p+1/4) = k by rw [hp];ring, Real.rpow_natCast]

omit [CompleteSpace Y] in
theorem integrable (h : ExteriorBounds R p n f) (hx : R+2 < ‖x‖) (hp : p = -k - 3/2) :
    IntegrableOn (fun t : ℝ => t^k • f (t • x)) (Ioi 1) :=
  (weighted_integrable (superpose h.family (rayConstant x))).congr_fun
    (fun _ ht => scaled h hx hp (le_of_lt ht)) measurableSet_Ioi

theorem formula (h : ExteriorBounds R p n f) (hx : R+2 < ‖x‖) (hp : p = -k - 3/2) :
    moment k f x = average Y (superpose h.family (rayConstant x)) := by
  rw [moment,average_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => (scaled h hx hp (le_of_lt ht)).symm

theorem estimate (h : ExteriorBounds R p n f) (hp : p = -k - 3/2) :
    Estimate cartesian n p (moment k f) := by
  have hm := h.profile_estimate (P:=rayConstant) (S:=cartesian)
    (by rw [hp]; have := Nat.cast_nonneg (α:=ℝ) k;linarith)
    (Eventually.of_forall fun x _ => show ‖x‖/2 ≤ ‖x‖ by linarith [norm_nonneg x])
  apply (hm.map (average Y)).congr
  exact (ADM.eventually_gt (R+2)).mono fun x hx => (formula h hx hp).symm

theorem regular (h : ExteriorBounds R p n f) (hx : R+3 < ‖x‖) (hp : p = -k - 3/2) :
    ContDiffAt ℝ n (moment k f) x := by
  refine ((average Y).contDiff.contDiffAt.comp x
    (h.profile_regular hx)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (show R+2 < ‖x‖ by linarith))] with y hy
  exact formula h hy hp

theorem derivative (h : ExteriorBounds R p (n+1) f) (hx : R+3 < ‖x‖)
    (hp : p = -k - 3/2) :
    HasFDerivAt (moment k f) (moment (k+1) (fderiv ℝ f) x) x := by
  have hd := ((average Y).hasFDerivAt.comp x
    ((h.profile_derivative (u:=rayConstant x) fun _ => hx).comp x rayConstant.hasFDerivAt))
  let H := superpose h.derivative.family (rayConstant x)
  have he : (average Y).comp (pointwise RayTime E3 Y H ∘L rayConstant) =
      moment (k+1) (fderiv ℝ f) x := by
    ext v : 1
    have hp' : p-1 = -((k+1:ℕ):ℝ)-3/2 := by rw [hp];push_cast;ring
    have hx' : R+2 < ‖x‖ := by linarith
    rw [ContinuousLinearMap.comp_apply,average_apply,moment,
      ContinuousLinearMap.integral_apply (integrable h.derivative hx' hp')]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact DFunLike.congr_fun (scaled h.derivative hx' hp' (le_of_lt ht)) v
  rw [← he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (show R+2 < ‖x‖ by linarith))] with y hy
  exact formula h hy hp

end RadialIntegral

end StationaryEnds.Completion
