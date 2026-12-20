module

public import StationaryEnds.Completion.AngularDecay
public import StationaryEnds.Completion.ContinuousProfiles

/-! # Pointwise estimates on a compact family of paths

The paths may be chords whose endpoints depend on position.
All parameter derivatives are controlled in the supremum norm.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Profile

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {K : Type} [TopologicalSpace K] [CompactSpace K]

noncomputable def lift {a : X → Y} (ha : ContDiff ℝ ∞ a) : C(C(K,X),C(K,Y)) :=
  superpose ⟨fun z => a z.2,ha.continuous.comp continuous_snd⟩

@[simp] theorem lift_apply {a : X → Y} (ha : ContDiff ℝ ∞ a) (u : C(K,X)) (t : K) :
    lift ha u t = a (u t) := rfl

theorem lift_derivative {a : X → Y} (ha : ContDiff ℝ ∞ a) (u : C(K,X)) :
    HasFDerivAt (lift ha)
      (pointwise K X Y (lift (ha.fderiv_right (by simp)) u)) u :=
  superpose_derivative (Eventually.of_forall fun v t =>
    (ha.differentiable (by simp) (v t)).hasFDerivAt)


theorem lift_smooth {a : X → Y} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (lift (K:=K) ha) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Y with
  | zero => exact contDiff_zero.mpr (lift ha).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,(pointwise K X Y).contDiff.comp (ih (ha.fderiv_right (by simp))),
      lift_derivative ha⟩

variable {S : Scale X} {c p : ℝ} {n : ℕ} {u : X → C(K,R3)}

omit [NormedSpace ℝ X] [CompactSpace K] in
/-- Along a path staying uniformly away from the origin relative to
the current radius, eventual estimates hold simultaneously at all times. -/
theorem along (hc : 0 < c) (hr : ∀ᶠ x in S.tail, ∀ t, c * S.radius x ≤ ‖u x t‖)
    {P : R3 → Prop} (h : ∀ᶠ z in infinity, P z) :
    ∀ᶠ x in S.tail, ∀ t, P (u x t) := by
  obtain ⟨R,_,hR⟩ := ADM.eventually_iff.mp h
  filter_upwards [hr,(S.large.const_mul_atTop hc).eventually (eventually_gt_atTop R)] with x hx hx'
  exact fun t => hR _ (hx'.trans_le (hx t))

theorem lift_estimate {a : R3 → Y} (ha : ContDiff ℝ ∞ a)
    (hb : Estimate cartesian n p a) (hp : p ≤ 0) (hu : Estimate S n 1 u)
    (hc : 0 < c) (hr : ∀ᶠ x in S.tail, ∀ t, c * S.radius x ≤ ‖u x t‖) :
    Estimate S n p (fun x => lift ha (u x)) := by
  induction n generalizing Y p
  all_goals
    have hg : Growth S p (fun x => lift ha (u x)) := by
      obtain ⟨C,hC,hA⟩ := hb.growth
      refine ⟨C * c^p,by positivity,?_⟩
      filter_upwards [along hc hr hA,hr,S.large_one] with x hx hx' hx1
      have hs := zero_lt_one.trans_le hx1
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      calc
        _ ≤ C * ‖u x t‖ ^ p := hx t
        _ ≤ C * (c * S.radius x) ^ p := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (hx' t) hp) hC
        _ = _ := by rw [Real.mul_rpow hc.le hs.le,mul_assoc]
    rw [Estimate]
    refine ⟨hu.smooth.mono (fun x hx => ?_),hg,?_⟩
    · exact (show ∀ {m : ℕ}, ContDiffAt ℝ m u x →
        ContDiffAt ℝ m (fun z => lift ha (u z)) x from
        fun {m} he => ((lift_smooth ha).of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x he) hx
  case zero => trivial
  case succ n ih _ _ =>
    have hd := ih (ha.fderiv_right (by simp)) hb.derivative (by linarith) hu.lower
    have he := (hd.map (pointwise K R3 Y)).clm_comp hu.derivative
    rw [sub_self,add_zero] at he
    apply he.congr
    filter_upwards [hu.smooth] with x hx
    exact ((lift_derivative ha _).comp x
      (hx.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

omit [NormedSpace ℝ X] in
theorem lift_small {a : R3 → Y} (ha : ContDiff ℝ ∞ a)
    (h : Tendsto (fun y => ‖y‖ * ‖a y‖) infinity (𝓝 0))
    (hc : 0 < c) (hr : ∀ᶠ x in S.tail, ∀ t, c * S.radius x ≤ ‖u x t‖) :
    Tendsto (fun x => S.radius x * ‖lift ha (u x)‖) S.tail (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    filter_upwards [S.large_one] with x hx using
      ha'.trans_le (mul_nonneg (zero_le_one.trans hx) (norm_nonneg _))
  · intro ε hε
    filter_upwards [S.large_one,hr,along hc hr (h.eventually
      (gt_mem_nhds (show 0 < c * (ε/2) by positivity)))] with x hx hxu hx'
    have hs := zero_lt_one.trans_le hx
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [mul_comm,← le_div_iff₀ hs]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [lift_apply,le_div_iff₀ hs,mul_comm]
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hxu t) (norm_nonneg _)).trans (hx' t).le

/-- The constant profile. -/
noncomputable def constant (K X : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : X →L[ℝ] C(K,X) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun _ =>
      le_of_eq (by rw [one_mul]; rfl))

@[simp] theorem constant_apply (x : X) (t : K) : constant K X x t = x := rfl

/-- Apply a bilinear operation at every time parameter. -/
noncomputable def bilinear (K : Type) [TopologicalSpace K] [CompactSpace K]
    (L : X →L[ℝ] Y →L[ℝ] Z) : C(K,X) →L[ℝ] C(K,Y) →L[ℝ] C(K,Z) :=
  pointwise K Y Z ∘L L.compLeftContinuous ℝ K

@[simp] theorem bilinear_apply (L : X →L[ℝ] Y →L[ℝ] Z)
    (f : C(K,X)) (g : C(K,Y)) (t : K) : bilinear K L f g t = L (f t) (g t) := rfl

end Profile

end StationaryEnds.Completion
