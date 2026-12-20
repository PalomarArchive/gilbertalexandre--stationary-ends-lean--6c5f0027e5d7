module

public import StationaryEnds.RiemannianAppendix.BlowdownSpeed
public import StationaryEnds.RiemannianAppendix.BlowdownInversion

/-!
# Local inverse maps and minimizing curve lifts

A smooth injection on a ball with a positive definite pullback has
a smooth inverse there. A minimizing curve starting near the center
stays inside for an explicit time determined by the lower metric
bound. This gives both coverage and metric estimates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

theorem physical_euclidean : Physical volume (Homeomorph.refl E3) (fun _ => flatMetric) where
  smooth := contDiff_const
  symm _ v w := real_inner_comm w v
  pos _ v hv := by
    rw [flatMetric_apply,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  length γ hγ := by
    have hc : ContinuousOn (deriv γ) (Icc 0 1) := fun t ht =>
      ((hγ t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ uIcc 0 1, DifferentiableAt ℝ γ x := by
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => (hγ t ht).differentiableAt (by simp)
    have h := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := deriv γ) zero_le_one
    rw [intervalIntegral.integral_deriv_eq_sub hd (hc.intervalIntegrable_of_Icc zero_le_one)] at h
    simpa [dist_eq_norm,flatMetric_apply,real_inner_self_eq_norm_sq] using h
  vol K _ := by simp [density_flat]

lemma distance_flat {γ : ℝ → E3} {C T : ℝ}
    (hc : ContinuousOn γ (Icc 0 T)) (hT : 0 < T) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ C) :
    ‖γ T - γ 0‖ ≤ C * T := by
  rw [← dist_eq_norm]
  apply physical_euclidean.distance_of_speed hc hT hC
  intro t ht
  obtain ⟨v,hd,hv⟩ := hv t ht
  refine ⟨v,hd,?_⟩
  rw [flatMetric_apply,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

variable {g : E3 → Bil3} {F : E3 → E3} {S c R T : ℝ}

/-- Local lower metric bound on a parameter ball with a collar. -/
structure MetricChart (g : E3 → Bil3) (S : ℝ) (F : E3 → E3) (R c : ℝ) : Prop where
  radius : 0 < R
  scale : 0 < S
  coefficient : 0 < c
  inj : InjOn F (ball 0 (2 * R))
  maps : ∀ u ∈ ball 0 (2 * R), ContDiffAt ℝ ∞ F u
  bound : ∀ u ∈ ball 0 (2 * R), ∀ v, c^2 * ‖v‖^2 ≤ scaledPullback g S F u v v

namespace MetricChart

variable (A : MetricChart g S F R c)

include A in
lemma collar : closedBall (0:E3) R ⊆ ball 0 (2*R) :=
  closedBall_subset_ball (by linarith [A.radius])

include A in
lemma regular {u : E3} (hu : u ∈ ball (0:E3) (2*R)) : RegularAt F u := by
  refine ⟨A.maps u hu,?_⟩
  intro v w he
  by_contra hne
  have h := A.bound u hu (v-w)
  rw [scaledPullback_apply,map_sub,he,sub_self,map_zero,mul_zero] at h
  exact h.not_gt (mul_pos (pow_pos A.coefficient 2)
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))

include A in
lemma open_inner : IsOpen (F '' ball (0:E3) R) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,hu,rfl⟩
  exact (A.regular (A.collar (ball_subset_closedBall hu))).image_mem (isOpen_ball.mem_nhds hu)

include A in
lemma compact_inner : IsCompact (F '' closedBall (0:E3) R) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (fun x hx => (A.maps x (A.collar hx)).continuousAt.continuousWithinAt)

def inverse (F : E3 → E3) (R : ℝ) := Function.invFunOn F (ball 0 (2*R))

include A in
lemma inverse_at {u : E3} (hu : u ∈ ball (0:E3) (2*R)) :
    inverse F R (F u) = u :=
  A.inj.leftInvOn_invFunOn hu

include A in
lemma inverse_mem {x : E3} (hx : x ∈ F '' closedBall 0 R) :
    inverse F R x ∈ closedBall 0 R ∧ F (inverse F R x) = x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [A.inverse_at (A.collar hu)]
  exact ⟨hu,rfl⟩

include A in
lemma diff_inverse {x : E3} (hx : x ∈ F '' closedBall 0 R) :
    DifferentiableAt ℝ (inverse F R) x := by
  obtain ⟨u,hu,rfl⟩ := hx
  have h := A.collar hu
  have ho := isOpen_ball.mem_nhds h
  have hr := A.regular h
  obtain ⟨L,hL⟩ := hr.isomorphism
  have hc : ContinuousAt (inverse F R) (F u) := by
    intro V hV
    rw [A.inverse_at h] at hV
    change inverse F R ⁻¹' V ∈ 𝓝 (F u)
    filter_upwards [hr.image_mem (inter_mem ho hV)] with z hz
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hz
    rwa [mem_preimage,A.inverse_at hw]
  have he : ∀ᶠ y in 𝓝 (F u), F (inverse F R y) = y :=
    (eventually_mem_set.mpr (hr.image_mem ho)).mono fun _ hy => Function.invFunOn_eq hy
  have hd : HasFDerivAt F (L : E3 →L[ℝ] E3) (inverse F R (F u)) := by rwa [A.inverse_at h]
  exact (hd.of_local_left_inverse hc he).differentiableAt

def lift (F : E3 → E3) (R : ℝ) (γ : ℝ → E3) := inverse F R ∘ γ

def UnitSpeed (g : E3 → Bil3) (γ : ℝ → E3) (T : ℝ) :=
  ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt γ v t ∧ g (γ t) v v = 1

def ScaledSpeed (g : E3 → Bil3) (S : ℝ) (γ : ℝ → E3) (T : ℝ) :=
  ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt γ v t ∧ g (γ t) v v = (S^2)⁻¹

include A in
theorem lifted {γ : ℝ → E3} (hc : Continuous γ) (hv : UnitSpeed g γ T)
    (hm : MapsTo γ (Icc 0 T) (F '' closedBall 0 R)) :
    ContinuousOn (lift F R γ) (Icc 0 T) ∧
    MapsTo (lift F R γ) (Icc 0 T) (closedBall 0 R) ∧
    ScaledSpeed (scaledPullback g S F) S (lift F R γ) T := by
  refine ⟨fun t ht => ((A.diff_inverse (hm ht)).continuousAt.comp
    hc.continuousAt).continuousWithinAt,fun _ ht => (A.inverse_mem (hm ht)).1,?_⟩
  intro t ht
  obtain ⟨v,hd,he⟩ := hv t ht
  have hh := hm (Ioo_subset_Icc_self ht)
  let η := lift F R γ
  obtain ⟨hk,hq⟩ := A.inverse_mem hh
  have hη : HasDerivAt η (fderiv ℝ (inverse F R) (γ t) v) t :=
    (A.diff_inverse hh).hasFDerivAt.comp_hasDerivAt t hd
  have hF := ((A.maps _ (A.collar hk)).differentiableAt (by simp)).hasFDerivAt
  have hr : F ∘ η =ᶠ[𝓝 t] γ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact (A.inverse_mem (hm hu)).2
  have h₁ := (hF.comp_hasDerivAt t hη).unique (hd.congr_of_eventuallyEq hr)
  refine ⟨_,hη,?_⟩
  change scaledPullback g S F (inverse F R (γ t)) _ _ = _
  rw [scaledPullback_apply,hq,h₁,he,mul_one]

include A in
lemma speed_bound {u v : E3} (hu : u ∈ closedBall 0 R)
    (he : scaledPullback g S F u v v = (S^2)⁻¹) :
    ‖v‖ ≤ (c*S)⁻¹ := by
  have hc := A.coefficient
  have hs := A.scale
  have h := A.bound _ (A.collar hu) v
  rw [he] at h
  rw [← one_div, le_div_iff₀ (by positivity)] at h
  rw [← one_div,le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

include A in
lemma lift_bound {γ : ℝ → E3} (hc : Continuous γ) (hT : 0 < T)
    (hv : UnitSpeed g γ T) (hm : MapsTo γ (Icc 0 T) (F '' closedBall 0 R)) :
    ‖lift F R γ T - lift F R γ 0‖ ≤ (c*S)⁻¹ * T := by
  obtain ⟨hc',hk,hs⟩ := A.lifted hc hv hm
  apply distance_flat hc' hT (inv_nonneg.mpr (mul_pos A.coefficient A.scale).le)
  intro t ht
  obtain ⟨v,hd,he⟩ := hs t ht
  exact ⟨_,hd,A.speed_bound (hk (Ioo_subset_Icc_self ht)) he⟩

include A in
theorem stays {γ : ℝ → E3} {u : E3} (hc : Continuous γ) (hv : UnitSpeed g γ T)
    (h0 : γ 0 = F u) (hu : u ∈ ball 0 R) (hT : (c*S)⁻¹ * T + ‖u‖ < R) :
    MapsTo γ (Icc 0 T) (F '' ball 0 R) := by
  let Z := Icc (0:ℝ) T ∩ γ ⁻¹' (F '' ball 0 R)ᶜ
  have hZ : IsCompact Z := isCompact_Icc.inter_right (A.open_inner.isClosed_compl.preimage hc)
  intro t ht
  by_contra h
  obtain ⟨q,hq⟩ := hZ.exists_isLeast ⟨t,ht,h⟩
  have hp : 0 < q := hq.1.1.1.lt_of_ne fun he => hq.1.2
    (show γ q ∈ F '' ball 0 R from ⟨u,hu,by rwa [← he,eq_comm]⟩)
  have hqT := hq.1.1.2
  have hm : MapsTo γ (Icc 0 q) (F '' closedBall 0 R) := by
    change Icc 0 q ⊆ γ ⁻¹' (F '' closedBall 0 R)
    rw [← closure_Ico hp.ne,(A.compact_inner.isClosed.preimage hc).closure_subset_iff]
    intro s hs
    have hx : γ s ∈ F '' ball 0 R := by
      by_contra hx
      exact hs.2.not_ge (hq.2 (show s ∈ Z from ⟨⟨hs.1,hs.2.le.trans hqT⟩,hx⟩))
    exact image_mono ball_subset_closedBall hx
  have hv' : UnitSpeed g γ q := fun s hs => hv s ⟨hs.1,hs.2.trans_le hqT⟩
  have hl := A.lift_bound hc hp hv' hm
  have hinit : lift F R γ 0 = u := by
    rw [lift,Function.comp_apply,h0,A.inverse_at (A.collar (ball_subset_closedBall hu))]
  rw [hinit] at hl
  have hq' := mul_le_mul_of_nonneg_left hqT
    (inv_nonneg.mpr (mul_pos A.coefficient A.scale).le)
  refine hq.1.2 (show γ q ∈ F '' ball 0 R from ⟨lift F R γ q,?_,
    (A.inverse_mem (hm (right_mem_Icc.mpr hp.le))).2⟩)
  rw [mem_ball,dist_zero_right]
  linarith [norm_le_norm_sub_add (lift F R γ q) u]

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}

include A in
theorem covers (h : UnitSegments Φ g) :
    ball (Φ (F 0)) (c * R * S) ⊆ (Φ ∘ F) '' ball 0 R := by
  intro x hx
  obtain ⟨z,rfl⟩ := Φ.surjective x
  have h₀ : (0:E3) ∈ ball 0 R := mem_ball_self A.radius
  by_cases he : F 0 = z
  · exact ⟨0,h₀,congrArg Φ he⟩
  obtain ⟨γ,hc,hγ,hz,hv⟩ := h _ _ he
  have hT : (c*S)⁻¹ * dist (Φ (F 0)) (Φ z) + ‖(0:E3)‖ < R := by
    rw [norm_zero,add_zero,inv_mul_lt_iff₀ (mul_pos A.coefficient A.scale),dist_comm]
    linarith [mem_ball.mp hx]
  have ht := A.stays hc hv hγ h₀ hT (right_mem_Icc.mpr dist_nonneg)
  rw [hz] at ht
  rw [Set.image_comp]
  exact Set.mem_image_of_mem Φ ht

include A in
theorem segment (h : UnitSegments Φ g) {u w : E3} (hu : u ∈ ball 0 R)
    (hw : w ∈ ball 0 R) (hne : u ≠ w)
    (ht : dist (Φ (F u)) (Φ (F w)) / S < c * (R - ‖u‖)) :
    let T := dist (Φ (F u)) (Φ (F w))
    ∃ η : ℝ → E3, ContinuousOn η (Icc 0 T) ∧ MapsTo η (Icc 0 T) (closedBall 0 R) ∧
      η 0 = u ∧ η T = w ∧ ScaledSpeed (scaledPullback g S F) S η T := by
  have hu' := A.collar (ball_subset_closedBall hu)
  have hw' := A.collar (ball_subset_closedBall hw)
  obtain ⟨γ,hc,h₀,h₁,hv⟩ := h _ _ (fun he => hne (A.inj hu' hw' he))
  have hT : (c*S)⁻¹ * dist (Φ (F u)) (Φ (F w)) + ‖u‖ < R := by
    rw [← lt_sub_iff_add_lt,inv_mul_lt_iff₀ (mul_pos A.coefficient A.scale)]
    linarith [(div_lt_iff₀ A.scale).mp ht]
  have hk := A.stays hc hv h₀ hu hT
  obtain ⟨hc',hm,hs⟩ := A.lifted hc hv (hk.mono Subset.rfl (image_mono ball_subset_closedBall))
  exact ⟨_,hc',hm,by rw [lift,Function.comp_apply,h₀,A.inverse_at hu'],
    by rw [lift,Function.comp_apply,h₁,A.inverse_at hw'],hs⟩

end MetricChart

end StationaryEnds.RiemannianAppendix.Blowdown
