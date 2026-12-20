module

public import StationaryEnds.Completion.FrameRay

/-! # Parallel transport along a family of exterior chords

The path coefficient is uniformly small in the supremum norm,
because the chord remains at a definite fraction of the radius.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM Profile
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable local instance : CompleteSpace SpatialEnd :=
  FiniteDimensional.completeSpace ℝ SpatialEnd

abbrev Path := C(RayTime,R3)
abbrev ConnectionPath := C(RayTime,SpatialEnd)

variable {S : Scale R3} {g : R3 → SpatialForm} {Γ : R3 → Acceleration}
    {P Q : R3 → R3} {F : R3 → SpatialEnd} {c : ℝ}

noncomputable def ramp : R3 →L[ℝ] Path :=
  (Profile.bilinear RayTime (ContinuousLinearMap.lsmul ℝ ℝ)
    ⟨fun t => (t:ℝ),continuous_subtype_val⟩) ∘L Profile.constant RayTime R3

noncomputable def path (P Q : R3 → R3) (x : R3) : Path :=
  Profile.constant RayTime R3 (P x) + ramp (Q x - P x)

theorem path_apply (P Q : R3 → R3) (x : R3) (t : RayTime) :
    path P Q x t = P x + (t:ℝ) • (Q x - P x) := rfl

@[simp] theorem path_start (P Q : R3 → R3) (x : R3) : path P Q x 0 = P x := by simp [path_apply]

@[simp] theorem path_end (P Q : R3 → R3) (x : R3) : path P Q x 1 = Q x := by simp [path_apply]

theorem path_curve (P Q : R3 → R3) (x : R3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curve (path P Q x) t = P x + t • (Q x - P x) := by
  rw [curve_eq _ ht,path_apply]

theorem path_velocity (P Q : R3 → R3) (x : R3) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curve (path P Q x)) (Q x - P x) t := by
  have he := (((hasDerivAt_id' t).smul_const (Q x - P x)).const_add (P x))
  rw [one_smul] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using path_curve P Q x hs

theorem path_smooth {x : R3} (hp : ContDiffAt ℝ ∞ P x) (hq : ContDiffAt ℝ ∞ Q x) :
    ContDiffAt ℝ ∞ (path P Q) x :=
  ((Profile.constant RayTime R3).contDiff.contDiffAt.comp x hp).add
    (ramp.contDiff.contDiffAt.comp x (hq.sub hp))

theorem path_derivative {x : R3} (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (u : R3) :
    fderiv ℝ (path P Q) x u = path (fun y => fderiv ℝ P y u) (fun y => fderiv ℝ Q y u) x := by
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  have he := (hq.differentiableAt (by simp)).hasFDerivAt
  have hh := ((Profile.constant RayTime R3).hasFDerivAt.comp x hd).add
    (ramp.hasFDerivAt.comp x (he.sub hd))
  exact congrArg (fun L : R3 →L[ℝ] Path => L u) hh.fderiv

theorem path_rate (hp : Endpoint S P) (hq : Endpoint S Q) (n : ℕ) :
    Estimate S n 1 (path P Q) :=
  ((hp.bound n).map (Profile.constant RayTime R3)).add
    (((hq.bound n).sub (hp.bound n)).map ramp)

/-- A uniformly exterior family of chords. -/
structure Chord (S : Scale R3) (P Q : R3 → R3) : Prop where
  first : Endpoint S P
  second : Endpoint S Q
  large : ∀ᶠ x in S.tail, ∀ t, (1/8) * S.radius x ≤ ‖path P Q x t‖

/-- The connection evaluated on path velocity. -/
noncomputable def pathCoefficient (h : Geometry g Γ) (P Q : R3 → R3) (x : R3) : ConnectionPath :=
  pointwise RayTime R3 SpatialEnd (lift h.smooth (path P Q x))
    (Profile.constant RayTime R3 (Q x - P x))

theorem coefficient_apply (h : Geometry g Γ) (P Q : R3 → R3) (x : R3) (t : RayTime) :
    pathCoefficient h P Q x t = Γ (path P Q x t) (Q x - P x) := rfl

theorem pathCoefficient_smooth (h : Geometry g Γ) {x : R3}
    (hp : ContDiffAt ℝ ∞ P x) (hq : ContDiffAt ℝ ∞ Q x) :
    ContDiffAt ℝ ∞ (pathCoefficient h P Q) x := by
  have hs := ((Profile.lift_smooth (K:=RayTime) h.smooth).contDiffAt.comp x
    (path_smooth hp hq))
  exact (((pointwise RayTime R3 SpatialEnd).contDiff.contDiffAt.comp x hs).clm_apply
    ((Profile.constant RayTime R3).contDiff.contDiffAt.comp x (hq.sub hp)))

theorem coefficient_derivative (h : Geometry g Γ) {x : R3}
    (hp : ContDiffAt ℝ ∞ P x) (hq : ContDiffAt ℝ ∞ Q x) (u : R3) (t : RayTime) :
    fderiv ℝ (pathCoefficient h P Q) x u t =
      fderiv ℝ Γ (path P Q x t) (fderiv ℝ (path P Q) x u t) (Q x - P x) +
        Γ (path P Q x t) (fderiv ℝ Q x u - fderiv ℝ P x u) := by
  let L : ConnectionPath →L[ℝ] SpatialEnd := ContinuousMap.evalCLM ℝ t
  let M : Path →L[ℝ] R3 := ContinuousMap.evalCLM ℝ t
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  have he := (hq.differentiableAt (by simp)).hasFDerivAt
  have hc := (h.smooth.differentiable (by simp) (path P Q x t)).hasFDerivAt.comp x
    (M.hasFDerivAt.comp x ((path_smooth hp hq).differentiableAt (by simp)).hasFDerivAt)
  have h₁ := L.hasFDerivAt.comp x
    ((pathCoefficient_smooth h hp hq).differentiableAt (by simp)).hasFDerivAt
  have h₂ := hc.clm_apply (he.sub hd)
  have hh := congrArg (fun A : R3 →L[ℝ] SpatialEnd => A u) (h₁.unique h₂)
  rw [add_comm]
  exact hh

theorem Chord.coefficient_rate (hc : Chord S P Q) (h : Geometry g Γ) (n : ℕ) :
    Estimate S n 0 (pathCoefficient h P Q) := by
  have ha := lift_estimate h.smooth (h.connection n) (by norm_num)
    (path_rate hc.first hc.second n) (by norm_num) hc.large
  have hb := ((hc.second.bound n).sub (hc.first.bound n)).map (Profile.constant RayTime R3)
  have he := (ha.map (pointwise RayTime R3 SpatialEnd)).clm_apply hb
  rw [neg_add_cancel] at he
  exact he

theorem Chord.coefficient_small (hc : Chord S P Q) (h : Geometry g Γ) :
    ∀ᶠ x in S.tail, ‖pathCoefficient h P Q x‖ ≤ 1/2 := by
  obtain ⟨C,hC,hb⟩ := ((hc.second.bound 0).sub (hc.first.bound 0)).growth
  have he := (lift_small h.smooth h.small (by norm_num) hc.large).mul_const C
  rw [zero_mul] at he
  filter_upwards [hb,he.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx hh
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  rw [coefficient_apply]
  rw [Real.rpow_one] at hx
  calc
    _ ≤ ‖Γ (path P Q x t)‖ * ‖Q x-P x‖ := (Γ _).le_opNorm _
    _ ≤ ‖lift h.smooth (path P Q x)‖ * (C * S.radius x) := mul_le_mul
      ((lift h.smooth (path P Q x)).norm_coe_le_norm t) hx (norm_nonneg _) (norm_nonneg _)
    _ ≤ 1/2 := by convert hh using 1; ring

/-- Transport of a previously chosen coframe to the other endpoint. -/
noncomputable def family (h : Geometry g Γ) (P Q : R3 → R3) (F : R3 → SpatialEnd)
    (x : R3) : ConnectionPath :=
  transport (pathCoefficient h P Q x) (F x)

noncomputable def advance (h : Geometry g Γ) (P Q : R3 → R3) (F : R3 → SpatialEnd)
    (x : R3) : SpatialEnd := family h P Q F x 1

theorem Chord.family_smooth (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) :
    ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ (family h P Q F) x := by
  filter_upwards [hc.first.smooth,hc.second.smooth,hf.smooth,hc.coefficient_small h]
    with x h₁ h₂ h₃ h₄ using transport_smooth (pathCoefficient_smooth h h₁ h₂) h₃ h₄

theorem Chord.family_rate (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) (n : ℕ) : Estimate S n 0 (family h P Q F) :=
  transport_rate (hc.coefficient_rate h n) (hf.bound n) (hc.coefficient_small h)

theorem Chord.advance_metric (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) :
    ∀ᶠ x in S.tail, gram (advance h P Q F x) = g (Q x) := by
  filter_upwards [hc.coefficient_small h,hf.metric,along (by norm_num) hc.large
    (h.regular.and h.compatible)] with x ha hi he
  let A := curve (pathCoefficient h P Q x)
  let B := curve (family h P Q F x)
  let X := curve (path P Q x)
  have hb (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ‖A t‖ ≤ 1/2 :=
    ((pathCoefficient h P Q x).norm_coe_le_norm _).trans ha
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt B (B t * A t) t :=
    transport_derivative ha (F x) ht
  have hst : B 0 = F x := by
    rw [show B 0 = family h P Q F x 0 from curve_coe _ 0]
    exact transport_zero ha (F x)
  have hx0 : X 0 = P x := (curve_coe (path P Q x) 0).trans (path_start P Q x)
  have hx1 : X 1 = Q x := (curve_coe (path P Q x) 1).trans (path_end P Q x)
  have he' (t : ℝ) : DifferentiableAt ℝ g (X t) ∧
      ∀ u, fderiv ℝ g (X t) u = evolve (Γ (X t) u) (g (X t)) := he _
  have hg : ContinuousOn (g ∘ X) (Icc (0:ℝ) 1) := fun t _ =>
    ((he' t).1.continuousAt.comp (curve_continuous _).continuousAt).continuousWithinAt
  have hl (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (g ∘ X) (evolve (A t) (g (X t))) t := by
    have hh := (he' t).1.hasFDerivAt.comp_hasDerivAt t (path_velocity P Q x ht)
    rw [(he' t).2] at hh
    exact hh
  have h0 : gram (B 0) = g (X 0) := by rw [hst,hx0,hi]
  have hv := preserved zero_le_one (curve_continuous _).continuousOn hb
    (curve_continuous _).continuousOn hg hd hl h0
  rw [Function.comp_apply,hx1,show curve (family h P Q F x) 1 = family h P Q F x 1 from curve_coe _ 1] at hv
  exact hv

theorem advance_at_endpoint (h : Geometry g Γ) (P : R3 → R3) (F : R3 → SpatialEnd)
    {Q' : R3 → R3} {x : R3} (he : Q x = Q' x) :
    advance h P Q F x = advance h P Q' F x := by
  have hc : pathCoefficient h P Q x = pathCoefficient h P Q' x := by
    ext1 t
    rw [coefficient_apply,coefficient_apply,path_apply,path_apply,he]
  rw [advance,advance,family,family,hc]

theorem advance_stationary (h : Geometry g Γ) (F : R3 → SpatialEnd)
    {x : R3} (he : Q x = P x) : advance h P Q F x = F x := by
  have hc : pathCoefficient h P Q x = 0 := by
    ext1 t
    rw [coefficient_apply,he,sub_self,map_zero]
    rfl
  have ha : ‖(0:ConnectionPath)‖ ≤ 1/2 := by simp
  rw [advance,family,hc,transport_eq ha,mul_zero,map_zero,add_zero,constant_apply]

end StationaryEnds.Completion.Frame
