module

public import StationaryEnds.Completion.FramePath

/-! # The curvature identity for a variation of chords

Differentiating parallel transport in the spatial parameter gives a
forced transport equation. Subtracting the connection in the variation
direction cancels the mixed derivative of the path. The forcing is
then exactly the curvature applied to the two path velocities.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM Profile
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable local instance : CompleteSpace SpatialEnd :=
  FiniteDimensional.completeSpace ℝ SpatialEnd

variable {S : Scale R3} {g : R3 → SpatialForm} {Γ : R3 → Acceleration}
    {P Q : R3 → R3} {F : R3 → SpatialEnd} {x : R3}

noncomputable def transverse (h : Geometry g Γ) (P Q : R3 → R3) (u x : R3) :
    ConnectionPath :=
  pointwise RayTime R3 SpatialEnd (lift h.smooth (path P Q x)) (fderiv ℝ (path P Q) x u)

noncomputable def residual (h : Geometry g Γ) (P Q : R3 → R3) (F : R3 → SpatialEnd)
    (u x : R3) : ConnectionPath :=
  fderiv ℝ (family h P Q F) x u - family h P Q F x * transverse h P Q u x

noncomputable def forcing (h : Geometry g Γ) (P Q : R3 → R3) (F : R3 → SpatialEnd)
    (u x : R3) : ConnectionPath :=
  family h P Q F x *
    pointwise RayTime R3 SpatialEnd
      (pointwise RayTime R3 Acceleration (lift h.curvature_smooth (path P Q x))
        (fderiv ℝ (path P Q) x u)) (Profile.constant RayTime R3 (Q x - P x))

theorem transverse_curve (h : Geometry g Γ) (P Q : R3 → R3) (u x : R3) (t : ℝ) :
    curve (transverse h P Q u x) t =
      Γ (curve (path P Q x) t) (curve (fderiv ℝ (path P Q) x u) t) := rfl

theorem transverse_derivative (h : Geometry g Γ) (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (u : R3) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curve (transverse h P Q u x))
      (fderiv ℝ Γ (curve (path P Q x) t) (Q x - P x)
        (curve (fderiv ℝ (path P Q) x u) t) +
      Γ (curve (path P Q x) t) (fderiv ℝ Q x u - fderiv ℝ P x u)) t := by
  have hh := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (path_velocity P Q x ht)
  have hd : HasDerivAt (curve (fderiv ℝ (path P Q) x u))
      (fderiv ℝ Q x u - fderiv ℝ P x u) t := by
    rw [path_derivative hp hq]
    exact path_velocity _ _ _ ht
  exact hh.clm_apply hd

theorem variation_formula (h : Geometry g Γ) (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (hf : ContDiffAt ℝ ∞ F x)
    (ha : ∀ᶠ y in 𝓝 x, ‖pathCoefficient h P Q y‖ ≤ 1/2) (u : R3) :
    fderiv ℝ (family h P Q F) x u = Profile.constant RayTime SpatialEnd (fderiv ℝ F x u) +
      primitive SpatialEnd (family h P Q F x * fderiv ℝ (pathCoefficient h P Q) x u +
        fderiv ℝ (family h P Q F) x u * pathCoefficient h P Q x) :=
  transport_variation (pathCoefficient_smooth h hp hq) hf ha u

theorem residual_initial (h : Geometry g Γ) (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (hf : ContDiffAt ℝ ∞ F x)
    (ha : ∀ᶠ y in 𝓝 x, ‖pathCoefficient h P Q y‖ ≤ 1/2) (u : R3) :
    residual h P Q F u x 0 = error Γ P F x u := by
  have hv : fderiv ℝ (family h P Q F) x u 0 = fderiv ℝ F x u := by
    rw [variation_formula h hp hq hf ha,ContinuousMap.add_apply,primitive_zero,
      constant_apply,add_zero]
  have hs : family h P Q F x 0 = F x := transport_zero ha.self_of_nhds _
  change fderiv ℝ (family h P Q F) x u 0 -
    family h P Q F x 0 * Γ (path P Q x 0) (fderiv ℝ (path P Q) x u 0) = _
  rw [hv,hs,path_start,path_derivative hp hq,path_start,error_apply]

theorem residual_final (h : Geometry g Γ) (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (hf : ContDiffAt ℝ ∞ (family h P Q F) x) (u : R3) :
    residual h P Q F u x 1 = error Γ Q (advance h P Q F) x u := by
  let L : ConnectionPath →L[ℝ] SpatialEnd := ContinuousMap.evalCLM ℝ (1:RayTime)
  have hv : fderiv ℝ (advance h P Q F) x u = fderiv ℝ (family h P Q F) x u 1 :=
    congrArg (fun A : R3 →L[ℝ] SpatialEnd => A u)
      (L.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (family h P Q F) x u 1 -
    family h P Q F x 1 * Γ (path P Q x 1) (fderiv ℝ (path P Q) x u 1) = _
  rw [path_end,path_derivative hp hq,path_end,error_apply,hv]
  rfl

private theorem variation_algebra (A B C D E U V : SpatialEnd) :
    U * (C + E) + V * A - (U * A * B + U * (D + E)) =
      U * (C - D + B * A - A * B) + (V - U * B) * A := by
  noncomm_ring

/-- The covariant variation has no derivatives of the connection
other than the antisymmetric combination in the curvature. -/
theorem residual_derivative (h : Geometry g Γ) (hp : ContDiffAt ℝ ∞ P x)
    (hq : ContDiffAt ℝ ∞ Q x) (hf : ContDiffAt ℝ ∞ F x)
    (ha : ∀ᶠ y in 𝓝 x, ‖pathCoefficient h P Q y‖ ≤ 1/2) (u : R3)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curve (residual h P Q F u x))
      (curve (forcing h P Q F u x) t +
        curve (residual h P Q F u x) t * curve (pathCoefficient h P Q x) t) t := by
  have hv := derivative_of_eq (variation_formula h hp hq hf ha u) ht
  have hd : HasDerivAt (curve (family h P Q F x))
      (curve (family h P Q F x) t * curve (pathCoefficient h P Q x) t) t :=
    transport_derivative ha.self_of_nhds _ ht
  have hb := transverse_derivative h hp hq u ht
  apply (hv.sub (hd.mul hb)).congr_deriv
  let s : RayTime := projIcc 0 1 zero_le_one t
  let Y := path P Q x s
  let W := fderiv ℝ (path P Q) x u s
  let R := Q x - P x
  let U := family h P Q F x s
  let V := fderiv ℝ (family h P Q F) x u s
  change U * (fderiv ℝ (pathCoefficient h P Q) x u s) + V * Γ Y R -
    (U * Γ Y R * Γ Y W + U * (fderiv ℝ Γ Y R W +
      Γ Y (fderiv ℝ Q x u - fderiv ℝ P x u))) =
      U * curvature Γ Y W R + (V - U * Γ Y W) * Γ Y R
  rw [coefficient_derivative h hp hq,curvature_apply]
  exact variation_algebra _ _ _ _ _ _ _

theorem Chord.forcing_rate (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) (u : R3) (n : ℕ) :
    Estimate S n (-(5/2)) (forcing h P Q F u) := by
  have hR := lift_estimate h.curvature_smooth (h.curved n) (by norm_num)
    (path_rate hc.first hc.second n) (by norm_num) hc.large
  have hV := (path_rate hc.first hc.second (n+1)).derivative.map
    (ContinuousLinearMap.apply ℝ Path u)
  have hD := ((hc.second.bound n).sub (hc.first.bound n)).map (Profile.constant RayTime R3)
  have h₁ := (hR.map (pointwise RayTime R3 Acceleration)).clm_apply hV
  have h₂ := (h₁.map (pointwise RayTime R3 SpatialEnd)).clm_apply hD
  have h₃ := (hc.family_rate h hf n).bilinear h₂ (ContinuousLinearMap.mul ℝ ConnectionPath)
  rw [show (0:ℝ) + (-(7/2) + (1-1) + 1) = -(5/2) by norm_num] at h₃
  exact h₃

theorem Chord.residual_formula (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) (u : R3) :
    ∀ᶠ x in S.tail, residual h P Q F u x =
      pathInverse (pathCoefficient h P Q x)
        (Profile.constant RayTime SpatialEnd (error Γ P F x u) +
          primitive SpatialEnd (forcing h P Q F u x)) := by
  filter_upwards [hc.first.smooth,hc.second.smooth,hf.smooth,
    S.localize (hc.coefficient_small h)] with x h₁ h₂ h₃ ha
  rw [← residual_initial h h₁ h₂ h₃ ha]
  exact forced ha.self_of_nhds (fun _ ht => residual_derivative h h₁ h₂ h₃ ha u ht)

theorem Chord.residual_rate (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) (u : R3) (n : ℕ) :
    Estimate S n (-(5/2)) (residual h P Q F u) := by
  have h₁ := ((hf.derivative n).map (ContinuousLinearMap.apply ℝ SpatialEnd u)).map
    (Profile.constant RayTime SpatialEnd)
  have h₂ := (hc.forcing_rate h hf u n).map (primitive SpatialEnd)
  have h₃ := (resolve_rate (hc.coefficient_rate h n) (hc.coefficient_small h)).clm_apply
    (h₁.add h₂)
  rw [zero_add] at h₃
  exact h₃.congr ((hc.residual_formula h hf u).mono fun _ he => he.symm)

/-- A family of exterior chords preserves the rate of the covariant
derivative of the coframe at the endpoint. -/
theorem Chord.advance_transported (hc : Chord S P Q) (h : Geometry g Γ)
    (hf : Transported S g Γ P F) : Transported S g Γ Q (advance h P Q F) := by
  let L : ConnectionPath →L[ℝ] SpatialEnd := ContinuousMap.evalCLM ℝ (1:RayTime)
  refine ⟨(hc.family_smooth h hf).mono (fun x hx => L.contDiff.contDiffAt.comp x hx),
    fun n => (hc.family_rate h hf n).map L,hc.advance_metric h hf,?_⟩
  intro n
  apply estimate_of_basis
  intro i
  apply ((hc.residual_rate h hf (ev i) n).map L).congr
  filter_upwards [hc.first.smooth,hc.second.smooth,hc.family_smooth h hf]
    with x h₁ h₂ h₃ using residual_final h h₁ h₂ h₃ _

end StationaryEnds.Completion.Frame
