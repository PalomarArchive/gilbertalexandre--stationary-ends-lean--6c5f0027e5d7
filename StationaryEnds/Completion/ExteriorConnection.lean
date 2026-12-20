module

public import StationaryEnds.Completion.RadialGauss

/-!
# The Levi-Civita connection from the Cartesian metric

In a chart with γ − I of order −3/2 the inverse is uniformly bounded,
and the Koszul formula gives the connection with six derivatives and order
−5/2 from seven metric derivatives. The resulting coordinates therefore
meet the entry estimates in radial gauge.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

abbrev SpatialDual := E3 →L[ℝ] ℝ
abbrev SpatialEnd := E3 →L[ℝ] E3
abbrev SpatialTensor3 := E3 →L[ℝ] SpatialForm

noncomputable def raiseFlat : SpatialDual →L[ℝ] E3 :=
  (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inner_raiseFlat (ℓ : SpatialDual) (w : E3) : ⟪raiseFlat ℓ, w⟫ = ℓ w :=
  InnerProductSpace.toDual_symm_apply

noncomputable def spatialOperator : SpatialForm →L[ℝ] SpatialEnd :=
  raiseFlat.postcomp E3

theorem spatialOperator_flat : spatialOperator flatForm = 1 := by
  ext1 u
  exact (InnerProductSpace.toDual ℝ E3).symm_apply_apply u

theorem spatialOperator_inner (g : SpatialForm) (u v : E3) :
    ⟪spatialOperator g u, v⟫ = g u v := inner_raiseFlat (g u) v

/-- Lowered Christoffel symbols from the metric derivative. -/
noncomputable def koszulForm : SpatialTensor3 →L[ℝ] SpatialTensor3 :=
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 SpatialDual).toContinuousLinearEquiv.toContinuousLinearMap
  let M := (ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (1 / 2 : ℝ) • (1 + L - M.postcomp E3 ∘L L)

theorem koszulForm_apply (T : SpatialTensor3) (u v w : E3) :
    koszulForm T u v w = (1 / 2) * (T u v w + T v u w - T w u v) := rfl

/-- Raise the last index with the inverse metric. -/
noncomputable def raiseChristoffel : SpatialEnd →L[ℝ] SpatialTensor3 →L[ℝ] Acceleration :=
  ContinuousLinearMap.compL ℝ E3 SpatialForm SpatialEnd ∘L
    (ContinuousLinearMap.compL ℝ E3 SpatialDual E3 ∘L
      (ContinuousLinearMap.compL ℝ SpatialDual E3 E3).flip raiseFlat)

theorem raiseChristoffel_apply (A : SpatialEnd) (T : SpatialTensor3) (u v : E3) :
    raiseChristoffel A T u v = A (raiseFlat (T u v)) := rfl

noncomputable def exteriorConnection (γ : E3 → SpatialForm) (x : E3) : Acceleration :=
  raiseChristoffel (Ring.inverse (spatialOperator (γ x))) (koszulForm (fderiv ℝ γ x))

theorem exteriorConnection_formula (γ : E3 → SpatialForm) {x : E3}
    (hu : IsUnit (spatialOperator (γ x))) (u v w : E3) :
    2 * γ x (exteriorConnection γ x u v) w =
      fderiv ℝ γ x u v w + fderiv ℝ γ x v u w - fderiv ℝ γ x w u v := by
  let A := spatialOperator (γ x)
  have he (z : E3) : A (Ring.inverse A z) = z :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel A hu) z
  rw [← spatialOperator_inner, exteriorConnection, raiseChristoffel_apply, he, inner_raiseFlat,
    koszulForm_apply]
  ring

variable {γ : E3 → SpatialForm} {n : ℕ}

theorem metric_invertible (hg : Estimate cartesian n (-(3 / 2)) (fun x => γ x - flatForm)) :
    ∀ᶠ x in infinity, IsUnit (spatialOperator (γ x)) ∧
      ‖Ring.inverse (spatialOperator (γ x))‖ ≤ 2 := by
  have h := (hg.delta_map spatialOperator).tendsToZero (by norm_num)
  filter_upwards [h.eventually (closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))]
    with x hx
  have h' : ‖1 - spatialOperator (γ x)‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    simpa [mem_closedBall, spatialOperator_flat] using hx
  obtain ⟨hi, _, hb⟩ := linearized_inverse h'
  simpa using And.intro hi hb

theorem inverse_metric_estimate (hg : Estimate cartesian n (-(3 / 2)) (fun x => γ x - flatForm)) :
    Estimate cartesian n 0 (fun x => Ring.inverse (spatialOperator (γ x))) := by
  let : CompleteSpace SpatialEnd := FiniteDimensional.completeSpace ℝ SpatialEnd
  have he := metric_invertible hg
  exact ((hg.of_difference (by norm_num)).map spatialOperator).ring_inverse
    (he.mono fun _ hx => hx.1)
    ⟨2, by norm_num, he.mono fun _ hx => by simpa using hx.2⟩

theorem metric_derivative_estimate
    (hg : Estimate cartesian (n + 1) (-(3 / 2)) (fun x => γ x - flatForm)) :
    Estimate cartesian n (-(5 / 2)) (fderiv ℝ γ) := by
  have hd := hg.derivative
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num] at hd
  apply hd.congr
  filter_upwards [(hg.of_difference (by norm_num)).smooth] with x hx
  have he := ((hx.differentiableAt (by simp)).hasFDerivAt.sub
    (hasFDerivAt_const (𝕜 := ℝ) flatForm x)).fderiv
  rw [sub_zero] at he
  exact he

theorem exteriorConnection_estimate
    (hg : Estimate cartesian (n + 1) (-(3 / 2)) (fun x => γ x - flatForm)) :
    Estimate cartesian n (-(5 / 2)) (exteriorConnection γ) := by
  have h := (inverse_metric_estimate hg.lower).bilinear
    ((metric_derivative_estimate hg).map koszulForm) raiseChristoffel
  rw [zero_add] at h
  exact h

theorem exteriorConnection_compatible
    (hg : Estimate cartesian (n + 1) (-(3 / 2)) (fun x => γ x - flatForm))
    (hs : ∀ᶠ x in infinity, ∀ u v, γ x u v = γ x v u) :
    TailConnection γ (exteriorConnection γ) := by
  filter_upwards [metric_invertible hg, hs, (hg.of_difference (by norm_num)).smooth]
    with x hi hs' hx
  exact ⟨hx.differentiableAt (by simp), hs', exteriorConnection_formula γ hi.1⟩

/-- Cartesian hypotheses suffice for the two extra derivatives used in
straightening. Here Z may be a scalar or the full pair of potentials. -/
theorem cartesian_straightening {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : E3 → V}
    (hg : Estimate cartesian 7 (-(3 / 2)) (fun x => γ x - flatForm))
    (hs : ∀ᶠ x in infinity, ∀ u v, γ x u v = γ x v u)
    (hz : Estimate cartesian 7 (-1) Z) :
    ∃ w, Straightens 6 (exteriorConnection γ) w ∧
      Estimate cartesian 5 (-(3 / 2)) (fun x => fderiv ℝ (displaced w) x - 1) ∧
      Estimate cartesian 5 (-(3 / 2)) (fun x => pullForm γ (displaced w) x - flatForm) ∧
      (∀ᶠ x in infinity, ∀ v, pullForm γ (displaced w) x x v = ⟪x, v⟫) ∧
      Estimate cartesian 5 (-1) (fun x => Z (displaced w x)) := by
  obtain ⟨w, hw⟩ := smooth_straightening (n := 5)
    (exteriorConnection_estimate (n := 6) hg)
  obtain ⟨h₁, h₂⟩ := hw.transformed_geometry (n := 4) (hg.of_le (by decide))
    (exteriorConnection_compatible (n := 6) hg hs)
  exact ⟨w, hw, hw.jacobian, h₁, h₂, hw.compose (by decide) (by norm_num)
    (hz.of_le (by decide))⟩

end StationaryEnds.Completion
