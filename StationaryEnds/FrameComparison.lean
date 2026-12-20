module

public import StationaryEnds.IntrinsicFrame
public import StationaryEnds.PhysicalClassification

/-!
# Smooth conformal comparison in arbitrary completion coordinates

At either point the compact metric may be any positive definite form.
The transition identifies those forms by its actual Jacobian, and the
conformal multiplier is one independently of the auxiliary frames.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM Punctured
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {q qi q' qi' : Coefficients} {Ω Ω' : Coord → ℝ} {F G : Coord → Coord}

/-- Smooth completed metric and C² defining function without a prescribed
normalization of the coordinate basis at the extra point. -/
structure SmoothChart (q qi : Coefficients) (Ω : Coord → ℝ) : Prop where
  metric : SmoothMetric q qi
  positive : (q 0).PosDef
  regular : ContDiffAt ℝ 2 Ω 0
  punctured : ∀ᶠ x in puncture, 0 < Ω x
  vertex : Ω 0 = 0
  gradient : ∀ i, pd i Ω 0 = 0
  hessian : ∀ i j, pd i (pd j Ω) 0 = 2 * q 0 i j

def framedInv (O : Mat) (qi : Coefficients) (x : Coord) :=
  O⁻¹ * qi (orientSpace O x) * O⁻¹ᵀ

theorem SmoothChart.framed (c : SmoothChart q qi Ω) (e : Frame (q 0)) :
    Completed (pullMetric (orientSpace e.basis) q) (framedInv e.basis qi)
      (Ω ∘ orientSpace e.basis) := by
  have h : ContDiffAt ℝ ∞ (orientSpace e.basis) 0 := (orient_smooth _ _).contDiffAt
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, e.tends.eventually c.punctured,
    by rw [Function.comp_apply, orient_zero, c.vertex], ?_, frame_hessian c.regular c.hessian e⟩
  · intro i j
    simp only [pullMetric, orient_jac, Matrix.mul_apply]
    refine ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => contDiffAt_const.mul
      (ContDiffAt.comp (f := orientSpace e.basis) (g := fun x => q x b a) 0 ?_ h)).mul
        contDiffAt_const
    rw [orient_zero]
    exact c.metric.smooth b a
  · intro i j
    simp only [framedInv, Matrix.mul_apply]
    refine ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ => contDiffAt_const.mul
      (ContDiffAt.comp (f := orientSpace e.basis) (g := fun x => qi x b a) 0 ?_ h)).mul
        contDiffAt_const
    rw [orient_zero]
    exact c.metric.smoothInv b a
  · filter_upwards [(orient_tends e.basis).eventually c.metric.inv] with x hx
    simp only [pullMetric, framedInv, orient_jac, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e.basis e.basis⁻¹, Matrix.mul_nonsing_inv _ e.unit, Matrix.one_mul,
      ← Matrix.mul_assoc (q _), hx, Matrix.one_mul, ← Matrix.transpose_mul,
      nonsing_inv_mul _ e.unit, Matrix.transpose_one]
  · filter_upwards [(orient_tends e.basis).eventually c.metric.symm] with x hx
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hx, Matrix.mul_assoc]
  · rw [pullMetric, orient_zero, orient_jac, e.isometry]
  · exact (show ContDiffAt ℝ 2 Ω (orientSpace e.basis 0) by rw [orient_zero]; exact c.regular).comp
      0 (orient_smooth _ _).contDiffAt
  · intro i
    simp [frame_pd (c.regular.differentiableAt (by norm_num)), c.gradient]

theorem frame_map (e : Frame (q 0)) (Ω : Coord → ℝ) :
    OrbitIsometry (physical (pullMetric (orientSpace e.basis) q) (Ω ∘ orientSpace e.basis))
      (physical q Ω) (orientSpace e.basis) (orientSpace e.basis⁻¹) := by
  refine ⟨orient_zero _, orient_zero _, e.tends, e.returns, Eventually.of_forall e.left,
    Eventually.of_forall e.right, Eventually.of_forall fun x => (orient_smooth _ x).contDiffAt,
    Eventually.of_forall fun x => (orient_smooth _ x).contDiffAt, ?_⟩
  exact Eventually.of_forall fun x => by
    simp only [physical, pullMetric, confMetric, Matrix.mul_smul, Matrix.smul_mul,
      Function.comp_apply]

theorem OrbitIsometry.compose {r : Coefficients} {F' G' : Coord → Coord}
    (a : OrbitIsometry q q' F G) (b : OrbitIsometry q' r F' G') :
    OrbitIsometry q r (F' ∘ F) (G ∘ G') := by
  refine ⟨by simp [a.vertex, b.vertex], by simp [b.inverse_vertex, a.inverse_vertex],
    b.tends.comp a.tends, a.returns.comp b.returns, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [a.left, a.tends.eventually b.left] with x hx hy
    exact (congrArg G hy).trans hx
  · filter_upwards [b.right, b.returns.eventually a.right] with x hx hy
    exact (congrArg F' hy).trans hx
  · filter_upwards [a.regular, a.tends.eventually b.regular] with x hx hy
    exact hy.comp x hx
  · filter_upwards [b.inverse_regular, b.returns.eventually a.inverse_regular] with x hx hy
    exact hy.comp x hx
  · filter_upwards [a.regular, a.tends.eventually b.regular, a.metric,
      a.tends.eventually b.metric] with x hx hy he hf
    rw [compose_metric r (hy.differentiableAt (by norm_num))
      (hx.differentiableAt (by norm_num)), ← he, pullMetric, hf]
    rfl

structure SmoothExtension (q : Coefficients) (Ω : Coord → ℝ) (q' : Coefficients) (Ω' : Coord → ℝ)
    (F : Coord → Coord) (κ : Coord → ℝ) : Prop where
  regular : ContDiffAt ℝ ∞ F 0
  scale : ContDiffAt ℝ ∞ κ 0
  vertex : F 0 = 0
  value : κ 0 = 0
  frame : (jacMat F 0)ᵀ * q' 0 * jacMat F 0 = q 0
  factors : (fun x => Ω' (F x)) =ᶠ[𝓝 0] fun x => Real.exp (κ x) * Ω x
  pull : pullMetric F q' =ᶠ[𝓝 0] confMetric (fun x => Real.exp (2 * κ x)) q

theorem OrbitIsometry.extend_factor (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G)
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω')
    {κ : Coord → ℝ} (hf : ContDiffAt ℝ ∞ F 0) (hk : ContDiffAt ℝ ∞ κ 0) (hz : κ 0 = 0)
    (he : (fun x => Ω' (F x)) =ᶠ[𝓝 0] fun x => Real.exp (κ x) * Ω x) :
    SmoothExtension q Ω q' Ω' F κ := by
  have hp : pullMetric F q' =ᶠ[puncture] confMetric (fun x => Real.exp (2 * κ x)) q := by
    filter_upwards [h.metric, he.filter_mono nhdsWithin_le_nhds, a.punctured,
      h.tends.eventually b.punctured] with x hm hκ hx hy
    have hc : (Ω' (F x)^2)⁻¹ • pullMetric F q' x = (Ω x ^ 2)⁻¹ • q x := by
      simpa only [physical, confMetric, pullMetric, Matrix.mul_smul, Matrix.smul_mul] using hm
    rw [← smul_inv_smul₀ (pow_ne_zero 2 hy.ne') (pullMetric F q' x), hc, smul_smul, hκ,
      mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx.ne'), mul_one, confMetric,
      two_mul, Real.exp_add, sq]
  have hu : pullMetric F q' =ᶠ[𝓝 0] confMetric (fun x => Real.exp (2 * κ x)) q := by
    refine fill_eq hp ?_
    ext i j
    have ha := pull_continuous b.metric (hf.of_le (by simp)) h.vertex i j
    have hb : ContinuousAt
        (fun x => confMetric (fun y => Real.exp (2 * κ y)) q x i j) 0 :=
      ((continuousAt_const.mul hk.continuousAt).rexp).mul (a.metric.smooth i j).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left nhdsWithin_le_nhds)
      (hb.tendsto.mono_left nhdsWithin_le_nhds) (hp.mono fun _ hv => congrArg
        (fun g : Mat => g i j) hv)
  refine ⟨hf, hk, h.vertex, hz, ?_, he, hu⟩
  simpa only [pullMetric, h.vertex, confMetric, hz, mul_zero, Real.exp_zero, one_smul] using
    hu.eq_of_nhds

theorem OrbitIsometry.smooth_extension (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G)
    (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω') :
    ∃ κ, SmoothExtension q Ω q' Ω' F κ := by
  let e := Frame.ofPositive a.positive
  let f := Frame.ofPositive b.positive
  let S := orientSpace f.basis⁻¹ ∘ F ∘ orientSpace e.basis
  have hu := ((frame_map e Ω).compose h).compose (frame_map f Ω').inverse
  obtain ⟨κ, hk⟩ := hu.extension (a.framed e) (b.framed f)
  have hr : ContDiffAt ℝ ∞ S 0 := hk.regular
  have hs : orientSpace f.basis ∘ S ∘ orientSpace e.basis⁻¹ = F := by
    funext x
    simp only [S, Function.comp_apply, e.right, f.right]
  refine ⟨κ ∘ orientSpace e.basis⁻¹, h.extend_factor a b ?_ ?_ ?_ ?_⟩
  · rw [← hs]
    exact (orient_smooth _ _).contDiffAt.comp _
      (ContDiffAt.comp _ (by rw [orient_zero]; exact hr) (orient_smooth _ _).contDiffAt)
  · exact ContDiffAt.comp _ (by rw [orient_zero]; exact hk.scale) (orient_smooth _ _).contDiffAt
  · rw [Function.comp_apply, orient_zero, hk.value]
  · filter_upwards [(orient_tends e.basis⁻¹).eventually hk.factors] with x hx
    simp only [Function.comp_apply, e.right, f.right] at hx
    exact hx

/-- Lemma 12 in arbitrary completion coordinates. Both directions are
smooth at infinity and each metric multiplier is one there. -/
theorem comparison (a : SmoothChart q qi Ω) (b : SmoothChart q' qi' Ω')
    (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G) :
    ∃ κ κ', SmoothExtension q Ω q' Ω' F κ ∧ SmoothExtension q' Ω' q Ω G κ' ∧
      G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id := by
  obtain ⟨κ, hκ⟩ := h.smooth_extension a b
  obtain ⟨κ', hκ'⟩ := h.inverse.smooth_extension b a
  exact ⟨κ, κ', hκ, hκ', h.full_left, h.full_right⟩

theorem chart_smooth {g : Coefficients} (c : ChartAt Ω g) :
    SmoothChart g (Eikonal.inverse g) Ω := by
  have h := c.localData c.an
  exact ⟨⟨fun i j => (c.metric i j).contDiffAt, fun i j => (h.inv i j).contDiffAt,
    h.valid.inv, c.symm⟩, c.positive, c.an.contDiffAt, c.pos, c.value, c.grad, c.second⟩

open SectionChange Marked

/-- The full spacetime map in the two chosen frames and back gives
exactly the same projection, including its value at the added point. -/
theorem pointed_frames {Q Q' : Mat} (e : Frame Q) (f : Frame Q') (Φ : Transform) :
    orientSpace f.basis ∘
      pointed (rise (orientSpace f.basis⁻¹) ∘ Φ ∘ rise (orientSpace e.basis)) ∘
      orientSpace e.basis⁻¹ = pointed Φ := by
  funext x
  by_cases hx : x = 0
  · simp [hx, orient_zero, pointed_zero]
  have h : orientSpace e.basis⁻¹ x ≠ 0 := by
    intro he
    exact hx ((e.right x).symm.trans ((congrArg (orientSpace e.basis) he).trans (orient_zero _)))
  simp only [Function.comp_apply, pointed, Function.update_of_ne h, Function.update_of_ne hx,
    project3, rise_slice, spat_rise, e.right, f.right]

variable {A B : PhysicalEnd} {Φ Ψ : Transform}

theorem physical_orbit (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    OrbitIsometry (physical A.h A.Ω) (physical B.h B.Ω) (pointed Φ) (pointed Ψ) := by
  let e := Frame.ofPositive A.chart.positive
  let f := Frame.ofPositive B.chart.positive
  have h := (A.frame_link e).compose (T.compose ((B.frame_link f).reverse inner_stable inner_stable))
  have hu := (frame_map e A.Ω).inverse.compose (h.orbit.compose (frame_map f B.Ω))
  have hs : OrbitIsometry (physical A.h A.Ω) (physical B.h B.Ω)
      (orientSpace f.basis ∘
        pointed (rise (orientSpace f.basis⁻¹) ∘ Φ ∘ rise (orientSpace e.basis)) ∘
        orientSpace e.basis⁻¹)
      (orientSpace e.basis ∘
        pointed (rise (orientSpace e.basis⁻¹) ∘ Ψ ∘ rise (orientSpace f.basis)) ∘
        orientSpace f.basis⁻¹) := hu
  rwa [pointed_frames, pointed_frames] at hs

/-- A time-field preserving isometry on the original spacetime tails
extends conformally on the quotient, with both multiplier values fixed. -/
theorem physical_comparison (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    ∃ κ κ', SmoothExtension A.h A.Ω B.h B.Ω (pointed Φ) κ ∧
      SmoothExtension B.h B.Ω A.h A.Ω (pointed Ψ) κ' ∧
      pointed Ψ ∘ pointed Φ =ᶠ[𝓝 0] id ∧ pointed Φ ∘ pointed Ψ =ᶠ[𝓝 0] id :=
  comparison (chart_smooth A.chart) (chart_smooth B.chart) (physical_orbit T)

end

end StationaryEnds.Comparison
