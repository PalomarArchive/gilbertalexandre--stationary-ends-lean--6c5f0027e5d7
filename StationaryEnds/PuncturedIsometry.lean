module

public import StationaryEnds.ConformalDifferentiability
public import StationaryEnds.VacuumEnd.KelvinTransition

/-!
# Orbit isometries in smooth completed charts

An isometry need only satisfy the metric identity in one direction.
The inverse identity follows by the chain rule. The punctured conformal
comparison then gives smoothness of both maps and positive extensions
of their metric multipliers.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

/-- The completion hypotheses in coordinates for an orthonormal frame. -/
structure Completed (q qi : Coefficients) (Ω : Coord → ℝ) : Prop where
  smooth : SmoothMetric q qi
  frame : q 0 = 1
  regular : ContDiffAt ℝ 2 Ω 0
  positive : ∀ᶠ x in 𝓝[≠] 0, 0 < Ω x
  vertex : Ω 0 = 0
  gradient : ∀ i, pd i Ω 0 = 0
  hessian : ∀ i j, pd i (pd j Ω) 0 = 2 * (1 : Mat) i j

def physical (q : Coefficients) (Ω : Coord → ℝ) : Coefficients :=
  confMetric (fun x => (Ω x ^ 2)⁻¹) q

/-- Both maps are extended at the vertex by zero. All differentiability and
metric conditions are imposed exclusively on punctured neighbourhoods. -/
structure OrbitIsometry (γ γ' : Coefficients) (F G : Coord → Coord) : Prop where
  vertex : F 0 = 0
  inverse_vertex : G 0 = 0
  tends : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0)
  returns : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0)
  left : G ∘ F =ᶠ[𝓝[≠] 0] id
  right : F ∘ G =ᶠ[𝓝[≠] 0] id
  regular : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 4 F x
  inverse_regular : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 4 G x
  metric : pullMetric F γ' =ᶠ[𝓝[≠] 0] γ

theorem fill_eq {Y : Type*} {f g : Coord → Y} (he : f =ᶠ[𝓝[≠] 0] g) (h0 : f 0 = g 0) :
    f =ᶠ[𝓝 0] g := by
  filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
  by_cases h : x = 0
  · exact h ▸ h0
  exact hx h

variable {γ γ' q qi q' qi' : Coefficients} {Ω Ω' : Coord → ℝ} {F G : Coord → Coord}

theorem pull_id_near (q : Coefficients) {x : Coord} (he : F =ᶠ[𝓝 x] id) :
    pullMetric F q x = q x := by
  have hd : DifferentiableAt ℝ F x := differentiableAt_id.congr_of_eventuallyEq he
  have hj : jacMat F x = 1 := by
    ext i j
    rw [jacMat_apply_eq hd, he.fderiv_eq, fderiv_id]
    simp [Pi.single_apply, Matrix.one_apply]
  rw [pullMetric, hj, he.eq_of_nhds, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

namespace OrbitIsometry

theorem inverse (h : OrbitIsometry γ γ' F G) : OrbitIsometry γ' γ G F := by
  refine ⟨h.inverse_vertex, h.vertex, h.returns, h.tends, h.right, h.left,
    h.inverse_regular, h.regular, ?_⟩
  filter_upwards [h.returns.eventually h.metric, h.returns.eventually h.regular,
    h.inverse_regular, punctured_local_eq h.right] with x hp hf hg he
  have hi := pull_id_near γ' he
  rw [pullMetric_comp γ' (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)), pullMetric, hp] at hi
  exact hi

theorem full_left (h : OrbitIsometry γ γ' F G) : G ∘ F =ᶠ[𝓝 0] id :=
  fill_eq h.left (by simp [h.vertex, h.inverse_vertex])

theorem full_right (h : OrbitIsometry γ γ' F G) : F ∘ G =ᶠ[𝓝 0] id := h.inverse.full_left

variable (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G)
    (a : Completed q qi Ω) (b : Completed q' qi' Ω')

include h a b

theorem transition : Transition q qi q' qi' F (fun x => (Ω' (F x) / Ω x) ^ 2) := by
  refine ⟨a.smooth, a.frame, b.smooth, b.frame, h.vertex, h.tends, h.regular, ?_, ?_⟩
  · filter_upwards [a.positive, h.tends.eventually b.positive] with x hx hy
    exact sq_pos_of_pos (div_pos hy hx)
  · filter_upwards [h.metric, h.tends.eventually b.positive] with x hp hy
    rw [pullMetric, physical, physical, confMetric, confMetric, Matrix.mul_smul,
      Matrix.smul_mul] at hp
    rw [pullMetric, confMetric, div_pow, div_eq_mul_inv, ← smul_smul, ← hp,
      smul_inv_smul₀ (pow_ne_zero _ hy.ne')]

theorem bounded : Bounded (fun x => (Ω' (F x) / Ω x) ^ 2) := by
  obtain ⟨K, hk, hb⟩ := (h.inverse.transition b a).reciprocal
  refine ⟨K, hk, ?_⟩
  filter_upwards [h.tends.eventually hb, h.left] with x hx hl
  change G (F x) = x at hl
  have he := hx.1
  rw [hl, ← inv_pow, inv_div] at he
  exact he

theorem smooth :
    ContDiffAt ℝ ∞ F 0 ∧ ∃ r > 0, ContDiffAt ℝ ∞
      (Function.update (fun x => (Ω' (F x) / Ω x) ^ 2) 0 r) 0 :=
  (h.transition a b).smooth (h.bounded a b)

end OrbitIsometry

end

end StationaryEnds.Comparison
