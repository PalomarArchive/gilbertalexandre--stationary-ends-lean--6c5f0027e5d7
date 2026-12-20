module

public import StationaryEnds.Completion.CoupledDirichlet

/-!
# A nonlinear regression of the Dirichlet construction

The model with radial cubic source and small nonzero constant traces has
nonconstant solutions and genuinely nonzero right hand sides.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Example

noncomputable def cubic : System Unit Empty
  | .inl _ => fun U => cubeRad (U (.inl ()))
  | .inr i => nomatch i

theorem cubic_est (i : Unit ⊕ Empty) : Estimate level (output i) 2 (cubic i) := by
  rcases i with i|i
  · have h : Estimate (level : Unit ⊕ Empty → ℕ) 1 1 (fun U => U (.inl ())) :=
      (Estimate.input (level : Unit ⊕ Empty → ℕ) (.inl ())).lower (m := 1) (by simp [level])
    exact (((h.mul (h.mul h)).radial (c := 1) le_rfl).lower (show 0 ≤ (1:ℕ) by omega)).weaken
      (by norm_num)
  · exact nomatch i

end Example

theorem cubeRad_nonzero {u : Scalar} {c : ℝ} (hc : c ≠ 0)
    (h : SolvesDirichlet u (cubeRad u) (fun _ => c)) :
    ¬ EqOn (cubeRad u) (fun _ => 0) B := by
  intro he
  have h0 : SolvesDirichlet (fun _ => c) (cubeRad u) (fun _ => c) := by
    refine ⟨contDiffOn_const, continuousOn_const, fun x hx => ?_, fun _ _ => rfl⟩
    rw [he hx, lapl_eq_three]
    simp [dd_const]
  have hu : u 0 = c := h.unique h0 (mem_closedBall_self zero_le_one)
  have hf := he (mem_ball_self zero_lt_one)
  simp [cubeRad, radAvg, hu, hc] at hf

theorem cubeRad_nonconstant {u : Scalar} {c : ℝ} (hc : c ≠ 0)
    (h : SolvesDirichlet u (cubeRad u) (fun _ => c)) (d : ℝ) :
    ¬ EqOn u (fun _ => d) B := by
  intro he
  refine cubeRad_nonzero hc h fun x hx => ?_
  rw [← h.lapl_eq hx, lapl_eq_three]
  have hd (i : Fin 3) : dd i (dd i u) x = 0 := by
    rw [dd_eqOn isOpen_ball (dd_eqOn isOpen_ball he i) i hx, dd_const, dd_const]
  rw [hd,hd,hd]
  norm_num

/-- Nondegenerate regression of both the trace and the nonlinear forcing.
For all sufficiently small nonzero constant traces the cubic radial average
has a nonconstant analytic solution with nonzero source. -/
theorem cubeRad_dirichlet {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ c : ℝ, c ≠ 0 → |c| ≤ H →
      ∃ u : Scalar, SolvesDirichlet u (cubeRad u) (fun _ => c) ∧
        cjNorm μ 2 B u ≤ ENNReal.ofReal δ ∧ AnalyticOnNhd ℝ u (ball 0 (1/2)) ∧
        (∀ d, ¬ EqOn u (fun _ => d) B) ∧ ¬ EqOn (cubeRad u) (fun _ => 0) B ∧
        ∀ v, SolvesDirichlet v (cubeRad v) (fun _ => c) →
          cjNorm μ 2 B v ≤ ENNReal.ofReal δ → EqOn v u (closedBall 0 1) := by
  obtain ⟨δ,H,hδ,hH,h⟩ := coupled_dirichlet lo hi Example.cubic_est
  refine ⟨δ,H,hδ,hH, fun c hc hc' => ?_⟩
  obtain ⟨U,hu,he,ha,huq⟩ := h (fun _ _ => c)
    (fun _ => by rw [traceNorm_const]; exact ENNReal.ofReal_le_ofReal hc')
  let u := U (.inl ())
  have h1 : SolvesDirichlet u (cubeRad u) (fun _ => c) := he.1 ()
  refine ⟨u,h1,(hu (.inl ())).size,ha (.inl ()),cubeRad_nonconstant hc h1,
    cubeRad_nonzero hc h1, fun v hv hb => ?_⟩
  let V : Fields (Unit ⊕ Empty) := fun _ => v
  have hv' : InBall (.finite lo hi) level δ V := by
    rintro (_|i)
    · refine ⟨hδ.le, ?_, hb⟩
      simpa only [V, Scale.order, level, Nat.cast_ofNat] using hv.regular
    · exact nomatch i
  have he' : Equations Example.cubic (fun _ _ => c) V :=
    ⟨fun _ => hv, fun i => nomatch i⟩
  have heq : EqOn v u B := (huq V hv' he').1 (.inl ())
  intro x hx
  rcases (mem_closedBall_zero_iff.1 hx).eq_or_lt with h|h
  · have hs := mem_sphere_zero_iff_norm.2 h
    exact (hv.trace hs).trans (h1.trace hs).symm
  exact heq (mem_ball_zero_iff.2 h)

end StationaryEnds.Completion.Coupled
