module

public import StationaryEnds.Completion.HolderSpaces
public import Mathlib.Data.Set.Finite.List

/-!
# Hölder norms on a compact subset of a smooth chart

Smoothness on a neighborhood bounds every componentwise Hölder norm
on the compact set. All norms use ambient derivatives, including on
the boundary of a closed ball.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

variable {μ : ℝ} {S U : Set R3} {f : R3 → ℝ}

theorem c0N_of_lipschitz {L : NNReal} {M : ℝ}
    (hL : LipschitzOnWith L f S) (hM : 0 ≤ M) (hb : ∀ x ∈ S, |f x| ≤ M)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) : c0N μ S f ≤ ENNReal.ofReal ((L:ℝ)+3*M) := by
  have hh : HolderOn μ (L+2*M) S f := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      rw [sub_self,abs_zero]
      positivity
    rcases le_total (dist x y) 1 with hd | hd
    · have he := hL.dist_le_mul x hx y hy
      rw [Real.dist_eq] at he
      apply he.trans
      exact mul_le_mul (le_add_of_nonneg_right (by positivity))
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd hμ1)
        dist_nonneg (by positivity)
    have he := (abs_sub _ _).trans (add_le_add (hb x hx) (hb y hy))
    rw [← two_mul] at he
    refine he.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ (L:ℝ))).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd hμ)
  rw [show (L:ℝ)+3*M = M + (L+2*M) by ring,ENNReal.ofReal_add hM (by positivity)]
  exact add_le_add (supN_le_ofReal hb) (holN_le_of_holder hh)

theorem c0N_finite_on_compact (hS : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) : c0N μ S f < ⊤ := by
  have hl : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨L,V,hV,h⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hS
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (f := f) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  have hb (x : R3) (hx : x ∈ S) : |f x| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (le_abs_self C)
  exact (c0N_of_lipschitz hL (abs_nonneg C) hb hμ hμ1).trans_lt ENNReal.ofReal_lt_top

theorem cjNorm_finite_on_compact (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) :
    cjNorm μ j S f < ⊤ := by
  classical
  let A := List.finite_length_le (Fin 3) j
  have hA : A.toFinset.Nonempty := ⟨[],A.mem_toFinset.mpr (by simp)⟩
  obtain ⟨l,_,hl⟩ := A.toFinset.exists_max_image (fun l => c0N μ S (ddl l f)) hA
  refine lt_of_le_of_lt (cjNorm_le (fun l' h => hl l' (A.mem_toFinset.mpr h)))
    (c0N_finite_on_compact hS ?_ hμ hμ1)
  exact fun x hx => ((contDiffOn_ddl hU hf l).contDiffAt (hU.mem_nhds (hSU hx))).of_le
    (by simp)

theorem analytic_cjNorm_closedBall {x : R3} {r R : ℝ} (hf : AnalyticOnNhd ℝ f (ball x R))
    (hr : r < R) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) :
    cjNorm μ j (closedBall x r) f < ⊤ :=
  cjNorm_finite_on_compact (isCompact_closedBall _ _) isOpen_ball
    (closedBall_subset_ball hr) hf.contDiffOn_of_completeSpace hμ hμ1 j

end StationaryEnds.Completion
