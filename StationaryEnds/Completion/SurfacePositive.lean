module

public import StationaryEnds.Completion.SurfaceCutoff
public import StationaryEnds.Completion.SurfaceRadial

/-!
# A nonnegative residual kernel on the regular surface

A decreasing flux dominates the curvature error from replacing intrinsic
distance with chord length. The resulting kernel is nonnegative and has
a uniform positive lower bound in a neighborhood of the diagonal.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {B C : ℝ} {x y : E3}

theorem defect_formula (N : E3 → E3) (B : ℝ) (hxy : x ≠ y) :
    defect N (adjust B) 0 x y =
      cap B (Surface.chord x y) * (H N x * (height N x y / Surface.chord x y) -
        2 * (height N x y / Surface.chord x y)^2) -
      2 * deriv (cap B) (Surface.chord x y) * (1 - Surface.chord x y * (height N x y / Surface.chord x y)^2) := by
  have h := chord_pos hxy
  rw [cap_adjust_deriv,cap_adjust,defect,add_zero]
  field_simp
  ring

theorem cap_lower {t a m : ℝ} (hc : 1 ≤ C) (ht : 0 < t) (ha : |a| ≤ C) (hm : |m| ≤ C) :
    cap (16*C^2) t ≤ cap (16*C^2) t * (m*a-2*a^2) -
      2 * deriv (cap (16*C^2)) t * (1-t*a^2) := by
  let B := 16*C^2
  have hc' : 0 < C := one_pos.trans_le hc
  have hb : 0 < B := by unfold B; positivity
  have hd := cap_deriv hb ht.le
  have hp := cap_nonneg B t
  change cap B t ≤ cap B t * (m*a-2*a^2) - 2 * deriv (cap B) t * (1-t*a^2)
  by_cases he : 2 < 4*B*t
  · rw [cap_vanish he,cap_zero he.le]
    ring_nf
    exact le_rfl
  have hA : a^2 ≤ C^2 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hw : 1/2 ≤ 1-t*a^2 := by
    unfold B at he
    nlinarith [mul_le_mul_of_nonneg_left hA ht.le]
  have hh : 2 * deriv (cap B) t * (1-t*a^2) ≤ -B * cap B t := by
    calc
      _ ≤ 2 * (-B * cap B t) * (1-t*a^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by linarith)
      _ ≤ 2 * (-B * cap B t) * (1/2) :=
        mul_le_mul_of_nonpos_left hw (by nlinarith [mul_nonneg hb.le hp])
      _ = _ := by ring
  have hm' := neg_le_abs (m*a)
  have hn : |m*a| ≤ C^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hm ha (abs_nonneg _) hc'.le
  have hk : 1 ≤ (m*a-2*a^2) + B := by unfold B; nlinarith
  have hi := mul_le_mul_of_nonneg_left hk hp
  linarith only [hi,hh]

def coefficient (C : ℝ) := 16*C^2
def kernel (N : E3 → E3) (C : ℝ) := defect N (adjust (coefficient C))

theorem Bounded.positive (G : Bounded S N C) (hx : x ∈ S) (hy : y ∈ S) :
    cap (coefficient C) (Surface.chord x y) ≤ kernel N C 0 x y := by
  by_cases he : x = y
  · subst y
    simp only [kernel,defect,Surface.chord,height,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      inner_zero_right,zero_div,mul_zero,sub_zero,(adjust_deriv _ _).deriv,correction,
      ite_true,cap_one (by simp : 4 * coefficient C * 0 ≤ 1)]
    unfold coefficient
    nlinarith [G.large]
  have h : |height N x y / Surface.chord x y| ≤ C := by
    rw [abs_div,abs_of_pos (chord_pos he),div_le_iff₀ (chord_pos he)]
    exact G.chord x hx y hy
  rw [kernel,defect_formula N _ he]
  exact cap_lower G.large (chord_pos he) h (G.mean x hx)

theorem Bounded.kernel_nonneg (G : Bounded S N C) (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ kernel N C 0 x y := (cap_nonneg _ _).trans (G.positive hx hy)

theorem Bounded.kernel_minor (G : Bounded S N C) :
    ∃ r > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r → 1/2 ≤ kernel N C 0 x y := by
  have hs : Continuous (fun s : ℝ => cap (coefficient C) (s^2)) :=
    (cap_smooth _).continuous.comp (continuous_id.pow 2)
  have h0 : (1:ℝ)/2 < cap (coefficient C) ((0:ℝ)^2) := by
    rw [cap_one (by simp)]
    norm_num
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hs.continuousAt.eventually (lt_mem_nhds h0))
  exact ⟨r,hr,fun x hx y hy hxy => (le_of_lt (h (y := ‖x-y‖) (by simpa using hxy))).trans
    (G.positive hx hy)⟩

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
