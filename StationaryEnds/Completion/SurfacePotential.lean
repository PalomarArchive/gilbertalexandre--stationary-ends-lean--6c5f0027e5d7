module

public import StationaryEnds.Completion.SurfaceQuotients

/-!
# The single-layer logarithmic potential

Translating both arguments tangentially cancels the singular first
derivative. The resulting kernel is tame, so integration by parts
reduces the second derivative estimate to the first.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C r d : ℝ} {V : ℝ → ℝ} {x y v : E3}

theorem log_bound (hr : 0 ≤ r) (hd : 0 < d) (h : r^2 ≤ d) :
    |Real.log d| * r ≤ 2 * (d+1) := by
  have hn := Real.sqrt_pos.mpr hd
  have hl : |Real.log (√d)| ≤ √d + (√d)⁻¹ := by
    rw [abs_le]
    have h₁ := Real.log_le_sub_one_of_pos hn
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at h₂
    constructor <;> linarith [inv_pos.mpr hn]
  have hu : r ≤ √d := Real.le_sqrt_of_sq_le h
  rw [Real.log_sqrt hd.le,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hl
  calc
    _ ≤ (2 * (√d + (√d)⁻¹)) * √d := mul_le_mul (by linarith) hu hr (by positivity)
    _ = 2 * (d+1) := by rw [mul_assoc,add_mul,← sq,Real.sq_sqrt hd.le,inv_mul_cancel₀ hn.ne']

def potential (V : ℝ → ℝ) (t : ℝ) (x y : E3) := profile V t (chord x y)

theorem potential_smooth (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 < t) (y : E3) :
    ContDiff ℝ ∞ (fun x => potential V t x y) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (profile_smooth hV (add_pos_of_nonneg_of_pos (chord_nn x y) ht)).comp
    (f := fun z => chord z y) x (chord_smooth y).contDiffAt

theorem potential_swap (V : ℝ → ℝ) (t : ℝ) (x y : E3) :
    potential V t x y = potential V t y x := by
  rw [potential,potential,chord_swap]

theorem potential_deriv (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 < t) (x y v : E3) :
    fderiv ℝ (fun z => potential V t z y) x v =
      ((chord x y+t)⁻¹+2*deriv V (chord x y)) * ⟪x-y,v⟫ := by
  have h := add_pos_of_nonneg_of_pos (chord_nn x y) ht
  unfold potential
  rw [(radial_deriv (profile_deriv hV h).differentiableAt).fderiv,(profile_deriv hV h).deriv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

set_option maxHeartbeats 500000 in
theorem potential_mild (G : Bounded S N C) (hV : ContDiff ℝ ∞ V) :
    Mild S N (potential V) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C^2)).exists_bound_of_continuousOn
    (f := V) hV.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C^2)).exists_bound_of_continuousOn
    (f := deriv V) (deriv_smooth hV).continuous.continuousOn
  have hc : 0 < C := one_pos.trans_le G.large
  have mem (x : E3) (hx : x ∈ S) (y : E3) (hy : y ∈ S) : chord x y ∈ Icc 0 (C^2) :=
    ⟨chord_nn x y,pow_le_pow_left₀ (norm_nonneg _) (G.diameter _ hx _ hy) 2⟩
  refine ⟨⟨?_,1+2*|B| * C^2,by positivity,?_⟩,C^2+2+|A| * C,by positivity,?_⟩
  · intro t ht x hx y hy hd
    have hsub : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (t,x,y) := by fun_prop
    have hd' := hsub.norm_sq ℝ
    exact ((((hd'.add contDiffAt_fst).log hd.ne').div_const 2).add
      ((hV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hd'))
  · intro t ht x hx y hy v hv _
    have hp := add_pos_of_nonneg_of_pos (chord_nn x y) ht.1
    have hd : |deriv V (chord x y)| ≤ |B| :=
      (hB _ (mem x hx y hy)).trans (le_abs_self _)
    have hi := (abs_real_inner_le_norm (x-y) v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)
    rw [potential_deriv hV ht.1,abs_mul,mul_assoc]
    calc
      _ ≤ ((chord x y+t)⁻¹ + 2*|B|)*chord x y := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · refine (abs_add_le _ _).trans ?_
          rw [abs_inv,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num))
        · rw [chord,sq]
          exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add ((inv_mul_le_iff₀ hp).mpr (by linarith [ht.1]))
          (mul_le_mul_of_nonneg_left (mem x hx y hy).2 (by positivity))
  · intro t ht x hx y hy
    by_cases he : x = y
    · subst y
      rw [sub_self,norm_zero,mul_zero]
      positivity
    have hl := log_bound (norm_nonneg (x-y)) (add_pos_of_pos_of_nonneg (chord_pos he) ht.1)
      (le_add_of_nonneg_right ht.1)
    have hn : |V (chord x y)| ≤ |A| := (hA _ (mem x hx y hy)).trans (le_abs_self _)
    rw [potential,profile]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (by linarith [ht.2,(mem x hx y hy).2])
      (mul_le_mul hn (G.diameter _ hx _ hy) (norm_nonneg _) (abs_nonneg _))

def moved (N : E3 → E3) (V : ℝ → ℝ) (i : Fin 3) (t : ℝ) (x y : E3) :=
  -(1 + 2 * (chord x y+t) * deriv V (chord x y)) *
    (⟪ev i,N x⟫ * (height N x y / (chord x y + t)) +
      ⟪ev i,N y⟫ * (height N y x / (chord y x + t)))

theorem moved_tame (G : Bounded S N C) (hV : ContDiff ℝ ∞ V) (i : Fin 3) :
    Tame S N (moved N V i) := by
  have hx : Tame S N (fun _ x _ => ⟪ev i,N x⟫) := by
    apply G.tame
    intro t ht x hx y hy
    exact contDiffAt_const.inner ℝ (((G.smooth hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
      (f := fun p : ℝ × E3 × E3 => p.2.1) _ (by fun_prop))
  have hy : Tame S N (fun _ _ y => ⟪ev i,N y⟫) := by
    apply G.tame
    intro t ht x hx y hy
    exact contDiffAt_const.inner ℝ (((G.smooth hy).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
      (f := fun p : ℝ × E3 × E3 => p.2.2) _ (by fun_prop))
  unfold moved
  refine Tame.mul (G.tame ?_) ((hx.mul (height_tame G)).add (hy.mul (height_tame_swap G)))
  intro t ht x hx y hy
  have hsub : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (t,x,y) := by fun_prop
  have hd := hsub.norm_sq ℝ
  have hu := ((deriv_smooth hV).of_le (by simp :
    (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hd
  exact (contDiffAt_const.add ((contDiffAt_const.mul (hd.add contDiffAt_fst)).mul hu)).neg

theorem potential_move (N : E3 → E3) (hV : ContDiff ℝ ∞ V) (i : Fin 3) {t : ℝ}
    (ht : 0 < t) (x y : E3) :
    D N i (fun z => potential V t z y) x + D N i (fun z => potential V t x z) y =
      moved N V i t x y := by
  have he : (fun z => potential V t x z) = fun z => potential V t z x :=
    funext (potential_swap V t x)
  have hp := add_pos_of_nonneg_of_pos (chord_nn x y) ht
  rw [he,D,D,potential_deriv hV ht,potential_deriv hV ht,moved,chord_swap y x,
    height,height,project,project,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,← neg_sub x y,inner_neg_left,
    inner_neg_left,inner_neg_right,real_inner_comm (x-y) (N x),real_inner_comm (x-y) (N y)]
  field_simp
  ring

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
