module

public import StationaryEnds.Completion.PuncturedLocalization

/-!
# Punctured potential derivative bounds

A Lipschitz estimate controls the first derivatives. Along a coordinate
line of length r³ᐟ²/2, two applications of the mean-value theorem then
give |D²u| = O(r⁻³ᐟ²) using only the original third-derivative bound.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

variable {R : ℝ} {u : Scalar}

theorem first_gain (hR : 0 < R) (hu : Rough R u)
    (hΔ : Decay (-(1/2)) (lapl u)) :
    (∃ c : ℝ, Decay 1 (fun x => u x - c)) ∧ ∀ i, Decay 0 (dd i u) := by
  obtain ⟨r,L,hr,-,hL,h⟩ := lip_of_lapl_decay hR hu hΔ
  have hLip : LipschitzOnWith ⟨L,hL⟩ u (punct r) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by rw [Real.dist_eq]; exact h _ hx _ hy)
  obtain ⟨w,hw,he⟩ := hLip.extend_real
  constructor
  · refine ⟨w 0,L,hL,?_⟩
    filter_upwards [eventually_punct hr] with x hx
    rw [he hx, Real.rpow_one]
    have h0 := hw.dist_le_mul x 0
    rw [Real.dist_eq,dist_zero_right] at h0
    exact h0
  · intro i
    refine Decay.bounded hL ?_
    filter_upwards [eventually_punct hr] with x hx
    have hn := norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_punct _).mem_nhds hx) hLip
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm (ev i)).trans (by rw [norm_ev,mul_one]; exact hn)

theorem interval_difference {f g h : ℝ → ℝ} {a A C : ℝ} (ha : 0 < a)
    (hf : ∀ t ∈ Icc 0 a, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 a, HasDerivAt g (h t) t)
    (hb : ∀ t ∈ Icc 0 a, |f t| ≤ A)
    (hc : ∀ t ∈ Icc 0 a, |h t| ≤ C) :
    |g 0| ≤ 2*A/a + C*a := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  rw [sub_zero] at he
  have h1 : |g s| ≤ 2*A/a := by
    rw [he,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      linarith [hb a (right_mem_Icc.mpr ha.le), hb 0 (left_mem_Icc.mpr ha.le)])) ha.le
  have ht : Icc 0 s ⊆ Icc 0 a := Icc_subset_Icc_right hs.2.le
  obtain ⟨v,hv,hg'⟩ := exists_hasDerivAt_eq_slope g h hs.1
    (fun t hh => (hg t (ht hh)).continuousAt.continuousWithinAt)
    (fun t hh => hg t (ht (Ioo_subset_Icc_self hh)))
  rw [sub_zero] at hg'
  have h2 := hc v (ht (Ioo_subset_Icc_self hv))
  have hC := (abs_nonneg _).trans h2
  rw [hg',abs_div,abs_of_pos hs.1,div_le_iff₀ hs.1,abs_sub_comm] at h2
  have h3 := abs_add_le (g 0 - g s) (g s)
  rw [sub_add_cancel] at h3
  linarith [mul_le_mul_of_nonneg_left hs.2.le hC]

theorem interpolate_on_ray {f : Scalar} {r A B : ℝ} {i : Fin 3} {x : R3}
    (hA : ∀ z ∈ punct r, |f z| ≤ A)
    (hB : ∀ z ∈ punct r, |dd i (dd i f) z| ≤ B*‖z‖^(-3:ℝ)) (hb : 0 ≤ B)
    (hf : DifferentiableOn ℝ f (punct r)) (hg : DifferentiableOn ℝ (dd i f) (punct r))
    (hx : x ∈ punct (r/2)) (hx1 : ‖x‖ ≤ 1) :
    |dd i f x| ≤ 4*(A+B)*‖x‖^(-(3/2):ℝ) := by
  obtain ⟨h0,h1⟩ := mem_punct.mp hx
  let a := ‖x‖^(3/2:ℝ)/2
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ ‖x‖/2 := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 hx1 (by norm_num : (1:ℝ) ≤ 3/2)
    rw [Real.rpow_one] at this
    exact div_le_div_of_nonneg_right this zero_le_two
  let γ (t : ℝ) := x + t • ev i
  have hγ (t : ℝ) : HasDerivAt γ (ev i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ev i)).const_add x
  have hmem (t : ℝ) (ht : t ∈ Icc 0 a) : γ t ∈ punct r ∧ ‖x‖/2 ≤ ‖γ t‖ := by
    have h2 : ‖γ t - x‖ = t := by
      simp [γ, norm_smul, Real.norm_of_nonneg ht.1, norm_ev]
    have h3 := norm_sub_norm_le (γ t) x
    have h4 := norm_sub_norm_le x (γ t)
    rw [norm_sub_rev] at h4
    rw [mem_punct]
    exact ⟨⟨by linarith [ht.2],by linarith [ht.2]⟩,by linarith [ht.2]⟩
  have h2 : ∀ t ∈ Icc 0 a, |dd i (dd i f) (γ t)| ≤ 8*B*‖x‖^(-3:ℝ) := by
    intro t ht
    obtain ⟨hz,hle⟩ := hmem t ht
    refine (hB _ hz).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : (-3:ℝ) ≤ 0)) hb).trans_eq ?_)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      show (‖x‖/2)^(3:ℝ) = (‖x‖/2)^3 by norm_cast,
      show ‖x‖^(3:ℝ) = ‖x‖^3 by norm_cast]
    field_simp
    ring
  have h := interval_difference (f := f ∘ γ) (g := dd i f ∘ γ) (h := dd i (dd i f) ∘ γ) ha
    (fun t ht => (hf.differentiableAt ((isOpen_punct _).mem_nhds
      (hmem t ht).1)).hasFDerivAt.comp_hasDerivAt t (hγ t))
    (fun t ht => (hg.differentiableAt ((isOpen_punct _).mem_nhds
      (hmem t ht).1)).hasFDerivAt.comp_hasDerivAt t (hγ t))
    (fun t ht => hA _ (hmem t ht).1) h2
  rw [Function.comp_apply,show γ 0 = x by simp [γ]] at h
  refine h.trans_eq ?_
  unfold a
  have h3 : ‖x‖^(3:ℝ) = (‖x‖^(3/2:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  rw [Real.rpow_neg h0.le,Real.rpow_neg h0.le,h3]
  field_simp
  ring

theorem second_gain (hR : 0 < R) (hu : Rough R u) (hd : ∀ i, Decay 0 (dd i u))
    (i j : Fin 3) : Decay (-(3/2)) (dd i (dd j u)) := by
  obtain ⟨A,hA,h⟩ := hd j
  obtain ⟨C,hC,h'⟩ := hu.third i i j
  obtain ⟨r,hr,he⟩ := punct_of_eventually ((h.and h').and (eventually_punct hR))
  have h3 : ContDiffOn ℝ ((3:ℕ):WithTop ℕ∞) u (punct R) := by
    simpa only [Nat.cast_ofNat] using hu.regular
  have hs : (punct r : Set R3) ⊆ punct R := fun x hx => (he x hx).2
  have h1 : DifferentiableOn ℝ (dd j u) (punct r) :=
    ((ddl_regular_on (isOpen_punct _) h3 (j := 1) [j] (by simp)).differentiableOn
      (by norm_num)).mono hs
  have h2 : DifferentiableOn ℝ (dd i (dd j u)) (punct r) :=
    ((ddl_regular_on (isOpen_punct _) h3 (j := 1) [i,j] (by simp)).differentiableOn
      (by norm_num)).mono hs
  refine ⟨4*(A+C),by positivity,?_⟩
  filter_upwards [eventually_punct (show 0 < r/2 by positivity),eventually_punct zero_lt_one]
    with x hx hx'
  exact interpolate_on_ray (fun z hz => by simpa using (he z hz).1.1)
    (fun z hz => (he z hz).1.2) hC h1 h2 hx (mem_punct.mp hx').2.le

/-- The initial potential estimate improves all three quantities needed
by the second pass through the metric equation. -/
structure Improved (u : Scalar) (c : ℝ) : Prop where
  value : Decay 1 (fun x => u x - c)
  first : ∀ i, Decay 0 (dd i u)
  second : ∀ i j, Decay (-(3/2)) (dd i (dd j u))

theorem improved_of_lapl (hR : 0 < R) (hu : Rough R u)
    (hΔ : Decay (-(1/2)) (lapl u)) : ∃ c, Improved u c := by
  obtain ⟨⟨c,hc⟩,hd⟩ := first_gain hR hu hΔ
  exact ⟨c,hc,hd,second_gain hR hu hd⟩

end Punctured

end StationaryEnds.Completion.Coupled
