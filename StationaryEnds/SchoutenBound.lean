module

public import StationaryEnds.VacuumEnd.SchoutenSystem

/-!
# Local estimates for a punctured conformal map in three dimensions

In orthonormal coordinates the squared entries of the Jacobian are bounded
by four times the positive conformal factor. The Schouten equation therefore
bounds the diagonal derivatives of the logarithmic gradient from above.
The negative trace term absorbs the connection times the gradient.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def Near (A : Mat) : Prop := ∀ i j, |A i j - (1 : Mat) i j| ≤ 1 / 6

theorem Near.bound {A : Mat} (h : Near A) (i j : Fin 3) : |A i j| ≤ 2 := by
  have hl := abs_le.mp (h i j)
  rw [Matrix.one_apply] at hl
  split at hl <;> rw [abs_le] <;> constructor <;> linarith

theorem Near.diag {A : Mat} (h : Near A) (i : Fin 3) : 1 / 2 ≤ A i i := by
  have hl := abs_le.mp (h i i)
  rw [Matrix.one_apply_eq] at hl
  linarith

theorem near_of_continuous {q : Coefficients} (h : ∀ i j, ContinuousAt (fun x => q x i j) 0)
    (h0 : q 0 = 1) : ∀ᶠ x in 𝓝 0, Near (q x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have he := (h i j).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 6))
  filter_upwards [he] with x hx
  simpa only [dist_eq_norm, Real.norm_eq_abs, h0] using (Metric.mem_ball.mp hx).le

theorem finite_bound {ι : Type} [Finite ι] {f : ι → Coord → ℝ}
    (h : ∀ i, ContinuousAt (f i) 0) :
    ∃ K > 0, ∀ᶠ x in 𝓝 0, ∀ i, |f i x| ≤ K := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => |f i 0|)).bddAbove
  refine ⟨max 0 M + 1, by positivity, eventually_all.mpr fun i => ?_⟩
  have ht : |f i 0| < max 0 M + 1 :=
    (le_max_of_le_right (hM (Set.mem_range_self i))).trans_lt (lt_add_one _)
  exact ((h i).abs.eventually (gt_mem_nhds ht)).mono fun _ hx => hx.le

structure Control (q qi : Coefficients) (x : Coord) (K : ℝ) : Prop where
  metric : Near (q x)
  inverse : Near (qi x)
  ric : ∀ i j, |ricci q qi i j x| ≤ K
  conn : ∀ i j k, |christoffel q qi i j k x| ≤ K

variable {q qi q' qi' : Coefficients} {x : Coord} {K : ℝ}

theorem Control.mono {L : ℝ} (h : Control q qi x K) (hl : K ≤ L) : Control q qi x L :=
  ⟨h.metric, h.inverse, fun i j => (h.ric i j).trans hl, fun i j k => (h.conn i j k).trans hl⟩

theorem controlled (hq : SmoothMetric q qi) (h0 : q 0 = 1) :
    ∃ K > 0, ∀ᶠ x in 𝓝 0, Control q qi x K := by
  have hi : qi 0 = 1 := by simpa only [h0, one_mul] using hq.inv.self_of_nhds
  obtain ⟨L, hl, hL⟩ := finite_bound fun p : Fin 3 × Fin 3 =>
    (hq.curvature p.1 p.2).continuousAt
  obtain ⟨M, hm, hM⟩ := finite_bound fun p : Fin 3 × Fin 3 × Fin 3 =>
    (hq.connection p.1 p.2.1 p.2.2).continuousAt
  refine ⟨max L M, by positivity, ?_⟩
  filter_upwards [hL, hM, near_of_continuous (fun i j => (hq.smooth i j).continuousAt) h0,
    near_of_continuous (fun i j => (hq.smoothInv i j).continuousAt) hi] with x hR hΓ hq' hi'
  exact ⟨hq', hi', fun i j => (hR (i, j)).trans (le_max_left _ _),
    fun i j k => (hΓ (i, j, k)).trans (le_max_right _ _)⟩

theorem jac_sq_le {A B J : Mat} {c : ℝ} (ha : Near A) (hb : Near B)
    (hc : 0 < c) (hp : Jᵀ * B * J = c • A) (i j : Fin 3) : (J i j) ^ 2 ≤ 4 * c := by
  let u := fun k => J k j
  have he : u ⬝ᵥ (B *ᵥ u) = c * A j j := by
    have h := congrArg (fun T : Mat => T j j) hp
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply] at h
    exact h
  have hh := quad_ge_of_near_one hb u
  have hv : (J i j) ^ 2 ≤ u ⬝ᵥ u := by
    change u i ^ 2 ≤ ∑ k, u k * u k
    rw [sq]
    exact Finset.single_le_sum (f := fun k => u k * u k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha.bound j j)) hc.le]


theorem sum_bound {f : Fin 3 → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ 3 * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => C) (fun i _ => h i))

variable {F : Coord → Coord} {c : Coord → ℝ}

def defect (q qi q' qi' : Coefficients) (F : Coord → Coord) (x : Coord)
    (i j : Fin 3) : ℝ := ricci q qi j i x -
      ∑ a, ∑ b, jacMat F x a j * jacMat F x b i * ricci q' qi' a b (F x)

theorem defect_bound (hK : 0 < K) (h : Control q qi x K) (h' : Control q' qi' (F x) K)
    (hc : 0 < c x) (hp : pullMetric F q' x = confMetric c q x) (i j : Fin 3) :
    |defect q qi q' qi' F x i j| ≤ (37 * K) * (1 + c x) := by
  have hsq := jac_sq_le h.metric h'.metric hc
    (show (jacMat F x)ᵀ * q' (F x) * jacMat F x = c x • q x from hp)
  have ht (a b : Fin 3) :
      |jacMat F x a j * jacMat F x b i * ricci q' qi' a b (F x)| ≤ 4 * c x * K := by
    rw [abs_mul]
    refine mul_le_mul ?_ (h'.ric _ _) (abs_nonneg _) (by positivity)
    rw [abs_mul]
    have hh := two_mul_le_add_sq |jacMat F x a j| |jacMat F x b i|
    rw [sq_abs, sq_abs] at hh
    linarith [hsq a j, hsq b i]
  unfold defect
  refine (abs_sub _ _).trans ((add_le_add (h.ric _ _)
    (sum_bound fun a => sum_bound (ht a))).trans ?_)
  linarith [mul_pos hK hc]

def quadratic (A : Mat) (w : Coord) := w ⬝ᵥ (A *ᵥ w)

theorem scale_eq (hq : MetricNear q qi x) (q' qi' : Coefficients) (F : Coord → Coord)
    (c : Coord → ℝ) (i j : Fin 3) :
    scaleRHS q qi q' qi' F c j i x =
      (∑ m, christoffel q qi m i j x * confPhi c m x) +
      (defect q qi q' qi' F x i j -
        ((∑ a, ∑ b, qi x a b * defect q qi q' qi' F x a b) / 4) * q x i j) +
      confPhi c i x * confPhi c j x -
      (quadratic (qi x) (fun l => confPhi c l x) / 2) * q x i j := by
  let A := defect q qi q' qi' F x
  let w := fun m => confPhi c m x
  let H := quadratic (qi x) w
  have he (i j) : scaleTensor q qi q' qi' F c i j x = A i j + w i * w j - H * q x i j := rfl
  have hh : (∑ a, ∑ b, qi x a b * (w a * w b)) = H := by
    simp only [H, quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have ht : (∑ a, ∑ b, qi x a b * scaleTensor q qi q' qi' F c a b x) =
      (∑ a, ∑ b, qi x a b * A a b) - 2 * H := by
    simp only [he, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_left_comm (qi x _ _) H, ← Finset.mul_sum]
    rw [hh, trace_identity hq]
    ring
  rw [scaleRHS, ht, he]
  unfold A H w
  ring


theorem absorb_conn {w : Coord} (h : Control q qi x K) (i : Fin 3) :
    (∑ m, christoffel q qi m i i x * w m) ≤ 6 * K ^ 2 + quadratic (qi x) w / 2 * q x i i := by
  have hh (m : Fin 3) : christoffel q qi m i i x * w m ≤ 2 * K ^ 2 + w m * w m / 8 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h.conn m i i) 2
    rw [sq_abs] at hb
    nlinarith [sq_nonneg (4 * christoffel q qi m i i x - w m)]
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hh m)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const] at hp
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hp
  have hq := quad_ge_of_near_one h.inverse w
  have hn : 0 ≤ quadratic (qi x) w :=
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i)))).trans hq
  have hb := mul_le_mul_of_nonneg_left (h.metric.diag i) hn
  unfold quadratic at *
  change 1 / 2 * (∑ i, w i * w i) ≤ w ⬝ᵥ (qi x *ᵥ w) at hq
  linarith

def growth (K : ℝ) := 6 * K ^ 2 + 370 * K

theorem growth_pos (hK : 0 < K) : 0 < growth K := by unfold growth; positivity

theorem diagonal_bound (hK : 0 < K) (hq : MetricNear q qi x) (h : Control q qi x K)
    (h' : Control q' qi' (F x) K) (hc : 0 < c x)
    (hp : pullMetric F q' x = confMetric c q x) (i : Fin 3) :
    scaleRHS q qi q' qi' F c i i x ≤ 2 * confPhi c i x ^ 2 + growth K * (1 + c x) := by
  have hd := defect_bound hK h h' hc hp
  let A := defect q qi q' qi' F x
  let L := 37 * K * (1 + c x)
  have hb (a b) : |qi x a b * A a b| ≤ 2 * L := by
    rw [abs_mul]
    exact mul_le_mul (h.inverse.bound _ _) (hd _ _) (abs_nonneg _) (by norm_num)
  have ht : |((∑ a, ∑ b, qi x a b * A a b) / 4) * q x i i| ≤ (3 * (3 * (2 * L)) / 4) * 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (div_le_div_of_nonneg_right (sum_bound fun a => sum_bound (hb a))
      (by norm_num)) (h.metric.bound _ _) (abs_nonneg _) (by positivity)
  have hv := absorb_conn (w := fun l => confPhi c l x) h i
  rw [scale_eq hq]
  unfold A L at ht
  unfold growth
  linarith [neg_abs_le (((∑ a, ∑ b, qi x a b * defect q qi q' qi' F x a b) / 4) * q x i i),
    (le_abs_self _).trans (hd i i), sq_nonneg (confPhi c i x), mul_pos (sq_pos_of_pos hK) hc]

end

end StationaryEnds.Comparison
