module

public import StationaryEnds.RiemannianAppendix.PolynomialBounds

/-!
# Higher derivative Bochner inequality on the orthonormal bundle

A product of consecutive energies supplies the quartic positive term.
This absorbs the cubic contributions of the moving target coframe,
while the next derivative absorbs all gradient cross terms.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {z : State} {v w : E3 → ℝ} {n : ℕ} {r M A X Y t : ℝ}

theorem absorb_cubic (hx : 0 ≤ X) (hd : 0 ≤ t) :
    X^4 / 2 - t*(2+16*t)^3 ≤ X^4 - t*(1+X)^3 := by
  by_cases h : X ≤ 1+16*t
  · have hl : (1+X)^3 ≤ (2+16*t)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith [mul_le_mul_of_nonneg_left hl hd,pow_nonneg hx 4]
  have hl : t*(1+X)^3 ≤ t*(2*X)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) hd
  have he : (16*t)*X^3 ≤ X*X^3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx 3)
  linarith [show 0 ≤ t*(2+16*t)^3 by positivity]

def weight (M : ℝ) := 1 + 16*M^2
def capWeight (M : ℝ) := weight M + M^2
def cubicCost (M a b : ℝ) := a*M + b*capWeight M + (b*capWeight M)^2

theorem weight_one (M : ℝ) : 1 ≤ weight M := by
  unfold weight
  nlinarith

theorem capWeight_pos (M : ℝ) : 0 < capWeight M :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (weight_one M)) (sq_nonneg M)

theorem weight_le (ha : 0 ≤ A) (hm : A ≤ M) :
    weight M + A^2 ≤ capWeight M :=
  add_le_add le_rfl (pow_le_pow_left₀ ha hm 2)

theorem cost_nonneg {a b : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ cubicCost M a b :=
  add_nonneg (add_nonneg (mul_nonneg ha hm) (mul_nonneg hb (capWeight_pos M).le)) (sq_nonneg _)

theorem linear_cost {a : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ A) (hm : A ≤ M) (hx : 0 ≤ X) :
    a*A*(1+X)*X^2 ≤ a*M*(1+X)^3 := by
  rw [show (1+X)^3 = (1+X)*(1+X)^2 by ring,← mul_assoc (a*M)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm ha) (by positivity))
    (pow_le_pow_left₀ hx (by linarith) 2) (sq_nonneg _)
    (mul_nonneg (mul_nonneg ha (hu.trans hm)) (by positivity))

theorem quadratic_cost {b : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ A) (hm : A ≤ M)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (weight M + A^2)*(b*X*((1+X)^2+Y)) ≤
      (b*capWeight M+(b*capWeight M)^2)*(1+X)^3 + Y^2 := by
  have hc := capWeight_pos M
  refine (mul_le_mul_of_nonneg_right (weight_le hu hm) (by positivity)).trans ?_
  have hl : X*(1+X)^2 ≤ (1+X)^3 := by linarith [sq_nonneg (1+X)]
  have hh : X^2 ≤ (1+X)^3 := by linarith [sq_nonneg X,pow_nonneg hx 3]
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ b*capWeight M by positivity),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (b*capWeight M)),
    sq_nonneg (b*capWeight M*X - Y),sq_nonneg (b*capWeight M*X),sq_nonneg Y]

theorem absorb_cross (hm : A ≤ M) (hy : 0 ≤ Y) :
    8*A*X^2*Y + Y^2 ≤ X^4 + (weight M + A^2)*(2*Y^2) := by
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*X^2*Y by positivity)
  unfold weight
  linarith [sq_nonneg (X^2 - 4*M*Y),sq_nonneg (M*Y),sq_nonneg (A*Y),sq_nonneg Y]

theorem bochner_algebra {a b p q s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ A) (hm : A ≤ M) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hp : 2*X^2-a*A*(1+X) ≤ p)
    (hq : 2*Y^2-b*X*((1+X)^2+Y) ≤ q) (hs : -(8*A*X^2*Y) ≤ s) :
    ((weight M+A^2)*X^2)^2 / (2*(capWeight M)^2) ≤
      p*X^2+(weight M+A^2)*q+s + cubicCost M a b * (2+16*cubicCost M a b)^3 := by
  have hw := weight_one M
  have hw₀ : 0 ≤ weight M+A^2 := by linarith [sq_nonneg A]
  have hc := capWeight_pos M
  have hsq : ((weight M+A^2)*X^2)^2 / (2*(capWeight M)^2) ≤ X^4/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    convert pow_le_pow_left₀ (mul_nonneg hw₀ (sq_nonneg X))
      (mul_le_mul_of_nonneg_right (weight_le hu hm) (sq_nonneg X)) 2 using 1
    ring
  have ht := absorb_cubic hx (cost_nonneg (hu.trans hm) ha hb)
  unfold cubicCost at ht ⊢
  linarith only [hsq,ht,mul_le_mul_of_nonneg_right hp (sq_nonneg X),
    mul_le_mul_of_nonneg_left hq hw₀,hs,linear_cost ha hu hm hx,
    quadratic_cost hb hu hm hx hy,absorb_cross (X:=X) hm hy]

def scaled (v w : E3 → ℝ) (r : ℝ) (n : ℕ) (z : State) :=
  r^(2*n+2) * E C v w n z

theorem smooth_scaled (ho : Orbit g v w z) (r : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (scaled C v w r n) z :=
  contDiffAt_const.mul (smooth_E C ho n)

theorem scaled_eq (v w : E3 → ℝ) (r : ℝ) (n : ℕ) (z : State) :
    scaled C v w r n z = (size C v w r n z)^2 := (size_sq C v w r n z).symm

theorem L_scaled (ho : Orbit g v w z) (r : ℝ) (n : ℕ) :
    r^2 * L C (scaled C v w r n) z = r^(2*n+4) * L C (E C v w n) z := by
  unfold scaled
  rw [L_scale C _ (smooth_E C ho n),← mul_assoc,← pow_add,
    show 2+(2*n+2) = 2*n+4 by omega]

theorem gradient_scaled (ho : Orbit g v w z) (r : ℝ) (n : ℕ) :
    r^2 * ∑ i, (H C i (scaled C v w r n) z)^2 ≤
      4 * (size C v w r n z)^2 * (size C v w r (n+1) z)^2 := by
  have he (i : Index) : H C i (scaled C v w r n) z =
      r^(2*n+2) * H C i (E C v w n) z := by
    unfold scaled
    rw [H_mul C i contDiffAt_const (smooth_E C ho n),H_const,zero_mul,zero_add]
  simp only [he,mul_pow,← Finset.mul_sum, size_sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H_energy_bound C ho n)
    (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

theorem gradient_product {f h : Field} (hu : 0 ≤ A) (hy : 0 ≤ Y)
    (hf : r^2 * ∑ i, (H C i f z)^2 ≤ 4*A^2*X^2)
    (hh : r^2 * ∑ i, (H C i h z)^2 ≤ 4*X^2*Y^2) :
    -(8*A*X^2*Y) ≤ r^2 * (2*∑ i, H C i f z * H C i h z) := by
  have hp : (r^2 * (2*∑ i, H C i f z * H C i h z))^2 ≤ (8*A*X^2*Y)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => H C i f z) (fun i => H C i h z)
    have ht := mul_le_mul hf hh (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ r^4 by positivity),ht]
  rw [sq_le_sq,abs_of_nonneg (show 0 ≤ 8*A*X^2*Y by positivity)] at hp
  exact (abs_le.mp hp).1

/-- Bernstein product on the orthonormal frame bundle. -/
def test (v w : E3 → ℝ) (n : ℕ) (M r : ℝ) (z : State) :=
  (weight M + scaled C v w r n z) * scaled C v w r (n+1) z

theorem smooth_test (ho : Orbit g v w z) (n : ℕ) (M r : ℝ) :
    ContDiffAt ℝ ∞ (test C v w n M r) z :=
  (contDiffAt_const.add (smooth_scaled C ho r n)).mul (smooth_scaled C ho r (n+1))

theorem test_bound (v w : E3 → ℝ) (n : ℕ) (M r : ℝ) (z : State) :
    (size C v w r (n+1) z)^2 ≤ test C v w n M r z := by
  rw [test,scaled_eq,scaled_eq]
  exact le_mul_of_one_le_left (sq_nonneg _) ((weight_one M).trans (le_add_of_nonneg_right
    (sq_nonneg _)))

theorem L_test (ho : Orbit g v w z) (n : ℕ) (M r : ℝ) :
    r^2 * L C (test C v w n M r) z =
      (r^2 * L C (scaled C v w r n) z) * (size C v w r (n+1) z)^2 +
      (weight M+(size C v w r n z)^2) * (r^2 * L C (scaled C v w r (n+1)) z) +
      r^2 * (2*∑ i, H C i (scaled C v w r n) z * H C i (scaled C v w r (n+1)) z) := by
  unfold test
  have h := smooth_scaled C ho r n
  rw [L_mul C (contDiffAt_const.add h) (smooth_scaled C ho r (n+1)),
    L_add C contDiffAt_const h,L_const]
  simp only [H_add C _ contDiffAt_const h,H_const,zero_add]
  rw [scaled_eq,scaled_eq]
  ring

/-- Scale-invariant Bernstein differential inequality, uniform in the
point, frame and ball radius whenever the lower jets are controlled. -/
theorem higher_bochner (v w : E3 → ℝ) (n : ℕ) (hm : 1 ≤ M) :
    ∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ ∀ ⦃r z⦄, Good C v w (n+1) M r z →
      c*(test C v w n M r z)^2 ≤ r^2 * L C (test C v w n M r) z + d := by
  obtain ⟨a,ha,ha'⟩ := laplacian_lower C v w (Nat.succ_pos n) hm (Nat.le_succ n)
  obtain ⟨b,hb,hb'⟩ := laplacian_lower C v w (Nat.succ_pos n) hm le_rfl
  have hd := cost_nonneg (zero_le_one.trans hm) ha hb
  have hc := capWeight_pos M
  refine ⟨(2*(capWeight M)^2)⁻¹, cubicCost M a b * (2+16*cubicCost M a b)^3,
    by positivity, by positivity, ?_⟩
  intro r z h
  have h₀ := ha' h
  have h₁ := hb' h
  simp only [boundFactor,envelope,ite_eq_right (lt_irrefl _),ite_true,
    ite_eq_right (show ¬ n+1+1 < n+1 by omega),
    ite_eq_right (show ¬ n+1+1 = n+1 by omega)] at h₀ h₁
  rw [inv_mul_eq_div,L_test C h.orbit,L_scaled C h.orbit,L_scaled C h.orbit,
    test,scaled_eq,scaled_eq]
  exact bochner_algebra ha hb (size_nonneg C v w h.radius n z)
    (h.lower n (Nat.lt_succ_self n)) (size_nonneg C v w h.radius _ _)
    (size_nonneg C v w h.radius _ _) h₀ h₁
    (gradient_product C (size_nonneg C v w h.radius _ _) (size_nonneg C v w h.radius _ _)
      (gradient_scaled C h.orbit r n) (gradient_scaled C h.orbit r (n+1)))

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
