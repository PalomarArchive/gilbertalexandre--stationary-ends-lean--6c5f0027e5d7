module

public import StationaryEnds.RiemannianAppendix.JetLaplacian

/-!
# Uniform scaled bounds for the differentiated equations

For the induction at rank k only two derivatives of the coframe remain
unbounded, those of order k and k+1. A product with at most k+1 derivatives
is therefore at worst quadratic in the former and linear in the latter.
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
    {f : Field} {z : State} {v w : E3 → ℝ} {m n p k : ℕ} {r M X Y : ℝ}

/-- The scaled norm of the n-th horizontal derivative. -/
def size (v w : E3 → ℝ) (r : ℝ) (n : ℕ) (z : State) :=
  r^(n+1) * Real.sqrt (E C v w n z)

theorem size_nonneg (v w : E3 → ℝ) (hr : 0 ≤ r) (n : ℕ) (z : State) :
    0 ≤ size C v w r n z :=
  mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)

theorem size_sq (v w : E3 → ℝ) (r : ℝ) (n : ℕ) (z : State) :
    (size C v w r n z)^2 = r^(2*n+2) * E C v w n z := by
  rw [size,mul_pow,Real.sq_sqrt (E_nonneg C v w n z),← pow_mul]
  congr 2
  omega

theorem size_controls (v w : E3 → ℝ) (hr : 0 ≤ r) (n : ℕ)
    (q : Word n) (a : Entry) (z : State) :
    r^(n+1) * |jet C v w n q a z| ≤ size C v w r n z := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (jet_sq_le C v w n q a z)

def envelope (k n : ℕ) (X Y : ℝ) :=
  if n < k then 1 else if n = k then 1+X else (1+X)^2+Y

theorem envelope_one (hx : 0 ≤ X) (hy : 0 ≤ Y) (k n : ℕ) :
    1 ≤ envelope k n X Y := by
  unfold envelope
  split_ifs <;> nlinarith [sq_nonneg X]

theorem envelope_mono (hx : 0 ≤ X) (hy : 0 ≤ Y) (k : ℕ) (hn : n ≤ m) :
    envelope k n X Y ≤ envelope k m X Y := by
  unfold envelope
  split_ifs <;> first | omega | nlinarith [sq_nonneg X]

theorem envelope_mul (hx : 0 ≤ X) (hy : 0 ≤ Y) (hk : 1 ≤ k) (hn : n+m ≤ k+1) :
    envelope k n X Y * envelope k m X Y ≤ envelope k (n+m) X Y := by
  by_cases h : n < k
  · rw [show envelope k n X Y = 1 by simp [envelope,h],one_mul]
    exact envelope_mono hx hy k (Nat.le_add_left _ _)
  by_cases l : m < k
  · rw [show envelope k m X Y = 1 by simp [envelope,l],mul_one]
    exact envelope_mono hx hy k (Nat.le_add_right _ _)
  have ht : n = k := by omega
  have hu : m = k := by omega
  subst n m
  simp only [envelope,ite_eq_right (lt_irrefl k),ite_true,
    ite_eq_right (show ¬ k+k < k by omega),ite_eq_right (show ¬ k+k = k by omega)]
  nlinarith

def Lower (v w : E3 → ℝ) (k : ℕ) (M r : ℝ) (z : State) :=
  ∀ j < k, size C v w r j z ≤ M

/-- All assumptions for a point in a ball at scale r. -/
structure Good (v w : E3 → ℝ) (k : ℕ) (M r : ℝ) (z : State) : Prop where
  orbit : Orbit g v w z
  frame : regular g z
  radius : 0 ≤ r
  lower : Lower C v w k M r z

def boundFactor (v w : E3 → ℝ) (k n : ℕ) (r : ℝ) (z : State) :=
  envelope k n (size C v w r k z) (size C v w r (k+1) z)

variable {C}

theorem Good.factor_nonneg (h : Good C v w k M r z) (n : ℕ) :
    0 ≤ boundFactor C v w k n r z :=
  zero_le_one.trans (envelope_one (size_nonneg C v w h.radius _ _)
    (size_nonneg C v w h.radius _ _) _ _)

theorem Good.factor_size (h : Good C v w k M r z) (hM : 1 ≤ M) (hn : n ≤ k+1) :
    size C v w r n z ≤ M * boundFactor C v w k n r z := by
  by_cases hl : n < k
  · simpa only [boundFactor,envelope,hl,ite_true,mul_one] using h.lower n hl
  refine le_trans ?_ (le_mul_of_one_le_left (h.factor_nonneg _) hM)
  rcases show n = k ∨ n = k+1 by omega with rfl|rfl
  · simp [boundFactor,envelope]
  · simp [boundFactor,envelope,sq_nonneg]


theorem Poly.bound (hf : Poly C v w n p f) (hk : 1 ≤ k)
    (hM : 1 ≤ M) (hn : n ≤ k+1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃r z⦄, Good C v w k M r z →
      r^(n+p) * |f z| ≤ c * boundFactor C v w k n r z := by
  induction hf with
  | zero n p =>
    exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
  | atom n q a =>
    refine ⟨M, zero_le_one.trans hM, ?_⟩
    exact fun _ _ h => (size_controls C v w h.radius _ q a _).trans (h.factor_size hM hn)
  | @add n p f g hf hg ih jh =>
    obtain ⟨a,ha,ha'⟩ := ih hn
    obtain ⟨b,hb,hb'⟩ := jh hn
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro r z h
    rw [add_mul]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg h.radius _)).trans
      (by rw [mul_add]; exact add_le_add (ha' h) (hb' h))
  | scale t _ ih =>
    obtain ⟨a,ha,ha'⟩ := ih hn
    refine ⟨|t| * a,mul_nonneg (abs_nonneg _) ha,?_⟩
    intro r z h
    rw [abs_mul,mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha' h) (abs_nonneg _)
  | @mul n m p s f g hf hg ih jh =>
    obtain ⟨a,ha,ha'⟩ := ih (by omega)
    obtain ⟨b,hb,hb'⟩ := jh (by omega)
    refine ⟨a*b,mul_nonneg ha hb,?_⟩
    intro r z h
    have hx := size_nonneg C v w h.radius k z
    have hy := size_nonneg C v w h.radius (k+1) z
    have ht := mul_le_mul (ha' h) (hb' h)
      (mul_nonneg (pow_nonneg h.radius _) (abs_nonneg _))
      (mul_nonneg ha (h.factor_nonneg _))
    rw [mul_mul_mul_comm a] at ht
    rw [abs_mul,show n+m+(p+s) = n+p+(m+s) by omega,pow_add,mul_mul_mul_comm]
    exact ht.trans (mul_le_mul_of_nonneg_left (envelope_mul hx hy hk hn) (mul_nonneg ha hb))
  | @relax n p f hf ih =>
    obtain ⟨a,ha,ha'⟩ := ih (by omega)
    refine ⟨a,ha,?_⟩
    intro r z h
    rw [show n+1+p = n+(p+1) by omega]
    exact (ha' h).trans (mul_le_mul_of_nonneg_left (envelope_mono
      (size_nonneg C v w h.radius k z) (size_nonneg C v w h.radius (k+1) z)
      k (Nat.le_succ n)) ha)
  | congr _ _ he ih =>
    obtain ⟨a,ha,ha'⟩ := ih hn
    refine ⟨a,ha,?_⟩
    intro r z h
    rw [← he z h.orbit h.frame]
    exact ha' h

theorem laplacian_lower (C : MetricConnection g) (v w : E3 → ℝ)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hn : n ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃r z⦄, Good C v w k M r z →
      2 * (size C v w r (n+1) z)^2 -
        c * size C v w r n z * boundFactor C v w k (n+1) r z ≤
      r^(2*n+4) * L C (E C v w n) z := by
  have ht (a : Terms n) :=
    (Poly.laplacian C v w n a.1 a.2).bound hk hM (Nat.succ_le_succ hn)
  choose c hc hd using ht
  refine ⟨2 * ∑ a, c a, mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hc i),?_⟩
  intro r z h
  have hsum : -(∑ a, c a) * size C v w r n z * boundFactor C v w k (n+1) r z ≤
      r^(2*n+4) * ∑ a : Terms n, U C v w n a z * L C (U C v w n a) z := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have he := mul_le_mul (size_controls C v w h.radius n a.1 a.2 z) (hd a h)
      (mul_nonneg (pow_nonneg h.radius _) (abs_nonneg _))
      (size_nonneg C v w h.radius n z)
    rw [neg_mul,neg_mul,mul_comm (c a),mul_assoc]
    rw [mul_mul_mul_comm (r^(n+1)),← pow_add,← abs_mul,
      show n+1+(n+1+2) = 2*n+4 by omega] at he
    apply neg_le.mpr
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (pow_nonneg h.radius _)).trans he
  rw [L_energy C h.orbit,size_sq,show 2*(n+1)+2 = 2*n+4 by omega]
  linarith

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
