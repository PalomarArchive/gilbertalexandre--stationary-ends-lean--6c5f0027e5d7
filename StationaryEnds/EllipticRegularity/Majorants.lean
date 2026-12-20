module

public import StationaryEnds.EllipticRegularity.FriedmanRecursion

/-!
# Majorant sequences for the nonlinear Friedman recursion

Pure real-number combinatorics behind the quasilinear analyticity proof. With the polynomial
weight `W(m) = m!/(m+1)⁷` and a large parameter `q = B/(R₀ - ρ)`, the quasilinear recursion is run
against

* `Aq q m = 1 + q^{m-3} W(m)` (`L²` majorant of the `m`-th derivatives, shifted by three
  orders so that low orders stay uniformly bounded),
* `Sq q m = 1 + [m ≥ 5] q^{m-1} (m+3)² W(m+2)` (sup majorant, obtained from `Aq` by the scaled
  Sobolev embedding).

The main results are the convolution bounds behind the closure of controlled functions under
products (`conv_A`, `conv_S`), the commutator bound (`conv_comm`), the Sobolev transfer
(`sobolev_transfer`), the shift monotonicity (`Aq_le_succ`, `Sq_le_succ`) and the absorption of
the linear terms of the recursion for large `B` (`absorb`). Every constant is independent of `q`.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open Finset Nat

/-! ### Factorial inequalities -/

theorem factorial_add_le_mul_pow (i a : ℕ) : (i + a)! ≤ i ! * (i + a) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ]
    calc (i + a + 1) * (i + a)! ≤ (i + a + 1) * (i ! * (i + a) ^ a) := Nat.mul_le_mul_left _ ih
      _ ≤ (i + a + 1) * (i ! * (i + a + 1) ^ a) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a))
      _ = i ! * (i + a + 1) ^ (a + 1) := by ring

theorem factorial_add_mul_le {n m : ℕ} (h : n ≤ m) (b : ℕ) :
    (n + b)! * m ! ≤ n ! * (m + b)! := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    calc (n + b + 1) * (n + b)! * m ! = (n + b + 1) * ((n + b)! * m !) := by ring
      _ ≤ (m + b + 1) * (n ! * (m + b)!) := Nat.mul_le_mul (by omega) ih
      _ = n ! * ((m + b + 1) * (m + b)!) := by ring

/-- `C(t+s, t) (t+a)! (s+b)! ≤ (t+a)^a (t+s+c)!` for `b ≤ c`. -/
theorem choose_factorial_pair (t s a b c : ℕ) (hbc : b ≤ c) :
    (t + s).choose t * (t + a)! * (s + b)! ≤ (t + a) ^ a * (t + s + c)! := by
  have hpos : 0 < t ! * s ! := Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos s)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have e1 : (t + s).choose t * t ! * s ! = (t + s)! := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial t s
  have f1 := factorial_add_le_mul_pow t a
  have f2 : (s + b)! * (t + s)! ≤ s ! * (t + s + c)! := by
    have h := factorial_add_mul_le (show s ≤ t + s by omega) b
    exact h.trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))
  calc (t + s).choose t * (t + a)! * (s + b)! * (t ! * s !) =
        (t + a)! * ((s + b)! * ((t + s).choose t * t ! * s !)) := by ring
    _ = (t + a)! * ((s + b)! * (t + s)!) := by rw [e1]
    _ ≤ (t ! * (t + a) ^ a) * (s ! * (t + s + c)!) := Nat.mul_le_mul f1 f2
    _ = (t + a) ^ a * (t + s + c)! * (t ! * s !) := by ring

/-- `C(t+s, t) (s+b)! ≤ (t+s+c)!` for `b ≤ c`. -/
theorem choose_factorial_single (t s b c : ℕ) (hbc : b ≤ c) :
    (t + s).choose t * (s + b)! ≤ (t + s + c)! := by
  have h := choose_factorial_pair t s 0 b c hbc
  simp only [Nat.add_zero, pow_zero, Nat.one_mul] at h
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos t))).trans h

/-! ### The weight `W(m) = m! / (m+1)⁷` -/

/-- The polynomial-factorial weight `W(m) = m! / (m+1)⁷`. -/
noncomputable def Wt (m : ℕ) : ℝ := (m ! : ℝ) / ((m : ℝ) + 1) ^ 7

theorem Wt_pos (m : ℕ) : 0 < Wt m := by unfold Wt; positivity

theorem Wt_nonneg (m : ℕ) : 0 ≤ Wt m := (Wt_pos m).le

theorem Wt_le_mul_succ (m : ℕ) : Wt m ≤ 128 * Wt (m + 1) := by
  unfold Wt
  rw [Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < (m ! : ℝ) := by positivity
  have h1 : ((m : ℝ) + 1 + 1) ^ 7 ≤ 128 * ((m : ℝ) + 1) ^ 7 := by
    have : (m : ℝ) + 1 + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    calc ((m : ℝ) + 1 + 1) ^ 7 ≤ (2 * ((m : ℝ) + 1)) ^ 7 := by gcongr
      _ = 128 * ((m : ℝ) + 1) ^ 7 := by ring
  have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc (m ! : ℝ) * ((m : ℝ) + 1 + 1) ^ 7 ≤ (m ! : ℝ) * (128 * ((m : ℝ) + 1) ^ 7) := by gcongr
    _ ≤ (m ! : ℝ) * (128 * ((m : ℝ) + 1) ^ 7) * ((m : ℝ) + 1) :=
        le_mul_of_one_le_right (by positivity) h2
    _ = 128 * (((m : ℝ) + 1) * (m ! : ℝ)) * ((m : ℝ) + 1) ^ 7 := by ring

theorem Wt_succ_le (m : ℕ) : Wt (m + 1) ≤ ((m : ℝ) + 1) * Wt m := by
  unfold Wt
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_div_assoc']
  gcongr
  linarith

theorem Wt_ge (m : ℕ) : ((1 : ℝ) / 128) ^ m ≤ Wt m := by
  unfold Wt
  have h1 : ((m : ℝ) + 1) ^ 7 ≤ (128 : ℝ) ^ m := by
    have : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    calc ((m : ℝ) + 1) ^ 7 ≤ ((2 : ℝ) ^ m) ^ 7 := by gcongr
      _ = (128 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (1 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [le_div_iff₀ (by positivity), div_pow, one_pow]
  calc 1 / (128 : ℝ) ^ m * ((m : ℝ) + 1) ^ 7 ≤ 1 / (128 : ℝ) ^ m * (128 : ℝ) ^ m := by gcongr
    _ = 1 := by field_simp
    _ ≤ (m ! : ℝ) := h2

theorem Wt_le_one {m : ℕ} (hm : m ≤ 3) : Wt m ≤ 1 := by
  interval_cases m <;> norm_num [Wt, Nat.factorial]

/-- **The weighted pairing inequality.** For `t ≤ s` and `b ≤ c`,
`C(t+s, t) W(t+a) W(s+b) ≤ (2c+2)⁷ (t+a)^a / (t+a+1)⁷ · W(t+s+c)`. -/
theorem choose_Wt_pair (t s a b c : ℕ) (hts : t ≤ s) (hbc : b ≤ c) :
    ((t + s).choose t : ℝ) * Wt (t + a) * Wt (s + b) ≤
      (2 * (c : ℝ) + 2) ^ 7 * (((t : ℝ) + a) ^ a / ((t : ℝ) + a + 1) ^ 7) * Wt (t + s + c) := by
  have hf := choose_factorial_pair t s a b c hbc
  have hf' : ((t + s).choose t : ℝ) * ((t + a)! : ℝ) * ((s + b)! : ℝ) ≤
      ((t : ℝ) + a) ^ a * ((t + s + c)! : ℝ) := by exact_mod_cast hf
  have hw : ((t : ℝ) + s + c + 1) ≤ (2 * (c : ℝ) + 2) * ((s : ℝ) + b + 1) := by
    have : (t : ℝ) ≤ s := by exact_mod_cast hts
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  unfold Wt
  push_cast
  have p1 : (0 : ℝ) < ((t : ℝ) + a + 1) ^ 7 := by positivity
  have p2 : (0 : ℝ) < ((s : ℝ) + b + 1) ^ 7 := by positivity
  have p3 : (0 : ℝ) < ((t : ℝ) + s + c + 1) ^ 7 := by positivity
  have hw7 : ((t : ℝ) + s + c + 1) ^ 7 ≤ (2 * (c : ℝ) + 2) ^ 7 * ((s : ℝ) + b + 1) ^ 7 := by
    rw [← mul_pow]; gcongr
  rw [show ((t + s).choose t : ℝ) * (((t + a)! : ℝ) / ((t : ℝ) + a + 1) ^ 7) *
      (((s + b)! : ℝ) / ((s : ℝ) + b + 1) ^ 7) =
      ((t + s).choose t : ℝ) * ((t + a)! : ℝ) * ((s + b)! : ℝ) /
        (((t : ℝ) + a + 1) ^ 7 * ((s : ℝ) + b + 1) ^ 7) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  refine hf'.trans ?_
  have hfac : (0 : ℝ) ≤ ((t + s + c)! : ℝ) := by positivity
  have hta : (0 : ℝ) ≤ ((t : ℝ) + a) ^ a := by positivity
  calc ((t : ℝ) + a) ^ a * ((t + s + c)! : ℝ) =
        ((t : ℝ) + a) ^ a * ((t + s + c)! : ℝ) / ((t : ℝ) + s + c + 1) ^ 7 *
          ((t : ℝ) + s + c + 1) ^ 7 := by field_simp
    _ ≤ ((t : ℝ) + a) ^ a * ((t + s + c)! : ℝ) / ((t : ℝ) + s + c + 1) ^ 7 *
          ((2 * (c : ℝ) + 2) ^ 7 * ((s : ℝ) + b + 1) ^ 7) := by gcongr
    _ = (2 * (c : ℝ) + 2) ^ 7 * (((t : ℝ) + a) ^ a / ((t : ℝ) + a + 1) ^ 7) *
          (((t + s + c)! : ℝ) / ((t : ℝ) + s + c + 1) ^ 7) *
          (((t : ℝ) + a + 1) ^ 7 * ((s : ℝ) + b + 1) ^ 7) := by field_simp

/-- `C(t+s, t) W(s+b) ≤ (2c+2)⁷ W(t+s+c)` for `t ≤ s`, `b ≤ c`. -/
theorem choose_Wt_single (t s b c : ℕ) (hts : t ≤ s) (hbc : b ≤ c) :
    ((t + s).choose t : ℝ) * Wt (s + b) ≤ (2 * (c : ℝ) + 2) ^ 7 * Wt (t + s + c) := by
  have hf := choose_factorial_single t s b c hbc
  have hf' : ((t + s).choose t : ℝ) * ((s + b)! : ℝ) ≤ ((t + s + c)! : ℝ) := by exact_mod_cast hf
  have hw : ((t : ℝ) + s + c + 1) ≤ (2 * (c : ℝ) + 2) * ((s : ℝ) + b + 1) := by
    have : (t : ℝ) ≤ s := by exact_mod_cast hts
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  unfold Wt
  push_cast
  have hw7 : ((t : ℝ) + s + c + 1) ^ 7 ≤ (2 * (c : ℝ) + 2) ^ 7 * ((s : ℝ) + b + 1) ^ 7 := by
    rw [← mul_pow]; gcongr
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  refine hf'.trans ?_
  calc ((t + s + c)! : ℝ) = ((t + s + c)! : ℝ) / ((t : ℝ) + s + c + 1) ^ 7 *
        ((t : ℝ) + s + c + 1) ^ 7 := by field_simp
    _ ≤ ((t + s + c)! : ℝ) / ((t : ℝ) + s + c + 1) ^ 7 *
        ((2 * (c : ℝ) + 2) ^ 7 * ((s : ℝ) + b + 1) ^ 7) := by gcongr
    _ = _ := by ring

theorem Wt_mul_le (m : ℕ) : ((m : ℝ) + 1) * Wt m ≤ 128 * Wt (m + 1) := by
  unfold Wt
  rw [Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < (m ! : ℝ) := by positivity
  have h1 : ((m : ℝ) + 1 + 1) ^ 7 ≤ 128 * ((m : ℝ) + 1) ^ 7 := by
    have : (m : ℝ) + 1 + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    calc ((m : ℝ) + 1 + 1) ^ 7 ≤ (2 * ((m : ℝ) + 1)) ^ 7 := by gcongr
      _ = 128 * ((m : ℝ) + 1) ^ 7 := by ring
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((m : ℝ) + 1) * (m ! : ℝ) * ((m : ℝ) + 1 + 1) ^ 7 ≤
      ((m : ℝ) + 1) * (m ! : ℝ) * (128 * ((m : ℝ) + 1) ^ 7) := by gcongr
    _ = 128 * (((m : ℝ) + 1) * (m ! : ℝ)) * ((m : ℝ) + 1) ^ 7 := by ring

/-! ### The majorant sequences -/

/-- High-order part `q^{m-3} W(m)` of the `L²` majorant. -/
noncomputable def hiq (q : ℝ) (m : ℕ) : ℝ := q ^ m * Wt m / q ^ 3

/-- High-order part `[m ≥ 5] q^{m-1} (m+3)² W(m+2)` of the sup majorant. -/
noncomputable def hsq (q : ℝ) (m : ℕ) : ℝ :=
  if 5 ≤ m then q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) / q else 0

/-- The `L²` majorant `1 + q^{m-3} W(m)`. -/
noncomputable def Aq (q : ℝ) (m : ℕ) : ℝ := 1 + hiq q m

/-- The sup majorant `1 + [m ≥ 5] q^{m-1} (m+3)² W(m+2)`. -/
noncomputable def Sq (q : ℝ) (m : ℕ) : ℝ := 1 + hsq q m

/-- The size condition `q ≥ 2²⁸` under which all majorant bounds hold. -/
def Big (q : ℝ) : Prop := (2 : ℝ) ^ 28 ≤ q

section Seq

variable {q : ℝ}

theorem Big.one_le (hq : Big q) : 1 ≤ q := le_trans (one_le_pow₀ (by norm_num)) hq

theorem Big.pos (hq : Big q) : 0 < q := lt_of_lt_of_le one_pos hq.one_le

theorem Big.two_le (hq : Big q) : 2 ≤ q :=
  le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 28) hq

theorem Big.ge_128 (hq : Big q) : 128 ≤ q :=
  le_trans (by norm_num : (128 : ℝ) ≤ 2 ^ 28) hq

theorem Big.mono {q' : ℝ} (hq : Big q) (h : q ≤ q') : Big q' := le_trans hq h

theorem hiq_nonneg (hq : 0 ≤ q) (m : ℕ) : 0 ≤ hiq q m := by
  unfold hiq; have := Wt_nonneg m; positivity

theorem hsq_nonneg (hq : 0 ≤ q) (m : ℕ) : 0 ≤ hsq q m := by
  unfold hsq; have := Wt_nonneg (m + 2); split_ifs <;> positivity

theorem one_le_Aq (hq : 0 ≤ q) (m : ℕ) : 1 ≤ Aq q m := by
  unfold Aq; linarith [hiq_nonneg hq m]

theorem one_le_Sq (hq : 0 ≤ q) (m : ℕ) : 1 ≤ Sq q m := by
  unfold Sq; linarith [hsq_nonneg hq m]

theorem hsq_of_lt {m : ℕ} (h : m < 5) : hsq q m = 0 := by
  unfold hsq; split_ifs with h'
  · omega
  · rfl

theorem Sq_of_lt {m : ℕ} (h : m < 5) : Sq q m = 1 := by
  rw [Sq, hsq_of_lt h, add_zero]

theorem hsq_of_le {m : ℕ} (h : 5 ≤ m) :
    hsq q m = q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) / q := by
  unfold hsq; simp [h]

theorem hiq_le_one (hq : 1 ≤ q) {m : ℕ} (hm : m ≤ 3) : hiq q m ≤ 1 := by
  unfold hiq
  have h1 : q ^ m ≤ q ^ 3 := pow_le_pow_right₀ hq hm
  have h2 := Wt_le_one hm
  have h3 := Wt_nonneg m
  have hq3 : 0 < q ^ 3 := by positivity
  rw [div_le_one hq3]
  calc q ^ m * Wt m ≤ q ^ 3 * 1 := mul_le_mul h1 h2 h3 (by positivity)
    _ = q ^ 3 := mul_one _

theorem Aq_le_two (hq : 1 ≤ q) {m : ℕ} (hm : m ≤ 3) : Aq q m ≤ 2 := by
  unfold Aq; linarith [hiq_le_one hq hm]

theorem hiq_add_three (hq : 0 < q) (n : ℕ) : hiq q (n + 3) = q ^ n * Wt (n + 3) := by
  unfold hiq; rw [pow_add]; field_simp

theorem one_le_hiq (hq : Big q) {m : ℕ} (hm : 3 ≤ m) : 1 ≤ 2 ^ 21 * hiq q m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [hiq_add_three hq.pos]
  have h1 : (2 : ℝ) ^ (28 * n) ≤ q ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hq n
  have h2 := Wt_ge (n + 3)
  have h3 : (1 : ℝ) ≤ 2 ^ 21 * ((2 : ℝ) ^ (28 * n) * ((1 : ℝ) / 128) ^ (n + 3)) := by
    rw [div_pow, one_pow, show (128 : ℝ) ^ (n + 3) = 2 ^ (7 * n + 21) by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]; ring_nf]
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, ← pow_add, le_div_iff₀ (by positivity),
      one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine h3.trans ?_
  have hqn : 0 ≤ q ^ n := pow_nonneg hq.pos.le n
  gcongr

theorem Aq_le_hiq (hq : Big q) {m : ℕ} (hm : 3 ≤ m) : Aq q m ≤ (2 ^ 21 + 1) * hiq q m := by
  unfold Aq; linarith [one_le_hiq hq hm]

theorem one_le_hsq (hq : Big q) {m : ℕ} (hm : 5 ≤ m) : 1 ≤ hsq q m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
  rw [hsq_of_le hm]
  have hq0 := hq.pos
  have e : q ^ (n + 5) * (((n + 5 : ℕ) : ℝ) + 3) ^ 2 * Wt (n + 5 + 2) / q =
      q ^ (n + 4) * (((n + 5 : ℕ) : ℝ) + 3) ^ 2 * Wt (n + 7) := by
    rw [show n + 5 = n + 4 + 1 by ring, pow_succ]; field_simp
  rw [e]
  have h1 : (2 : ℝ) ^ (28 * (n + 4)) ≤ q ^ (n + 4) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hq (n + 4)
  have h2 := Wt_ge (n + 7)
  have h4 : (1 : ℝ) ≤ (((n + 5 : ℕ) : ℝ) + 3) ^ 2 := one_le_pow₀ (by push_cast; linarith)
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (28 * (n + 4)) * ((1 : ℝ) / 128) ^ (n + 7) := by
    rw [div_pow, one_pow, show (128 : ℝ) ^ (n + 7) = 2 ^ (7 * n + 49) by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]; ring_nf]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ ((2 : ℝ) ^ (28 * (n + 4)) * ((1 : ℝ) / 128) ^ (n + 7)) *
        (((n + 5 : ℕ) : ℝ) + 3) ^ 2 := mul_le_mul h3 h4 zero_le_one (by positivity)
    _ ≤ (q ^ (n + 4) * Wt (n + 7)) * (((n + 5 : ℕ) : ℝ) + 3) ^ 2 := by gcongr
    _ = _ := by ring

theorem Sq_le_hsq (hq : Big q) {m : ℕ} (hm : 5 ≤ m) : Sq q m ≤ 2 * hsq q m := by
  unfold Sq; linarith [one_le_hsq hq hm]

theorem pow_shift (hq : 0 < q) (t m : ℕ) : q ^ m = (1 / q) ^ t * q ^ (t + m) := by
  rw [pow_add, div_pow, one_pow]; field_simp

theorem Aq_le_succ (hq : Big q) (m : ℕ) : Aq q m ≤ Aq q (m + 1) := by
  unfold Aq
  have h1 := Wt_le_mul_succ m
  have h2 := hq.ge_128
  have hq0 := hq.pos
  have hW := Wt_nonneg (m + 1)
  have : hiq q m ≤ hiq q (m + 1) := by
    unfold hiq
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc q ^ m * Wt m ≤ q ^ m * (128 * Wt (m + 1)) := by gcongr
      _ ≤ q ^ m * (q * Wt (m + 1)) := by gcongr
      _ = q ^ (m + 1) * Wt (m + 1) := by ring
  linarith

theorem Sq_le_succ (hq : Big q) (m : ℕ) : Sq q m ≤ Sq q (m + 1) := by
  unfold Sq
  have hq0 := hq.pos
  by_cases hm : 5 ≤ m
  · rw [hsq_of_le hm, hsq_of_le (by omega : 5 ≤ m + 1)]
    have h1 := Wt_le_mul_succ (m + 2)
    have h2 := hq.ge_128
    have hW := Wt_nonneg (m + 2 + 1)
    have h3 : ((m : ℝ) + 3) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 3) ^ 2 := by
      push_cast; gcongr; linarith
    have : q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) / q ≤
        q ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * Wt (m + 1 + 2) / q := by
      apply div_le_div_of_nonneg_right _ hq0.le
      have hW2 := Wt_nonneg (m + 2)
      calc q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) ≤
          q ^ m * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * (128 * Wt (m + 2 + 1)) := by gcongr
        _ ≤ q ^ m * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * (q * Wt (m + 2 + 1)) := by gcongr
        _ = q ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * Wt (m + 1 + 2) := by
            rw [show m + 1 + 2 = m + 2 + 1 by ring]; ring
    linarith
  · rw [hsq_of_lt (by omega)]
    linarith [hsq_nonneg hq0.le (m + 1)]

end Seq

/-! ### Pointwise convolution bounds -/

section Conv

variable {q : ℝ}

theorem aux_poly {t e : ℕ} (he : e ≤ 1) :
    ((t : ℝ) + e + 3) ^ 2 * (((t : ℝ) + ((e + 2 : ℕ) : ℝ)) ^ (e + 2) /
      ((t : ℝ) + ((e + 2 : ℕ) : ℝ) + 1) ^ 7) ≤ 1 / ((t : ℝ) + 1) ^ 2 := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  push_cast
  have h1 : ((t : ℝ) + (e + 2)) ^ (e + 2) ≤ ((t : ℝ) + e + 3) ^ 3 := by
    calc ((t : ℝ) + (e + 2)) ^ (e + 2) ≤ ((t : ℝ) + e + 3) ^ (e + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((t : ℝ) + e + 3) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (t : ℝ) + (e + 2) + 1 = (t : ℝ) + e + 3 := by ring
  rw [h2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc ((t : ℝ) + e + 3) ^ 2 * ((t : ℝ) + (e + 2)) ^ (e + 2) * ((t : ℝ) + 1) ^ 2 ≤
      ((t : ℝ) + e + 3) ^ 2 * ((t : ℝ) + e + 3) ^ 3 * ((t : ℝ) + e + 3) ^ 2 := by
        gcongr <;> linarith
    _ = ((t : ℝ) + e + 3) ^ 7 := by ring

theorem choose_le_sixteen {t s : ℕ} (h : t + s ≤ 4) : ((t + s).choose t : ℝ) ≤ 16 := by
  have h1 := Nat.choose_le_two_pow (t + s) t
  have h2 : 2 ^ (t + s) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h
  exact_mod_cast h1.trans h2

theorem choose_le_256 {t s : ℕ} (h : t + s ≤ 8) : ((t + s).choose t : ℝ) ≤ 256 := by
  have h1 := Nat.choose_le_two_pow (t + s) t
  have h2 : 2 ^ (t + s) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h
  exact_mod_cast h1.trans h2

theorem two_e_le {e : ℕ} (he : e ≤ 1) (c : ℕ) (hc : c ≤ e + 2) :
    (2 * (c : ℝ) + 2) ^ 7 ≤ 2 ^ 21 := by
  have : (c : ℝ) ≤ 3 := by exact_mod_cast (show c ≤ 3 by omega)
  calc (2 * (c : ℝ) + 2) ^ 7 ≤ 8 ^ 7 := by gcongr; linarith
    _ = 2 ^ 21 := by norm_num

/-- Single-factor bound `C(t+s,t) q^{s+e} W(s+b) / q^k ≤ K (1/q)^t q^{t+s+e} W(t+s+c) / q^k`. -/
theorem choose_pow_Wt_single (hq : 0 < q) {t s : ℕ} (b c e k : ℕ) (hts : t ≤ s) (hbc : b ≤ c) :
    ((t + s).choose t : ℝ) * (q ^ (s + e) * Wt (s + b) / q ^ k) ≤
      (2 * (c : ℝ) + 2) ^ 7 * (1 / q) ^ t * (q ^ (t + s + e) * Wt (t + s + c) / q ^ k) := by
  have h := choose_Wt_single t s b c hts hbc
  rw [pow_shift hq t (s + e), show t + (s + e) = t + s + e by ring]
  have hW := Wt_nonneg (s + b)
  calc ((t + s).choose t : ℝ) * ((1 / q) ^ t * q ^ (t + s + e) * Wt (s + b) / q ^ k) =
      (1 / q) ^ t * q ^ (t + s + e) / q ^ k * (((t + s).choose t : ℝ) * Wt (s + b)) := by ring
    _ ≤ (1 / q) ^ t * q ^ (t + s + e) / q ^ k * ((2 * (c : ℝ) + 2) ^ 7 * Wt (t + s + c)) := by
        gcongr
    _ = _ := by ring

theorem choose_hsq_hiq (hq1 : 1 ≤ q) {e t s : ℕ} (he : e ≤ 1) (hts : t ≤ s)
    (ht5 : 5 ≤ t + e) :
    ((t + s).choose t : ℝ) * hsq q (t + e) * hiq q (s + e) ≤
      2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hiq q (t + s + e) := by
  have hq0 : 0 < q := by linarith
  rw [hsq_of_le ht5]
  have hpair := choose_Wt_pair t s (e + 2) e e hts le_rfl
  have hpoly := aux_poly (t := t) he
  have hqe : q ^ e ≤ q := by simpa using pow_le_pow_right₀ hq1 he
  have hW := Wt_nonneg (t + s + e)
  have hcast : ((t + e : ℕ) : ℝ) + 3 = (t : ℝ) + e + 3 := by push_cast; ring
  have hidx : t + e + 2 = t + (e + 2) := by ring
  unfold hiq
  rw [hcast, hidx]
  set P := ((t : ℝ) + ((e + 2 : ℕ) : ℝ)) ^ (e + 2) /
    ((t : ℝ) + ((e + 2 : ℕ) : ℝ) + 1) ^ 7 with hP
  have hP0 : 0 ≤ P := by positivity
  have hc := two_e_le he e (by omega)
  have hqp : q ^ (t + e) * q ^ (s + e) / (q * q ^ 3) ≤ q ^ (t + s + e) / q ^ 3 := by
    rw [show q ^ (t + e) * q ^ (s + e) = q ^ (t + s + e) * q ^ e by
      rw [← pow_add, ← pow_add]; ring_nf]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc q ^ (t + s + e) * q ^ e * q ^ 3 ≤ q ^ (t + s + e) * q * q ^ 3 := by gcongr
      _ = q ^ (t + s + e) * (q * q ^ 3) := by ring
  calc ((t + s).choose t : ℝ) * (q ^ (t + e) * ((t : ℝ) + e + 3) ^ 2 * Wt (t + (e + 2)) / q) *
        (q ^ (s + e) * Wt (s + e) / q ^ 3) =
      ((t : ℝ) + e + 3) ^ 2 * (q ^ (t + e) * q ^ (s + e) / (q * q ^ 3)) *
        (((t + s).choose t : ℝ) * Wt (t + (e + 2)) * Wt (s + e)) := by ring
    _ ≤ ((t : ℝ) + e + 3) ^ 2 * (q ^ (t + s + e) / q ^ 3) *
        ((2 * (e : ℝ) + 2) ^ 7 * P * Wt (t + s + e)) := by
        gcongr; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Wt_nonneg _)) (Wt_nonneg _)
    _ = (2 * (e : ℝ) + 2) ^ 7 * (((t : ℝ) + e + 3) ^ 2 * P) *
        (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3) := by ring
    _ ≤ 2 ^ 21 * (1 / ((t : ℝ) + 1) ^ 2) * (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3) := by
        gcongr
    _ = _ := by ring

theorem choose_hsq_single (hq : 0 < q) {e t s : ℕ} (he : e ≤ 1) (hts : t ≤ s)
    (hs5 : 5 ≤ s + e) :
    ((t + s).choose t : ℝ) * hsq q (s + e) ≤ 2 ^ 21 * (1 / q) ^ t * hsq q (t + s + e) := by
  rw [hsq_of_le hs5, hsq_of_le (by omega)]
  have h := choose_Wt_single t s (e + 2) (e + 2) hts le_rfl
  have hc := two_e_le he (e + 2) le_rfl
  have hW := Wt_nonneg (s + (e + 2))
  have hW' := Wt_nonneg (t + s + (e + 2))
  have hsq' : (((s + e : ℕ) : ℝ) + 3) ^ 2 ≤ (((t + s + e : ℕ) : ℝ) + 3) ^ 2 := by
    push_cast; gcongr; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  rw [pow_shift hq t (s + e), show t + (s + e) = t + s + e by ring,
    show s + e + 2 = s + (e + 2) by ring, show t + s + e + 2 = t + s + (e + 2) by ring]
  calc ((t + s).choose t : ℝ) * ((1 / q) ^ t * q ^ (t + s + e) * (((s + e : ℕ) : ℝ) + 3) ^ 2 *
        Wt (s + (e + 2)) / q) =
      (1 / q) ^ t * q ^ (t + s + e) / q * (((s + e : ℕ) : ℝ) + 3) ^ 2 *
        (((t + s).choose t : ℝ) * Wt (s + (e + 2))) := by ring
    _ ≤ (1 / q) ^ t * q ^ (t + s + e) / q * (((t + s + e : ℕ) : ℝ) + 3) ^ 2 *
        ((2 * ((e + 2 : ℕ) : ℝ) + 2) ^ 7 * Wt (t + s + (e + 2))) := by gcongr
    _ ≤ (1 / q) ^ t * q ^ (t + s + e) / q * (((t + s + e : ℕ) : ℝ) + 3) ^ 2 *
        (2 ^ 21 * Wt (t + s + (e + 2))) := by gcongr
    _ = _ := by ring

theorem choose_hsq_hsq (hq1 : 1 ≤ q) {e t s : ℕ} (he : e ≤ 1) (hts : t ≤ s)
    (ht5 : 5 ≤ t + e) :
    ((t + s).choose t : ℝ) * hsq q (t + e) * hsq q (s + e) ≤
      2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hsq q (t + s + e) := by
  have hq0 : 0 < q := by linarith
  rw [hsq_of_le ht5, hsq_of_le (by omega), hsq_of_le (by omega)]
  have hpair := choose_Wt_pair t s (e + 2) (e + 2) (e + 2) hts le_rfl
  have hpoly := aux_poly (t := t) he
  have hqe : q ^ e ≤ q := by simpa using pow_le_pow_right₀ hq1 he
  have hW := Wt_nonneg (t + s + (e + 2))
  have hc := two_e_le he (e + 2) le_rfl
  have hcast : ((t + e : ℕ) : ℝ) + 3 = (t : ℝ) + e + 3 := by push_cast; ring
  have hsq' : (((s + e : ℕ) : ℝ) + 3) ^ 2 ≤ (((t + s + e : ℕ) : ℝ) + 3) ^ 2 := by
    push_cast; gcongr; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  rw [hcast, show t + e + 2 = t + (e + 2) by ring, show s + e + 2 = s + (e + 2) by ring,
    show t + s + e + 2 = t + s + (e + 2) by ring]
  set P := ((t : ℝ) + ((e + 2 : ℕ) : ℝ)) ^ (e + 2) /
    ((t : ℝ) + ((e + 2 : ℕ) : ℝ) + 1) ^ 7 with hP
  have hP0 : 0 ≤ P := by positivity
  have hqp : q ^ (t + e) * q ^ (s + e) / (q * q) ≤ q ^ (t + s + e) / q := by
    rw [show q ^ (t + e) * q ^ (s + e) = q ^ (t + s + e) * q ^ e by
      rw [← pow_add, ← pow_add]; ring_nf]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc q ^ (t + s + e) * q ^ e * q ≤ q ^ (t + s + e) * q * q := by gcongr
      _ = q ^ (t + s + e) * (q * q) := by ring
  calc ((t + s).choose t : ℝ) * (q ^ (t + e) * ((t : ℝ) + e + 3) ^ 2 * Wt (t + (e + 2)) / q) *
        (q ^ (s + e) * (((s + e : ℕ) : ℝ) + 3) ^ 2 * Wt (s + (e + 2)) / q) =
      ((t : ℝ) + e + 3) ^ 2 * (((s + e : ℕ) : ℝ) + 3) ^ 2 *
        (q ^ (t + e) * q ^ (s + e) / (q * q)) *
        (((t + s).choose t : ℝ) * Wt (t + (e + 2)) * Wt (s + (e + 2))) := by ring
    _ ≤ ((t : ℝ) + e + 3) ^ 2 * (((t + s + e : ℕ) : ℝ) + 3) ^ 2 * (q ^ (t + s + e) / q) *
        ((2 * ((e + 2 : ℕ) : ℝ) + 2) ^ 7 * P * Wt (t + s + (e + 2))) := by
        gcongr; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Wt_nonneg _)) (Wt_nonneg _)
    _ = (2 * ((e + 2 : ℕ) : ℝ) + 2) ^ 7 * (((t : ℝ) + e + 3) ^ 2 * P) *
        (q ^ (t + s + e) * (((t + s + e : ℕ) : ℝ) + 3) ^ 2 * Wt (t + s + (e + 2)) / q) := by
        ring
    _ ≤ 2 ^ 21 * (1 / ((t : ℝ) + 1) ^ 2) *
        (q ^ (t + s + e) * (((t + s + e : ℕ) : ℝ) + 3) ^ 2 * Wt (t + s + (e + 2)) / q) := by
        gcongr
    _ = _ := by ring

theorem pt_A (hq : Big q) {e t s : ℕ} (he : e ≤ 1) (hts : t ≤ s) :
    ((t + s).choose t : ℝ) * Sq q (t + e) * Aq q (s + e) ≤
      (2 ^ 50 / ((t : ℝ) + 1) ^ 2 + 2 ^ 50 * (1 / q) ^ t + (if t + s ≤ 4 then 32 else 0)) *
        Aq q (t + s + e) := by
  have hq0 := hq.pos
  have hq1 := hq.one_le
  have hA1 := one_le_Aq hq0.le (t + s + e)
  have hC0 : (0 : ℝ) ≤ ((t + s).choose t : ℝ) := Nat.cast_nonneg _
  have hg1 : (0 : ℝ) ≤ 2 ^ 50 / ((t : ℝ) + 1) ^ 2 := by positivity
  have hg2 : (0 : ℝ) ≤ 2 ^ 50 * (1 / q) ^ t := by positivity
  have hg3 : (0 : ℝ) ≤ (if t + s ≤ 4 then 32 else 0) := by split_ifs <;> norm_num
  by_cases hs2 : s + e ≤ 2
  · have hts4 : t + s ≤ 4 := by omega
    rw [Sq_of_lt (by omega), mul_one]
    have hA2 : Aq q (s + e) ≤ 2 := Aq_le_two hq1 (by omega)
    have hC := choose_le_sixteen hts4
    simp only [hts4, ↓reduceIte]
    calc ((t + s).choose t : ℝ) * Aq q (s + e) ≤ 16 * 2 :=
          mul_le_mul hC hA2 (by linarith [one_le_Aq hq0.le (s + e)]) (by norm_num)
      _ = 32 * 1 := by norm_num
      _ ≤ (2 ^ 50 / ((t : ℝ) + 1) ^ 2 + 2 ^ 50 * (1 / q) ^ t + 32) * Aq q (t + s + e) :=
          mul_le_mul (by linarith) hA1 (by norm_num) (by positivity)
  · have hA : Aq q (s + e) ≤ (2 ^ 21 + 1) * hiq q (s + e) := Aq_le_hiq hq (by omega)
    have hAhi : hiq q (t + s + e) ≤ Aq q (t + s + e) := by unfold Aq; linarith
    have hhi0 := hiq_nonneg hq0.le (t + s + e)
    by_cases ht4 : t + e ≤ 4
    · rw [Sq_of_lt (by omega), mul_one]
      have hkey : ((t + s).choose t : ℝ) * hiq q (s + e) ≤
          2 ^ 21 * (1 / q) ^ t * hiq q (t + s + e) := by
        have h := choose_pow_Wt_single hq0 e e e 3 hts le_rfl
        unfold hiq
        refine h.trans ?_
        have hc := two_e_le he e (by omega)
        have : 0 ≤ (1 / q) ^ t * (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3) := by
          have := Wt_nonneg (t + s + e); positivity
        calc (2 * (e : ℝ) + 2) ^ 7 * (1 / q) ^ t * (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3) =
            (2 * (e : ℝ) + 2) ^ 7 * ((1 / q) ^ t * (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3)) :=
              by ring
          _ ≤ 2 ^ 21 * ((1 / q) ^ t * (q ^ (t + s + e) * Wt (t + s + e) / q ^ 3)) := by gcongr
          _ = _ := by ring
      calc ((t + s).choose t : ℝ) * Aq q (s + e) ≤
          ((t + s).choose t : ℝ) * ((2 ^ 21 + 1) * hiq q (s + e)) := by gcongr
        _ = (2 ^ 21 + 1) * (((t + s).choose t : ℝ) * hiq q (s + e)) := by ring
        _ ≤ (2 ^ 21 + 1) * (2 ^ 21 * (1 / q) ^ t * hiq q (t + s + e)) := by gcongr
        _ ≤ (2 ^ 50 * (1 / q) ^ t) * Aq q (t + s + e) := by
            have h1 : (2 : ℝ) ^ 21 + 1 ≤ 2 ^ 22 := by norm_num
            calc (2 ^ 21 + 1) * (2 ^ 21 * (1 / q) ^ t * hiq q (t + s + e)) ≤
                2 ^ 22 * (2 ^ 21 * (1 / q) ^ t * hiq q (t + s + e)) := by gcongr
              _ = 2 ^ 43 * (1 / q) ^ t * hiq q (t + s + e) := by ring
              _ ≤ 2 ^ 50 * (1 / q) ^ t * hiq q (t + s + e) := by gcongr <;> norm_num
              _ ≤ 2 ^ 50 * (1 / q) ^ t * Aq q (t + s + e) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hS : Sq q (t + e) ≤ 2 * hsq q (t + e) := Sq_le_hsq hq (by omega)
      have hkey := choose_hsq_hiq hq1 he hts (by omega)
      have hhs0 := hsq_nonneg hq0.le (t + e)
      have hhi1 := hiq_nonneg hq0.le (s + e)
      have hAs : 0 ≤ Aq q (s + e) := by linarith [one_le_Aq hq0.le (s + e)]
      calc ((t + s).choose t : ℝ) * Sq q (t + e) * Aq q (s + e) ≤
          ((t + s).choose t : ℝ) * (2 * hsq q (t + e)) * ((2 ^ 21 + 1) * hiq q (s + e)) := by
            gcongr
        _ = 2 * (2 ^ 21 + 1) * (((t + s).choose t : ℝ) * hsq q (t + e) * hiq q (s + e)) := by
            ring
        _ ≤ 2 * (2 ^ 21 + 1) * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hiq q (t + s + e)) := by gcongr
        _ ≤ 2 ^ 50 / ((t : ℝ) + 1) ^ 2 * Aq q (t + s + e) := by
            have h1 : 2 * ((2 : ℝ) ^ 21 + 1) * 2 ^ 21 ≤ 2 ^ 50 := by norm_num
            have h2 : 0 ≤ 1 / ((t : ℝ) + 1) ^ 2 := by positivity
            calc 2 * (2 ^ 21 + 1) * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hiq q (t + s + e)) =
                (2 * (2 ^ 21 + 1) * 2 ^ 21) * (1 / ((t : ℝ) + 1) ^ 2) * hiq q (t + s + e) := by
                  ring
              _ ≤ 2 ^ 50 * (1 / ((t : ℝ) + 1) ^ 2) * Aq q (t + s + e) := by gcongr
              _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem pt_S (hq : Big q) {e t s : ℕ} (he : e ≤ 1) (hts : t ≤ s) :
    ((t + s).choose t : ℝ) * Sq q (t + e) * Sq q (s + e) ≤
      (2 ^ 50 / ((t : ℝ) + 1) ^ 2 + 2 ^ 50 * (1 / q) ^ t + (if t + s ≤ 8 then 256 else 0)) *
        Sq q (t + s + e) := by
  have hq0 := hq.pos
  have hq1 := hq.one_le
  have hS1 := one_le_Sq hq0.le (t + s + e)
  have hC0 : (0 : ℝ) ≤ ((t + s).choose t : ℝ) := Nat.cast_nonneg _
  have hg1 : (0 : ℝ) ≤ 2 ^ 50 / ((t : ℝ) + 1) ^ 2 := by positivity
  have hg2 : (0 : ℝ) ≤ 2 ^ 50 * (1 / q) ^ t := by positivity
  have hg3 : (0 : ℝ) ≤ (if t + s ≤ 8 then 256 else 0) := by split_ifs <;> norm_num
  by_cases hs4 : s + e ≤ 4
  · have hts8 : t + s ≤ 8 := by omega
    rw [Sq_of_lt (by omega), Sq_of_lt (by omega), mul_one, mul_one]
    simp only [hts8, ↓reduceIte]
    calc ((t + s).choose t : ℝ) ≤ 256 * 1 := by rw [mul_one]; exact choose_le_256 hts8
      _ ≤ _ := mul_le_mul (by linarith) hS1 (by norm_num) (by positivity)
  · have hSs : Sq q (s + e) ≤ 2 * hsq q (s + e) := Sq_le_hsq hq (by omega)
    have hhs := hsq_nonneg hq0.le (t + s + e)
    have hShs : hsq q (t + s + e) ≤ Sq q (t + s + e) := by unfold Sq; linarith
    have hhs1 := hsq_nonneg hq0.le (s + e)
    by_cases ht4 : t + e ≤ 4
    · rw [Sq_of_lt (by omega), mul_one]
      have hkey := choose_hsq_single hq0 he hts (by omega)
      calc ((t + s).choose t : ℝ) * Sq q (s + e) ≤
          ((t + s).choose t : ℝ) * (2 * hsq q (s + e)) := by gcongr
        _ = 2 * (((t + s).choose t : ℝ) * hsq q (s + e)) := by ring
        _ ≤ 2 * (2 ^ 21 * (1 / q) ^ t * hsq q (t + s + e)) := by gcongr
        _ ≤ (2 ^ 50 * (1 / q) ^ t) * Sq q (t + s + e) := by
            calc 2 * (2 ^ 21 * (1 / q) ^ t * hsq q (t + s + e)) =
                2 ^ 22 * (1 / q) ^ t * hsq q (t + s + e) := by ring
              _ ≤ 2 ^ 50 * (1 / q) ^ t * Sq q (t + s + e) := by gcongr <;> norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hSt : Sq q (t + e) ≤ 2 * hsq q (t + e) := Sq_le_hsq hq (by omega)
      have hkey := choose_hsq_hsq hq1 he hts (by omega)
      have hhs0 := hsq_nonneg hq0.le (t + e)
      have hSs0 : 0 ≤ Sq q (s + e) := by linarith [one_le_Sq hq0.le (s + e)]
      calc ((t + s).choose t : ℝ) * Sq q (t + e) * Sq q (s + e) ≤
          ((t + s).choose t : ℝ) * (2 * hsq q (t + e)) * (2 * hsq q (s + e)) := by
            gcongr
        _ = 4 * (((t + s).choose t : ℝ) * hsq q (t + e) * hsq q (s + e)) := by ring
        _ ≤ 4 * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hsq q (t + s + e)) := by gcongr
        _ ≤ 2 ^ 50 / ((t : ℝ) + 1) ^ 2 * Sq q (t + s + e) := by
            have h2 : 0 ≤ 1 / ((t : ℝ) + 1) ^ 2 := by positivity
            calc 4 * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hsq q (t + s + e)) =
                2 ^ 23 * (1 / ((t : ℝ) + 1) ^ 2) * hsq q (t + s + e) := by ring
              _ ≤ 2 ^ 50 * (1 / ((t : ℝ) + 1) ^ 2) * Sq q (t + s + e) := by
                  gcongr <;> norm_num
              _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem hiq_le_succ (hq : Big q) (m : ℕ) : hiq q m ≤ hiq q (m + 1) := by
  have h1 := Wt_le_mul_succ m
  have h2 := hq.ge_128
  have hq0 := hq.pos
  have hW := Wt_nonneg (m + 1)
  unfold hiq
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc q ^ m * Wt m ≤ q ^ m * (128 * Wt (m + 1)) := by gcongr
    _ ≤ q ^ m * (q * Wt (m + 1)) := by gcongr
    _ = q ^ (m + 1) * Wt (m + 1) := by ring

theorem hiq_succ_le (hq : 0 < q) (m : ℕ) : hiq q (m + 1) ≤ q * ((m : ℝ) + 1) * hiq q m := by
  have h := Wt_succ_le m
  have hW := Wt_nonneg (m + 1)
  unfold hiq
  rw [pow_succ]
  calc q ^ m * q * Wt (m + 1) / q ^ 3 ≤ q ^ m * q * (((m : ℝ) + 1) * Wt m) / q ^ 3 := by gcongr
    _ = _ := by ring

theorem hsq_le_succ' (hq : 0 < q) (m : ℕ) : hsq q m ≤ 128 / q * hsq q (m + 1) := by
  by_cases hm : 5 ≤ m
  · rw [hsq_of_le hm, hsq_of_le (by omega)]
    have h1 := Wt_le_mul_succ (m + 2)
    have hW := Wt_nonneg (m + 2)
    have h3 : ((m : ℝ) + 3) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 3) ^ 2 := by push_cast; gcongr; linarith
    rw [show m + 1 + 2 = m + 2 + 1 by ring, pow_succ]
    calc q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) / q ≤
        q ^ m * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * (128 * Wt (m + 2 + 1)) / q := by gcongr
      _ = 128 / q * (q ^ m * q * (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * Wt (m + 2 + 1) / q) := by
          field_simp
  · rw [hsq_of_lt (by omega)]
    have := hsq_nonneg hq.le (m + 1)
    positivity

theorem one_add_inv_le_three_pow (k : ℕ) : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) ≤ 3 := by
  have h := one_add_inv_pow_le_three k
  have e : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by field_simp; ring
  rw [e]; exact h

/-- Changing `q` to `r q` with `r^N ≤ 3` multiplies the high part by at most three below
order `N + 3`. -/
theorem hiq_mul_le (hq : 0 < q) {r : ℝ} (hr : 1 ≤ r) {N n : ℕ} (hrN : r ^ N ≤ 3)
    (hn : n ≤ N + 3) : hiq (r * q) n ≤ 3 * hiq q n := by
  have hr0 : 0 < r := by linarith
  by_cases hn3 : 3 ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
    rw [hiq_add_three (by positivity), hiq_add_three hq, mul_pow]
    have h1 : r ^ n' ≤ 3 := (pow_le_pow_right₀ hr (by omega)).trans hrN
    have hW := Wt_nonneg (n' + 3)
    calc r ^ n' * q ^ n' * Wt (n' + 3) ≤ 3 * q ^ n' * Wt (n' + 3) := by gcongr
      _ = _ := by ring
  · unfold hiq
    have hW := Wt_nonneg n
    rw [mul_pow, mul_pow]
    have h1 : r ^ n ≤ r ^ 3 := pow_le_pow_right₀ hr (by omega)
    have h2 : 0 < r ^ 3 := by positivity
    have h3 : 0 < q ^ 3 := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc r ^ n * q ^ n * Wt n ≤ r ^ 3 * q ^ n * Wt n := by gcongr
      _ ≤ 3 * (q ^ n * Wt n / q ^ 3) * (r ^ 3 * q ^ 3) := by
          rw [show 3 * (q ^ n * Wt n / q ^ 3) * (r ^ 3 * q ^ 3) = 3 * (r ^ 3 * q ^ n * Wt n) by
            field_simp]
          have : 0 ≤ r ^ 3 * q ^ n * Wt n := by positivity
          linarith

theorem Aq_mul_le (hq : 0 < q) {r : ℝ} (hr : 1 ≤ r) {N n : ℕ} (hrN : r ^ N ≤ 3)
    (hn : n ≤ N + 3) : Aq (r * q) n ≤ 3 * Aq q n := by
  unfold Aq
  have := hiq_mul_le hq hr hrN hn
  have := hiq_nonneg hq.le n
  linarith

/-! ### Commutator bounds -/

theorem pt_comm1 (hq : Big q) {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    ((t + s).choose t : ℝ) * Sq q t * Aq q (s + 2) ≤
      (2 ^ 60 / ((t : ℝ) + 1) ^ 2 + 2 ^ 60 * (1 / q) ^ (t - 1)) *
        (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by
  have hq0 := hq.pos
  have hq1 := hq.one_le
  have hA : Aq q (s + 2) ≤ (2 ^ 21 + 1) * hiq q (s + 2) := Aq_le_hiq hq (by omega)
  have hhi := hiq_nonneg hq0.le (t + s + 1)
  have hAhi : hiq q (t + s + 1) ≤ Aq q (t + s + 1) := by unfold Aq; linarith
  have hk0 : (0 : ℝ) ≤ ((t + s : ℕ) : ℝ) + 1 := by positivity
  have hk2 : ((t + s : ℕ) : ℝ) + 2 ≤ 2 * (((t + s : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) ≤ ((t + s : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have hsucc := hiq_succ_le hq0 (t + s + 1)
  have hg1 : (0 : ℝ) ≤ 2 ^ 60 / ((t : ℝ) + 1) ^ 2 := by positivity
  have hg2 : (0 : ℝ) ≤ 2 ^ 60 * (1 / q) ^ (t - 1) := by positivity
  have hAp : 0 ≤ Aq q (t + s + 1) := by linarith
  -- `hiq (t+s+2) ≤ q (k+2) hiq (t+s+1)`
  have hcast2 : ((t + s + 1 : ℕ) : ℝ) + 1 = ((t + s : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hcast2, show t + s + 1 + 1 = t + s + 2 by ring] at hsucc
  by_cases ht4 : t ≤ 4
  · rw [Sq_of_lt (by omega), mul_one]
    have h1 : ((t + s).choose t : ℝ) * hiq q (s + 2) ≤ 2 ^ 21 * (1 / q) ^ t * hiq q (t + s + 2) := by
      have h := choose_pow_Wt_single hq0 2 2 2 3 hts le_rfl
      unfold hiq
      have : 0 ≤ (1 / q) ^ t * (q ^ (t + s + 2) * Wt (t + s + 2) / q ^ 3) := by
        have := Wt_nonneg (t + s + 2); positivity
      refine h.trans ?_
      calc (2 * ((2 : ℕ) : ℝ) + 2) ^ 7 * (1 / q) ^ t * (q ^ (t + s + 2) * Wt (t + s + 2) / q ^ 3) =
          (2 * ((2 : ℕ) : ℝ) + 2) ^ 7 * ((1 / q) ^ t * (q ^ (t + s + 2) * Wt (t + s + 2) / q ^ 3)) :=
            by ring
        _ ≤ 2 ^ 21 * ((1 / q) ^ t * (q ^ (t + s + 2) * Wt (t + s + 2) / q ^ 3)) := by
            gcongr; norm_num
        _ = _ := by ring
    have hqt : (1 / q) ^ t * q = (1 / q) ^ (t - 1) := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel]; field_simp
    have hpow0 : (0 : ℝ) ≤ (1 / q) ^ t := by positivity
    calc ((t + s).choose t : ℝ) * Aq q (s + 2) ≤
        ((t + s).choose t : ℝ) * ((2 ^ 21 + 1) * hiq q (s + 2)) := by gcongr
      _ = (2 ^ 21 + 1) * (((t + s).choose t : ℝ) * hiq q (s + 2)) := by ring
      _ ≤ (2 ^ 21 + 1) * (2 ^ 21 * (1 / q) ^ t * (q * (((t + s : ℕ) : ℝ) + 2) *
          hiq q (t + s + 1))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hsucc (by positivity)))
            (by norm_num)
      _ = (2 ^ 21 + 1) * 2 ^ 21 * ((1 / q) ^ t * q) * (((t + s : ℕ) : ℝ) + 2) *
          hiq q (t + s + 1) := by ring
      _ ≤ 2 ^ 44 * (1 / q) ^ (t - 1) * (2 * (((t + s : ℕ) : ℝ) + 1)) * Aq q (t + s + 1) := by
          rw [hqt]
          have h44 : ((2 : ℝ) ^ 21 + 1) * 2 ^ 21 ≤ 2 ^ 44 := by norm_num
          gcongr
      _ ≤ (2 ^ 60 * (1 / q) ^ (t - 1)) * (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by
          have : (0 : ℝ) ≤ (1 / q) ^ (t - 1) := by positivity
          have e : 2 ^ 44 * (1 / q) ^ (t - 1) * (2 * (((t + s : ℕ) : ℝ) + 1)) * Aq q (t + s + 1) =
              (2 ^ 45 * (1 / q) ^ (t - 1)) * (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by ring
          rw [e]; gcongr <;> norm_num
      _ ≤ _ := by gcongr; linarith
  · have hS : Sq q t ≤ 2 * hsq q t := Sq_le_hsq hq (by omega)
    have hs1 := hsq_le_succ' hq0 t
    have hkey := choose_hsq_hiq hq1 (e := 1) (t := t) (s := s + 1) le_rfl (by omega) (by omega)
    have hch : ((t + s).choose t : ℝ) ≤ ((t + (s + 1)).choose t : ℝ) := by
      exact_mod_cast Nat.choose_le_choose t (by omega)
    have hhs0 := hsq_nonneg hq0.le (t + 1)
    have hhi2 := hiq_nonneg hq0.le (s + 1 + 1)
    have hAs : 0 ≤ Aq q (s + 2) := by linarith [one_le_Aq hq0.le (s + 2)]
    rw [show t + (s + 1) + 1 = t + s + 2 by ring, show s + 1 + 1 = s + 2 by ring] at hkey
    have hpoly : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) ^ 2 := by positivity
    have hS' : Sq q t ≤ 2 * (128 / q * hsq q (t + 1)) := hS.trans (by linarith [hs1])
    have hSt0 : 0 ≤ Sq q t := by linarith [one_le_Sq hq0.le t]
    have hX0 : 0 ≤ ((t + (s + 1)).choose t : ℝ) * (2 * (128 / q * hsq q (t + 1))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hhs0))
    calc ((t + s).choose t : ℝ) * Sq q t * Aq q (s + 2) ≤
        ((t + (s + 1)).choose t : ℝ) * (2 * (128 / q * hsq q (t + 1))) *
          ((2 ^ 21 + 1) * hiq q (s + 2)) :=
          mul_le_mul (mul_le_mul hch hS' hSt0 (Nat.cast_nonneg _)) hA hAs hX0
      _ = 2 * 128 / q * (2 ^ 21 + 1) *
          (((t + (s + 1)).choose t : ℝ) * hsq q (t + 1) * hiq q (s + 2)) := by ring
      _ ≤ 2 * 128 / q * (2 ^ 21 + 1) * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 * hiq q (t + s + 2)) := by
          gcongr
      _ ≤ 2 * 128 / q * (2 ^ 21 + 1) * (2 ^ 21 / ((t : ℝ) + 1) ^ 2 *
          (q * (((t + s : ℕ) : ℝ) + 2) * hiq q (t + s + 1))) := by gcongr
      _ = 2 * 128 * (2 ^ 21 + 1) * 2 ^ 21 * (1 / ((t : ℝ) + 1) ^ 2) *
          (((t + s : ℕ) : ℝ) + 2) * hiq q (t + s + 1) := by field_simp
      _ ≤ 2 ^ 59 * (1 / ((t : ℝ) + 1) ^ 2) * (2 * (((t + s : ℕ) : ℝ) + 1)) *
          Aq q (t + s + 1) := by gcongr; norm_num
      _ = (2 ^ 60 / ((t : ℝ) + 1) ^ 2) * (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by ring
      _ ≤ _ := by gcongr; linarith

theorem pt_comm2 (hq : Big q) {t s : ℕ} (hts : t < s) :
    ((t + s).choose t : ℝ) * Aq q s * Sq q (t + 2) ≤
      (2 ^ 60 + 2 ^ 60 * (1 / q) ^ t * (((t + s : ℕ) : ℝ) + 1) +
        (if t + s ≤ 3 then 16 else 0)) * Aq q (t + s + 1) := by
  have hq0 := hq.pos
  have hq1 := hq.one_le
  have hA1 := one_le_Aq hq0.le (t + s + 1)
  have hAp : 0 ≤ Aq q (t + s + 1) := by linarith
  have hk0 : (0 : ℝ) ≤ ((t + s : ℕ) : ℝ) + 1 := by positivity
  have hg2 : (0 : ℝ) ≤ 2 ^ 60 * (1 / q) ^ t * (((t + s : ℕ) : ℝ) + 1) := by positivity
  have hg3 : (0 : ℝ) ≤ (if t + s ≤ 3 then 16 else 0) := by split_ifs <;> norm_num
  have hC0 : (0 : ℝ) ≤ ((t + s).choose t : ℝ) := Nat.cast_nonneg _
  have hhi := hiq_nonneg hq0.le (t + s + 1)
  have hAhi : hiq q (t + s + 1) ≤ Aq q (t + s + 1) := by unfold Aq; linarith
  by_cases hs2 : s ≤ 2
  · have h3 : t + s ≤ 3 := by omega
    rw [Sq_of_lt (by omega), mul_one]
    have hA2 : Aq q s ≤ 2 := Aq_le_two hq1 (by omega)
    have hC : ((t + s).choose t : ℝ) ≤ 8 := by
      have h1 := Nat.choose_le_two_pow (t + s) t
      have h2 : 2 ^ (t + s) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
      exact_mod_cast h1.trans h2
    simp only [h3, ↓reduceIte]
    calc ((t + s).choose t : ℝ) * Aq q s ≤ 8 * 2 :=
          mul_le_mul hC hA2 (by linarith [one_le_Aq hq0.le s]) (by norm_num)
      _ = 16 * 1 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hA1 (by norm_num) (by positivity)
  · have hA : Aq q s ≤ (2 ^ 21 + 1) * hiq q s := Aq_le_hiq hq (by omega)
    have hhs := hiq_nonneg hq0.le s
    by_cases ht2 : t + 2 ≤ 4
    · rw [Sq_of_lt (by omega), mul_one]
      have h1 : ((t + s).choose t : ℝ) * hiq q s ≤ 2 ^ 7 * (1 / q) ^ t * hiq q (t + s) := by
        have h := choose_pow_Wt_single hq0 0 0 0 3 hts.le le_rfl
        simp only [Nat.add_zero, Nat.cast_zero, mul_zero, zero_add] at h
        unfold hiq
        refine h.trans (le_of_eq ?_)
        norm_num
      have h2 := hiq_le_succ hq (t + s)
      have hp : (0 : ℝ) ≤ (1 / q) ^ t := by positivity
      have hk1 : (1 : ℝ) ≤ ((t + s : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((t + s : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      calc ((t + s).choose t : ℝ) * Aq q s ≤ ((t + s).choose t : ℝ) * ((2 ^ 21 + 1) * hiq q s) := by
            gcongr
        _ = (2 ^ 21 + 1) * (((t + s).choose t : ℝ) * hiq q s) := by ring
        _ ≤ (2 ^ 21 + 1) * (2 ^ 7 * (1 / q) ^ t * hiq q (t + s + 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (by norm_num)
        _ ≤ 2 ^ 60 * (1 / q) ^ t * (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by
            calc (2 ^ 21 + 1) * (2 ^ 7 * (1 / q) ^ t * hiq q (t + s + 1)) =
                ((2 ^ 21 + 1) * 2 ^ 7 * (1 / q) ^ t) * 1 * hiq q (t + s + 1) := by ring
              _ ≤ (2 ^ 60 * (1 / q) ^ t) * (((t + s : ℕ) : ℝ) + 1) * Aq q (t + s + 1) := by
                  gcongr; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hAp
    · have hS : Sq q (t + 2) ≤ 2 * hsq q (t + 2) := Sq_le_hsq hq (by omega)
      have hhs2 := hsq_nonneg hq0.le (t + 2)
      rw [hsq_of_le (by omega)] at hS hhs2
      have hpair := choose_Wt_pair t s 4 0 1 hts.le (by norm_num)
      simp only [Nat.add_zero] at hpair
      have hpoly : ((t : ℝ) + 5) ^ 2 * (((t : ℝ) + ((4 : ℕ) : ℝ)) ^ 4 /
          ((t : ℝ) + ((4 : ℕ) : ℝ) + 1) ^ 7) ≤ 1 := by
        push_cast
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        rw [mul_div_assoc', div_le_one (by positivity)]
        have h1 : ((t : ℝ) + 4) ^ 4 ≤ ((t : ℝ) + 5) ^ 4 := by gcongr; linarith
        calc ((t : ℝ) + 5) ^ 2 * ((t : ℝ) + 4) ^ 4 ≤ ((t : ℝ) + 5) ^ 2 * ((t : ℝ) + 5) ^ 4 := by
              gcongr
          _ ≤ ((t : ℝ) + 5) ^ 2 * ((t : ℝ) + 5) ^ 4 * ((t : ℝ) + 5) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
          _ = ((t : ℝ) + 4 + 1) ^ 7 := by ring
      have hW := Wt_nonneg (t + s + 1)
      have hcast : ((t + 2 : ℕ) : ℝ) + 3 = (t : ℝ) + 5 := by push_cast; ring
      rw [hcast, show t + 2 + 2 = t + 4 by ring] at hS
      set P := ((t : ℝ) + ((4 : ℕ) : ℝ)) ^ 4 / ((t : ℝ) + ((4 : ℕ) : ℝ) + 1) ^ 7 with hP
      have hP0 : 0 ≤ P := by positivity
      have hk1 : (1 : ℝ) ≤ ((t + s : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((t + s : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
      calc ((t + s).choose t : ℝ) * Aq q s * Sq q (t + 2) ≤
          ((t + s).choose t : ℝ) * ((2 ^ 21 + 1) * hiq q s) *
            (2 * (q ^ (t + 2) * ((t : ℝ) + 5) ^ 2 * Wt (t + 4) / q)) := by
            have : 0 ≤ (2 ^ 21 + 1) * hiq q s := by positivity
            have hSt0 : 0 ≤ Sq q (t + 2) := by linarith [one_le_Sq hq0.le (t + 2)]
            gcongr
        _ = 2 * (2 ^ 21 + 1) * ((t : ℝ) + 5) ^ 2 * (q ^ (t + 2) * q ^ s / (q * q ^ 3)) *
            (((t + s).choose t : ℝ) * Wt (t + 4) * Wt s) := by unfold hiq; ring
        _ ≤ 2 * (2 ^ 21 + 1) * ((t : ℝ) + 5) ^ 2 * (q ^ (t + s + 1) / q ^ 3) *
            ((2 * ((1 : ℕ) : ℝ) + 2) ^ 7 * P * Wt (t + s + 1)) := by
            have hqq : q ^ (t + 2) * q ^ s / (q * q ^ 3) = q ^ (t + s + 1) / q ^ 3 := by
              rw [← pow_add, show t + 2 + s = t + s + 1 + 1 by ring, pow_succ]; field_simp
            rw [hqq]
            exact mul_le_mul_of_nonneg_left hpair (by positivity)
        _ = 2 * (2 ^ 21 + 1) * (2 * ((1 : ℕ) : ℝ) + 2) ^ 7 * (((t : ℝ) + 5) ^ 2 * P) *
            hiq q (t + s + 1) := by unfold hiq; ring
        _ ≤ 2 * (2 ^ 21 + 1) * (2 * ((1 : ℕ) : ℝ) + 2) ^ 7 * 1 * hiq q (t + s + 1) := by gcongr
        _ ≤ 2 ^ 60 * Aq q (t + s + 1) := by
            have : 2 * ((2 : ℝ) ^ 21 + 1) * (2 * ((1 : ℕ) : ℝ) + 2) ^ 7 * 1 ≤ 2 ^ 60 := by norm_num
            gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hAp

end Conv

/-! ### Summation lemmas -/

theorem sum_inv_sq_le (n : ℕ) : ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
    fun i => by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
  calc ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2
      ≤ ∑ i ∈ range n, 2 * (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) :=
        sum_le_sum fun i _ => by
          have := h i; push_cast; ring_nf at this ⊢; linarith
    _ = 2 * (1 / ((0 : ℕ) + 1 : ℝ) - 1 / ((n : ℝ) + 1)) := by
        rw [← mul_sum, sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) n]
    _ ≤ 2 := by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        simp only [Nat.cast_zero, zero_add, div_one]; linarith

theorem sum_inv_pow_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) : ∑ i ∈ range n, (1 / q) ^ i ≤ 2 := by
  have h1 : 0 ≤ 1 / q := by positivity
  have h2 : 1 / q ≤ 1 / 2 := by gcongr
  calc ∑ i ∈ range n, (1 / q) ^ i ≤ ∑ i ∈ range n, (1 / (2 : ℝ)) ^ i :=
        sum_le_sum fun i _ => pow_le_pow_left₀ h1 h2 i
    _ ≤ 2 := sum_geometric_two_le n

/-- Summing a majorant evaluated at the smaller of the two indices `i`, `n - i`. -/
theorem sum_range_min_le {n : ℕ} (g : ℕ → ℝ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ range (n + 1), f i ≤ g i + g (n - i)) :
    ∑ i ∈ range (n + 1), f i ≤ 2 * ∑ i ∈ range (n + 1), g i := by
  calc ∑ i ∈ range (n + 1), f i ≤ ∑ i ∈ range (n + 1), (g i + g (n - i)) := sum_le_sum hf
    _ = ∑ i ∈ range (n + 1), g i + ∑ i ∈ range (n + 1), g (n + 1 - 1 - i) := by
        rw [sum_add_distrib]; rfl
    _ = 2 * ∑ i ∈ range (n + 1), g i := by rw [sum_range_reflect g (n + 1)]; ring


/-! ### Summed convolution bounds -/

section Summed

variable {q : ℝ}

theorem sum_g_le (hq : 2 ≤ q) {K c Z : ℝ} (hK : 0 ≤ K) (hZ : 0 ≤ Z) (n : ℕ) :
    ∑ i ∈ range n, (K / ((i : ℝ) + 1) ^ 2 + K * (1 / q) ^ i + c) * Z ≤
      (4 * K + n * c) * Z := by
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hZ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h1 : ∑ i ∈ range n, K / ((i : ℝ) + 1) ^ 2 ≤ 2 * K := by
    calc ∑ i ∈ range n, K / ((i : ℝ) + 1) ^ 2 = K * ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ K * 2 := by gcongr; exact sum_inv_sq_le n
      _ = 2 * K := by ring
  have h2 : ∑ i ∈ range n, K * (1 / q) ^ i ≤ 2 * K := by
    rw [← Finset.mul_sum]
    have := sum_inv_pow_le hq n
    nlinarith
  linarith

/-- **Convolution bound for `L²` majorants** (closure of controlled functions under products,
at shift `e ≤ 1`). -/
theorem conv_A (hq : Big q) {e : ℕ} (he : e ≤ 1) (j : ℕ) :
    ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
      (if 2 * i ≤ j then Sq q (i + e) * Aq q (j - i + e) else Aq q (i + e) * Sq q (j - i + e)) ≤
    2 ^ 55 * Aq q (j + e) := by
  have hq0 := hq.pos
  have hA0 : 0 ≤ Aq q (j + e) := by linarith [one_le_Aq hq0.le (j + e)]
  set c : ℝ := if j ≤ 4 then 32 else 0 with hc
  set g : ℕ → ℝ := fun n => (2 ^ 50 / ((n : ℝ) + 1) ^ 2 + 2 ^ 50 * (1 / q) ^ n + c) *
    Aq q (j + e) with hg
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> norm_num
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; have : (0 : ℝ) ≤ 1 / q := by positivity
    positivity
  refine (sum_range_min_le g _ fun i hi => ?_).trans ?_
  · have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with h
    · have h1 := pt_A hq he (t := i) (s := j - i) (by omega)
      rw [Nat.add_sub_cancel' hij] at h1
      calc (j.choose i : ℝ) * (Sq q (i + e) * Aq q (j - i + e)) =
          (j.choose i : ℝ) * Sq q (i + e) * Aq q (j - i + e) := by ring
        _ ≤ g i := h1
        _ ≤ g i + g (j - i) := le_add_of_nonneg_right (hg0 _)
    · have h1 := pt_A hq he (t := j - i) (s := i) (by omega)
      rw [Nat.sub_add_cancel hij, Nat.choose_symm hij] at h1
      calc (j.choose i : ℝ) * (Aq q (i + e) * Sq q (j - i + e)) =
          (j.choose i : ℝ) * Sq q (j - i + e) * Aq q (i + e) := by ring
        _ ≤ g (j - i) := h1
        _ ≤ g i + g (j - i) := le_add_of_nonneg_left (hg0 _)
  · have h := sum_g_le hq.two_le (K := 2 ^ 50) (c := c) (by norm_num) hA0 (j + 1)
    have hjc : ((j + 1 : ℕ) : ℝ) * c ≤ 160 := by
      rw [hc]; split_ifs with hj
      · have : (j : ℝ) ≤ 4 := by exact_mod_cast hj
        push_cast; linarith
      · simp
    calc 2 * ∑ n ∈ range (j + 1), g n ≤ 2 * ((4 * 2 ^ 50 + ((j + 1 : ℕ) : ℝ) * c) * Aq q (j + e)) :=
          by gcongr
      _ ≤ 2 * ((4 * 2 ^ 50 + 160) * Aq q (j + e)) := by gcongr
      _ ≤ 2 ^ 55 * Aq q (j + e) := by nlinarith

/-- **Convolution bound for sup majorants.** -/
theorem conv_S (hq : Big q) {e : ℕ} (he : e ≤ 1) (j : ℕ) :
    ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (Sq q (i + e) * Sq q (j - i + e)) ≤
      2 ^ 55 * Sq q (j + e) := by
  have hq0 := hq.pos
  have hS0 : 0 ≤ Sq q (j + e) := by linarith [one_le_Sq hq0.le (j + e)]
  set c : ℝ := if j ≤ 8 then 256 else 0 with hc
  set g : ℕ → ℝ := fun n => (2 ^ 50 / ((n : ℝ) + 1) ^ 2 + 2 ^ 50 * (1 / q) ^ n + c) *
    Sq q (j + e) with hg
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> norm_num
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; have : (0 : ℝ) ≤ 1 / q := by positivity
    positivity
  refine (sum_range_min_le g _ fun i hi => ?_).trans ?_
  · have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : 2 * i ≤ j
    · have h1 := pt_S hq he (t := i) (s := j - i) (by omega)
      rw [Nat.add_sub_cancel' hij] at h1
      calc (j.choose i : ℝ) * (Sq q (i + e) * Sq q (j - i + e)) =
          (j.choose i : ℝ) * Sq q (i + e) * Sq q (j - i + e) := by ring
        _ ≤ g i := h1
        _ ≤ g i + g (j - i) := le_add_of_nonneg_right (hg0 _)
    · have h1 := pt_S hq he (t := j - i) (s := i) (by omega)
      rw [Nat.sub_add_cancel hij, Nat.choose_symm hij] at h1
      calc (j.choose i : ℝ) * (Sq q (i + e) * Sq q (j - i + e)) =
          (j.choose i : ℝ) * Sq q (j - i + e) * Sq q (i + e) := by ring
        _ ≤ g (j - i) := h1
        _ ≤ g i + g (j - i) := le_add_of_nonneg_left (hg0 _)
  · have h := sum_g_le hq.two_le (K := 2 ^ 50) (c := c) (by norm_num) hS0 (j + 1)
    have hjc : ((j + 1 : ℕ) : ℝ) * c ≤ 2304 := by
      rw [hc]; split_ifs with hj
      · have : (j : ℝ) ≤ 8 := by exact_mod_cast hj
        push_cast; linarith
      · simp
    calc 2 * ∑ n ∈ range (j + 1), g n ≤ 2 * ((4 * 2 ^ 50 + ((j + 1 : ℕ) : ℝ) * c) * Sq q (j + e)) :=
          by gcongr
      _ ≤ 2 * ((4 * 2 ^ 50 + 2304) * Sq q (j + e)) := by gcongr
      _ ≤ 2 ^ 55 * Sq q (j + e) := by nlinarith

/-- **Commutator convolution bound**: the derivatives of `[∂_l, a] ∂²u` (sup on the factor with
fewer derivatives, at least one derivative on `a`) are at most `C (k+1) Aq(k+1)`. -/
theorem conv_comm (hq : Big q) (k : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (if i = 0 then 0 else
      (if 2 * i ≤ k then Sq q i * Aq q (k - i + 2) else Aq q i * Sq q (k - i + 2))) ≤
    2 ^ 66 * (((k : ℝ) + 1) * Aq q (k + 1)) := by
  have hq0 := hq.pos
  have hA0 : 0 ≤ Aq q (k + 1) := by linarith [one_le_Aq hq0.le (k + 1)]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  set c : ℝ := if k ≤ 3 then 16 else 0 with hc
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> norm_num
  -- the two families of majorants
  set g : ℕ → ℝ := fun n => (2 ^ 60 / ((n : ℝ) + 1) ^ 2 + 2 ^ 60 * (1 / q) ^ (n - 1) +
    2 ^ 60 * (1 / q) ^ n) * (((k : ℝ) + 1) * Aq q (k + 1)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; have : (0 : ℝ) ≤ 1 / q := by positivity
    positivity
  have hpt : ∀ i ∈ range (k + 1), (k.choose i : ℝ) * (if i = 0 then 0 else
      (if 2 * i ≤ k then Sq q i * Aq q (k - i + 2) else Aq q i * Sq q (k - i + 2))) ≤
      g i + g (k - i) + (2 ^ 60 + c) * Aq q (k + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrest : 0 ≤ (2 ^ 60 + c) * Aq q (k + 1) := by positivity
    split_ifs with h0 h
    · simp only [mul_zero]; linarith [hg0 i, hg0 (k - i)]
    · have h1 := pt_comm1 hq (t := i) (s := k - i) (by omega) (by omega)
      rw [Nat.add_sub_cancel' hik] at h1
      have h2 : (k.choose i : ℝ) * (Sq q i * Aq q (k - i + 2)) ≤ g i := by
        calc (k.choose i : ℝ) * (Sq q i * Aq q (k - i + 2)) =
            (k.choose i : ℝ) * Sq q i * Aq q (k - i + 2) := by ring
          _ ≤ (2 ^ 60 / ((i : ℝ) + 1) ^ 2 + 2 ^ 60 * (1 / q) ^ (i - 1)) * ((k : ℝ) + 1) *
              Aq q (k + 1) := h1
          _ ≤ g i := by
              simp only [hg]
              have : 0 ≤ 2 ^ 60 * (1 / q) ^ i := by positivity
              have hp : 0 ≤ ((k : ℝ) + 1) * Aq q (k + 1) := by positivity
              nlinarith
      linarith [hg0 (k - i)]
    · have hlt : k - i < i := by omega
      have h1 := pt_comm2 hq (t := k - i) (s := i) hlt
      rw [Nat.sub_add_cancel hik, Nat.choose_symm hik] at h1
      have hci : (if k ≤ 3 then (16 : ℝ) else 0) = c := rfl
      rw [hci] at h1
      have h2 : 2 ^ 60 * (1 / q) ^ (k - i) * ((k : ℝ) + 1) * Aq q (k + 1) ≤ g (k - i) := by
        simp only [hg]
        have : 0 ≤ 2 ^ 60 / (((k - i : ℕ) : ℝ) + 1) ^ 2 + 2 ^ 60 * (1 / q) ^ (k - i - 1) := by
          positivity
        have hp : 0 ≤ ((k : ℝ) + 1) * Aq q (k + 1) := by positivity
        nlinarith
      calc (k.choose i : ℝ) * (Aq q i * Sq q (k - i + 2)) =
          (k.choose (k - i) : ℝ) * Aq q i * Sq q (k - i + 2) := by rw [Nat.choose_symm hik]; ring
        _ ≤ (2 ^ 60 + 2 ^ 60 * (1 / q) ^ (k - i) * ((k : ℝ) + 1) + c) * Aq q (k + 1) := by
            rw [Nat.choose_symm hik]; exact h1
        _ = 2 ^ 60 * (1 / q) ^ (k - i) * ((k : ℝ) + 1) * Aq q (k + 1) +
            (2 ^ 60 + c) * Aq q (k + 1) := by ring
        _ ≤ g i + g (k - i) + (2 ^ 60 + c) * Aq q (k + 1) := by linarith [hg0 i]
  calc ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (if i = 0 then 0 else
        (if 2 * i ≤ k then Sq q i * Aq q (k - i + 2) else Aq q i * Sq q (k - i + 2))) ≤
      ∑ i ∈ range (k + 1), (g i + g (k - i) + (2 ^ 60 + c) * Aq q (k + 1)) := sum_le_sum hpt
    _ = (∑ i ∈ range (k + 1), g i + ∑ i ∈ range (k + 1), g (k + 1 - 1 - i)) +
        ((k : ℝ) + 1) * ((2 ^ 60 + c) * Aq q (k + 1)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        push_cast; rfl
    _ = 2 * ∑ i ∈ range (k + 1), g i + ((k : ℝ) + 1) * ((2 ^ 60 + c) * Aq q (k + 1)) := by
        rw [sum_range_reflect g (k + 1)]; ring
    _ ≤ 2 ^ 66 * (((k : ℝ) + 1) * Aq q (k + 1)) := by
        have hsum : ∑ i ∈ range (k + 1), g i ≤ 2 ^ 63 * (((k : ℝ) + 1) * Aq q (k + 1)) := by
          have hZ : 0 ≤ ((k : ℝ) + 1) * Aq q (k + 1) := by positivity
          have h1 : ∑ i ∈ range (k + 1), (1 / q) ^ (i - 1) ≤ 3 := by
            rw [Finset.sum_range_succ']
            simp only [Nat.add_sub_cancel, Nat.zero_sub, pow_zero]
            linarith [sum_inv_pow_le hq.two_le k]
          have h2 : ∑ i ∈ range (k + 1), 2 ^ 60 / ((i : ℝ) + 1) ^ 2 ≤ 2 ^ 61 := by
            calc ∑ i ∈ range (k + 1), 2 ^ 60 / ((i : ℝ) + 1) ^ 2 =
                2 ^ 60 * ∑ i ∈ range (k + 1), 1 / ((i : ℝ) + 1) ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ 2 ^ 60 * 2 := by gcongr; exact sum_inv_sq_le _
              _ = 2 ^ 61 := by norm_num
          have h3 := sum_inv_pow_le hq.two_le (k + 1)
          simp only [hg]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_right _ hZ
          nlinarith
        have hc16 : c ≤ 16 := by rw [hc]; split_ifs <;> norm_num
        have hA1 := one_le_Aq hq0.le (k + 1)
        nlinarith [mul_nonneg hk0 hA0]

end Summed

/-! ### Sobolev transfer and absorption -/

/-- **Sup majorant from three consecutive `L²` majorants** at the enlarged parameter
`q (m+3)/(m+2)`. -/
theorem sobolev_transfer {q : ℝ} (hq : Big q) {m : ℕ} (hm : 5 ≤ m) :
    ((m : ℝ) + 3) ^ 2 * q ^ 2 * Aq (((m : ℝ) + 3) / ((m : ℝ) + 2) * q) m +
      ((m : ℝ) + 3) * q * Aq (((m : ℝ) + 3) / ((m : ℝ) + 2) * q) (m + 1) +
      Aq (((m : ℝ) + 3) / ((m : ℝ) + 2) * q) (m + 2) ≤ 2 ^ 60 * hsq q m := by
  have hq0 := hq.pos
  set r : ℝ := ((m : ℝ) + 3) / ((m : ℝ) + 2) with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by positivity)]; linarith
  have hrN : r ^ (m + 2) ≤ 3 := by
    have h := one_add_inv_le_three_pow (m + 1)
    push_cast at h
    rw [hr]; convert h using 2; ring
  have hrq : Big (r * q) := hq.mono (le_mul_of_one_le_left hq0.le hr1)
  have hrq0 : 0 < r * q := hrq.pos
  have bound : ∀ n, 3 ≤ n → n ≤ m + 2 → Aq (r * q) n ≤ 3 * (2 ^ 21 + 1) * hiq q n := by
    intro n hn3 hn
    have h1 := Aq_le_hiq hrq hn3
    have h2 := hiq_mul_le hq0 hr1 hrN (by omega : n ≤ m + 2 + 3)
    calc Aq (r * q) n ≤ (2 ^ 21 + 1) * hiq (r * q) n := h1
      _ ≤ (2 ^ 21 + 1) * (3 * hiq q n) := by gcongr
      _ = 3 * (2 ^ 21 + 1) * hiq q n := by ring
  have b0 := bound m (by omega) (by omega)
  have b1 := bound (m + 1) (by omega) (by omega)
  have b2 := bound (m + 2) (by omega) le_rfl
  rw [hsq_of_le hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
  have e0 : hiq q (n + 5) = q ^ (n + 2) * Wt (n + 5) := by
    rw [show n + 5 = (n + 2) + 3 by ring]; exact hiq_add_three hq0 (n + 2)
  have e1 : hiq q (n + 5 + 1) = q ^ (n + 3) * Wt (n + 5 + 1) := by
    rw [show n + 5 + 1 = (n + 3) + 3 by ring]; exact hiq_add_three hq0 (n + 3)
  have e2 : hiq q (n + 5 + 2) = q ^ (n + 4) * Wt (n + 5 + 2) := by
    rw [show n + 5 + 2 = (n + 4) + 3 by ring]; exact hiq_add_three hq0 (n + 4)
  rw [e0] at b0; rw [e1] at b1; rw [e2] at b2
  have w1 := Wt_le_mul_succ (n + 5)
  have w2 := Wt_le_mul_succ (n + 5 + 1)
  have hW2 := Wt_nonneg (n + 5 + 2)
  have hW1 := Wt_nonneg (n + 5 + 1)
  have hW0 := Wt_nonneg (n + 5)
  set M3 : ℝ := ((n + 5 : ℕ) : ℝ) + 3 with hM3
  have hM3' : 1 ≤ M3 := by rw [hM3]; push_cast; linarith
  have hqn : 0 < q ^ (n + 4) := by positivity
  have key : M3 ^ 2 * q ^ 2 * (q ^ (n + 2) * Wt (n + 5)) + M3 * q * (q ^ (n + 3) * Wt (n + 5 + 1)) +
      q ^ (n + 4) * Wt (n + 5 + 2) ≤ (2 ^ 14 + 2 ^ 7 + 1) * (q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2)) := by
    have ea : M3 ^ 2 * q ^ 2 * (q ^ (n + 2) * Wt (n + 5)) = q ^ (n + 4) * M3 ^ 2 * Wt (n + 5) := by
      ring
    have eb : M3 * q * (q ^ (n + 3) * Wt (n + 5 + 1)) = q ^ (n + 4) * M3 * Wt (n + 5 + 1) := by ring
    rw [ea, eb]
    have hM : M3 ≤ M3 ^ 2 := by nlinarith
    have ha : Wt (n + 5) ≤ 2 ^ 14 * Wt (n + 5 + 2) := by
      calc Wt (n + 5) ≤ 128 * Wt (n + 5 + 1) := w1
        _ ≤ 128 * (128 * Wt (n + 5 + 1 + 1)) := by gcongr
        _ = 2 ^ 14 * Wt (n + 5 + 2) := by rw [show n + 5 + 1 + 1 = n + 5 + 2 by ring]; ring
    have hb : Wt (n + 5 + 1) ≤ 2 ^ 7 * Wt (n + 5 + 2) := by
      calc Wt (n + 5 + 1) ≤ 128 * Wt (n + 5 + 1 + 1) := w2
        _ = 2 ^ 7 * Wt (n + 5 + 2) := by norm_num
    have t1 : q ^ (n + 4) * M3 ^ 2 * Wt (n + 5) ≤ q ^ (n + 4) * M3 ^ 2 * (2 ^ 14 * Wt (n + 5 + 2)) := by
      gcongr
    have t2 : q ^ (n + 4) * M3 * Wt (n + 5 + 1) ≤ q ^ (n + 4) * M3 ^ 2 * (2 ^ 7 * Wt (n + 5 + 2)) := by
      gcongr
    have t3 : q ^ (n + 4) * Wt (n + 5 + 2) ≤ q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2) := by
      have : 1 ≤ M3 ^ 2 := by nlinarith
      calc q ^ (n + 4) * Wt (n + 5 + 2) = q ^ (n + 4) * 1 * Wt (n + 5 + 2) := by ring
        _ ≤ q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2) := by gcongr
    nlinarith
  have hfin : q ^ (n + 5) * M3 ^ 2 * Wt (n + 5 + 2) / q = q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2) := by
    rw [pow_succ]; field_simp
  rw [hfin]
  have hc3 : (0 : ℝ) ≤ 3 * (2 ^ 21 + 1) := by norm_num
  calc M3 ^ 2 * q ^ 2 * Aq (r * q) (n + 5) + M3 * q * Aq (r * q) (n + 5 + 1) + Aq (r * q) (n + 5 + 2)
      ≤ M3 ^ 2 * q ^ 2 * (3 * (2 ^ 21 + 1) * (q ^ (n + 2) * Wt (n + 5))) +
        M3 * q * (3 * (2 ^ 21 + 1) * (q ^ (n + 3) * Wt (n + 5 + 1))) +
        3 * (2 ^ 21 + 1) * (q ^ (n + 4) * Wt (n + 5 + 2)) := by
        have hMq : 0 ≤ M3 ^ 2 * q ^ 2 := by positivity
        have hMq' : 0 ≤ M3 * q := by positivity
        gcongr
    _ = 3 * (2 ^ 21 + 1) * (M3 ^ 2 * q ^ 2 * (q ^ (n + 2) * Wt (n + 5)) +
        M3 * q * (q ^ (n + 3) * Wt (n + 5 + 1)) + q ^ (n + 4) * Wt (n + 5 + 2)) := by ring
    _ ≤ 3 * (2 ^ 21 + 1) * ((2 ^ 14 + 2 ^ 7 + 1) * (q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2))) := by
        gcongr
    _ ≤ 2 ^ 60 * (q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2)) := by
        have : 0 ≤ q ^ (n + 4) * M3 ^ 2 * Wt (n + 5 + 2) := by positivity
        nlinarith

/-- **Absorption of the linear terms of the recursion.** With `q = B/T ≥ B` and the parameter
`q (k+2)/(k+1)` of the enlarged ball, the forcing, gradient and zeroth-order terms of the
nested-ball recursion at order `k + 2` are dominated by `Aq q (k+2)` once `B` is large. -/
theorem absorb {B q : ℝ} (hB : Big B) (hBq : B ≤ q) {k : ℕ} (hk : 3 ≤ k) {c₁ c₂ c₃ : ℝ}
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (hBc : 2 ^ 60 * (c₁ + c₂ + c₃) ≤ B) :
    c₁ * (((k : ℝ) + 1) * Aq (((k : ℝ) + 2) / ((k : ℝ) + 1) * q) (k + 1)) +
      c₂ * (((k : ℝ) + 2) * (q / B) * Aq (((k : ℝ) + 2) / ((k : ℝ) + 1) * q) (k + 1)) +
      c₃ * (((k : ℝ) + 2) ^ 2 * (q / B) ^ 2 * Aq (((k : ℝ) + 2) / ((k : ℝ) + 1) * q) k) ≤
    Aq q (k + 2) := by
  have hq : Big q := hB.mono hBq
  have hq0 := hq.pos
  have hB0 := hB.pos
  have hB1 := hB.one_le
  set r : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by positivity)]; linarith
  have hrN : r ^ (k + 1) ≤ 3 := one_add_inv_le_three_pow k
  have hrq : Big (r * q) := hq.mono (le_mul_of_one_le_left hq0.le hr1)
  have bound : ∀ n, 3 ≤ n → n ≤ k + 1 → Aq (r * q) n ≤ 3 * (2 ^ 21 + 1) * hiq q n := by
    intro n hn3 hn
    have h1 := Aq_le_hiq hrq hn3
    have h2 := hiq_mul_le hq0 hr1 hrN (by omega : n ≤ k + 1 + 3)
    calc Aq (r * q) n ≤ (2 ^ 21 + 1) * hiq (r * q) n := h1
      _ ≤ (2 ^ 21 + 1) * (3 * hiq q n) := by gcongr
      _ = 3 * (2 ^ 21 + 1) * hiq q n := by ring
  have b1 := bound (k + 1) (by omega) le_rfl
  have b0 := bound k hk (by omega)
  -- `(k+1) hiq(k+1) ≤ 128 hiq(k+2) / q` and `(k+2)² hiq(k) ≤ 2 ⋅ 128² hiq(k+2) / q²`
  have w1 := Wt_mul_le (k + 1)
  have w0 := Wt_mul_le k
  have hW := Wt_nonneg (k + 2)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have e1 : ((k : ℝ) + 2) * hiq q (k + 1) ≤ 128 / q * hiq q (k + 2) := by
    unfold hiq
    push_cast at w1
    rw [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring, show k + 1 + 1 = k + 2 by ring] at w1
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ]
    rw [show k + 1 + 1 = k + 2 by ring]
    calc ((k : ℝ) + 2) * (q ^ (k + 1) * Wt (k + 1) / q ^ 3) =
        q ^ (k + 1) / q ^ 3 * (((k : ℝ) + 2) * Wt (k + 1)) := by ring
      _ ≤ q ^ (k + 1) / q ^ 3 * (128 * Wt (k + 2)) := by gcongr
      _ = 128 / q * (q ^ (k + 1) * q * Wt (k + 2) / q ^ 3) := by field_simp
  have e0 : ((k : ℝ) + 2) ^ 2 * hiq q k ≤ 2 * 128 ^ 2 / q ^ 2 * hiq q (k + 2) := by
    have h1 : ((k : ℝ) + 1) * Wt k ≤ 128 * Wt (k + 1) := w0
    have h2 : ((k : ℝ) + 2) * Wt (k + 1) ≤ 128 * Wt (k + 2) := by
      push_cast at w1
      rw [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring] at w1
      exact w1
    have h3 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hW0 := Wt_nonneg k
    have hW1 := Wt_nonneg (k + 1)
    have h4 : ((k : ℝ) + 2) ^ 2 * Wt k ≤ 2 * 128 ^ 2 * Wt (k + 2) := by
      calc ((k : ℝ) + 2) ^ 2 * Wt k = ((k : ℝ) + 2) * (((k : ℝ) + 2) * Wt k) := by ring
        _ ≤ ((k : ℝ) + 2) * (2 * (((k : ℝ) + 1) * Wt k)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [mul_le_mul_of_nonneg_right h3 hW0]
        _ ≤ ((k : ℝ) + 2) * (2 * (128 * Wt (k + 1))) := by gcongr
        _ = 2 * 128 * (((k : ℝ) + 2) * Wt (k + 1)) := by ring
        _ ≤ 2 * 128 * (128 * Wt (k + 2)) := by gcongr
        _ = 2 * 128 ^ 2 * Wt (k + 2) := by ring
    unfold hiq
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, show k + 1 + 1 = k + 2 by ring]
    calc ((k : ℝ) + 2) ^ 2 * (q ^ k * Wt k / q ^ 3) = q ^ k / q ^ 3 * (((k : ℝ) + 2) ^ 2 * Wt k) := by
          ring
      _ ≤ q ^ k / q ^ 3 * (2 * 128 ^ 2 * Wt (k + 2)) := by gcongr
      _ = 2 * 128 ^ 2 / q ^ 2 * (q ^ k * q * q * Wt (k + 2) / q ^ 3) := by field_simp
  have hhi := hiq_nonneg hq0.le (k + 2)
  have hA : hiq q (k + 2) ≤ Aq q (k + 2) := by unfold Aq; linarith
  have hq1 : 1 / q ≤ 1 / B := by gcongr
  have hc : (0 : ℝ) ≤ 3 * (2 ^ 21 + 1) := by norm_num
  have hk2 : ((k : ℝ) + 1) ≤ (k : ℝ) + 2 := by linarith
  have hAr1 : 0 ≤ Aq (r * q) (k + 1) := by linarith [one_le_Aq hrq.pos.le (k + 1)]
  have hAr0 : 0 ≤ Aq (r * q) k := by linarith [one_le_Aq hrq.pos.le k]
  have T1 : c₁ * (((k : ℝ) + 1) * Aq (r * q) (k + 1)) ≤
      c₁ * (3 * (2 ^ 21 + 1) * 128 / B) * hiq q (k + 2) := by
    have hhi1 := hiq_nonneg hq0.le (k + 1)
    calc c₁ * (((k : ℝ) + 1) * Aq (r * q) (k + 1)) ≤
        c₁ * (((k : ℝ) + 2) * (3 * (2 ^ 21 + 1) * hiq q (k + 1))) := by gcongr
      _ = c₁ * (3 * (2 ^ 21 + 1)) * (((k : ℝ) + 2) * hiq q (k + 1)) := by ring
      _ ≤ c₁ * (3 * (2 ^ 21 + 1)) * (128 / q * hiq q (k + 2)) := by gcongr
      _ ≤ c₁ * (3 * (2 ^ 21 + 1)) * (128 / B * hiq q (k + 2)) := by gcongr
      _ = _ := by ring
  have T2 : c₂ * (((k : ℝ) + 2) * (q / B) * Aq (r * q) (k + 1)) ≤
      c₂ * (3 * (2 ^ 21 + 1) * 128 / B) * hiq q (k + 2) := by
    have hqB : 0 ≤ q / B := by positivity
    calc c₂ * (((k : ℝ) + 2) * (q / B) * Aq (r * q) (k + 1)) ≤
        c₂ * (((k : ℝ) + 2) * (q / B) * (3 * (2 ^ 21 + 1) * hiq q (k + 1))) := by gcongr
      _ = c₂ * (3 * (2 ^ 21 + 1)) * (q / B) * (((k : ℝ) + 2) * hiq q (k + 1)) := by ring
      _ ≤ c₂ * (3 * (2 ^ 21 + 1)) * (q / B) * (128 / q * hiq q (k + 2)) := by gcongr
      _ = _ := by field_simp
  have T3 : c₃ * (((k : ℝ) + 2) ^ 2 * (q / B) ^ 2 * Aq (r * q) k) ≤
      c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) * hiq q (k + 2) := by
    have hqB : 0 ≤ (q / B) ^ 2 := by positivity
    have hhik := hiq_nonneg hq0.le k
    calc c₃ * (((k : ℝ) + 2) ^ 2 * (q / B) ^ 2 * Aq (r * q) k) ≤
        c₃ * (((k : ℝ) + 2) ^ 2 * (q / B) ^ 2 * (3 * (2 ^ 21 + 1) * hiq q k)) := by gcongr
      _ = c₃ * (3 * (2 ^ 21 + 1)) * (q / B) ^ 2 * (((k : ℝ) + 2) ^ 2 * hiq q k) := by ring
      _ ≤ c₃ * (3 * (2 ^ 21 + 1)) * (q / B) ^ 2 * (2 * 128 ^ 2 / q ^ 2 * hiq q (k + 2)) := by
          gcongr
      _ = c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) * (1 / B) * hiq q (k + 2) := by field_simp
      _ ≤ c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) * 1 * hiq q (k + 2) := by
          gcongr
          rw [div_le_one hB0]; exact hB1
      _ = _ := by ring
  have hsum : c₁ * (3 * (2 ^ 21 + 1) * 128 / B) + c₂ * (3 * (2 ^ 21 + 1) * 128 / B) +
      c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) ≤ 1 := by
    rw [show c₁ * (3 * (2 ^ 21 + 1) * 128 / B) + c₂ * (3 * (2 ^ 21 + 1) * 128 / B) +
      c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) =
      (c₁ * (3 * (2 ^ 21 + 1) * 128) + c₂ * (3 * (2 ^ 21 + 1) * 128) +
        c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2))) / B by ring]
    rw [div_le_one hB0]
    nlinarith
  calc _ ≤ c₁ * (3 * (2 ^ 21 + 1) * 128 / B) * hiq q (k + 2) +
        c₂ * (3 * (2 ^ 21 + 1) * 128 / B) * hiq q (k + 2) +
        c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B) * hiq q (k + 2) := by linarith
    _ = (c₁ * (3 * (2 ^ 21 + 1) * 128 / B) + c₂ * (3 * (2 ^ 21 + 1) * 128 / B) +
        c₃ * (3 * (2 ^ 21 + 1) * (2 * 128 ^ 2) / B)) * hiq q (k + 2) := by ring
    _ ≤ 1 * hiq q (k + 2) := by gcongr
    _ ≤ Aq q (k + 2) := by linarith

end StationaryEnds.Elliptic
