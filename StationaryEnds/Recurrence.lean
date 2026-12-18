module

public import Mathlib

/-!
# The (M3) change of parameter

The triangular coefficients `c n k = (n choose k) * ∏_{j=k}^{n-1} (j + 1/2)` satisfy the
curvature cancellation `(n - k) c n k = (k + 1)(k + 1/2) c n (k+1)` and the diagonal recurrence
`c (n+1) k = (n + k + 1/2) c n k + c n (k-1)` for `k ≥ 1` (with `c (n+1) 0 = (n + 1/2) c n 0` at
`k = 0`). In any commutative differential
`ℚ`-algebra with `D b = -ρ - b²` and `D P_k = P_{k+1} + k(k - 1/2) ρ P_{k-1}`, the sequence
`Y (n+1) = D (Y n) + (2n + 1/2) b Y n`, `Y 0 = P 0`, is `∑ₖ c n k b^(n-k) P k` (`m3_identity`).
With formal powers `E n = A^(2n+1/2)` this is the identity (M3) for `(A² ∂ₛ)ⁿ (A^(1/2) φ)`
(`m3_formal_powers`).
-/

@[expose] public section

namespace StationaryEnds

open Finset

/-- `∏_{j<n} (j + 1/2)`. -/
def halfProd (n : ℕ) : ℚ := ∏ j ∈ range n, ((j : ℚ) + 1 / 2)

lemma halfProd_pos (n : ℕ) : 0 < halfProd n :=
  Finset.prod_pos fun j _ => by positivity

lemma halfProd_succ (n : ℕ) : halfProd (n + 1) = halfProd n * ((n : ℚ) + 1 / 2) :=
  Finset.prod_range_succ _ _

/-- The (M3) triangular coefficients. -/
def c (n k : ℕ) : ℚ := (n.choose k : ℚ) * ∏ j ∈ Ico k n, ((j : ℚ) + 1 / 2)

/-- Closed form valid for all `n, k` (both sides vanish for `k > n`). -/
theorem c_eq (n k : ℕ) : c n k = (n.choose k : ℚ) * halfProd n / halfProd k := by
  have hk := (halfProd_pos k).ne'
  rcases le_or_gt k n with h | h
  · have := Finset.prod_range_mul_prod_Ico (fun j : ℕ => (j : ℚ) + 1 / 2) h
    rw [c, eq_div_iff hk, halfProd, halfProd, ← this]
    ring
  · simp [c, Nat.choose_eq_zero_of_lt h]

theorem c_self (n : ℕ) : c n n = 1 := by
  simp [c]

theorem c_eq_zero_of_lt {n k : ℕ} (h : n < k) : c n k = 0 := by
  simp [c, Nat.choose_eq_zero_of_lt h]

lemma choose_rel (n k : ℕ) :
    ((n : ℚ) - k) * n.choose k = ((k : ℚ) + 1) * n.choose (k + 1) := by
  rcases le_or_gt k n with h | h
  · have e := Nat.choose_succ_right_eq n k
    have e' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((n.choose k * (n - k) : ℕ) : ℚ) := by
      rw [e]
    push_cast [Nat.cast_sub h] at e'
    linear_combination -e'
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

/-- **Curvature cancellation**, for all `n, k`. -/
theorem c_curvature (n k : ℕ) :
    ((n : ℚ) - k) * c n k = ((k : ℚ) + 1) * ((k : ℚ) + 1 / 2) * c n (k + 1) := by
  have hk := (halfProd_pos k).ne'
  have hk' : ((k : ℚ) + 1 / 2) ≠ 0 := by positivity
  rw [c_eq, c_eq, halfProd_succ]
  field_simp
  linear_combination halfProd n * choose_rel n k

/-- **Diagonal recurrence** at a positive index `k + 1`. -/
theorem c_diag (n k : ℕ) :
    c (n + 1) (k + 1) = ((n : ℚ) + (k + 1 : ℕ) + 1 / 2) * c n (k + 1) + c n k := by
  have hk := (halfProd_pos k).ne'
  have hk' : ((k : ℚ) + 1 / 2) ≠ 0 := by positivity
  rw [c_eq, c_eq, c_eq, halfProd_succ, halfProd_succ, Nat.choose_succ_succ]
  field_simp
  push_cast
  simp only [Nat.succ_eq_add_one]
  linear_combination 2 * halfProd n * choose_rel n k

/-- **Diagonal recurrence** at the boundary index `k = 0`. -/
theorem c_diag_zero (n : ℕ) : c (n + 1) 0 = ((n : ℚ) + 1 / 2) * c n 0 := by
  rw [c_eq, c_eq, halfProd_succ]
  simp [halfProd]
  ring

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma term_step (D : Derivation ℚ R R) (b ρ : R) (P : ℕ → R)
    (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    {n k : ℕ} (hkn : k ≤ n) (x : ℚ) :
    D (algebraMap ℚ R x * b ^ (n - k) * P k) +
        algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * (algebraMap ℚ R x * b ^ (n - k) * P k) =
      algebraMap ℚ R (x * ((n : ℚ) + k + 1 / 2)) * b ^ (n + 1 - k) * P k +
        algebraMap ℚ R x * b ^ (n - k) * P (k + 1) +
        ρ * (algebraMap ℚ R (x * ((k : ℚ) * ((k : ℚ) - 1 / 2))) * b ^ (n - k) * P (k - 1) -
          algebraMap ℚ R (x * ((n : ℚ) - k)) * b ^ (n - k - 1) * P k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have e1 : k + m - k = m := by omega
  have e2 : k + m + 1 - k = m + 1 := by omega
  rw [e1, e2]
  have hD : D (algebraMap ℚ R x * b ^ m * P k) =
      algebraMap ℚ R x * ((m : R) * b ^ (m - 1) * D b * P k + b ^ m * D (P k)) := by
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_algebraMap]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [hD, hb, hP]
  simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, Nat.cast_add]
  rcases m with _ | m
  · simp
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **The (M3) identity**: `Y n = ∑ₖ c n k b^(n-k) P k`. -/
theorem m3_identity (D : Derivation ℚ R R) (b ρ : R) (P Y : ℕ → R)
    (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    (hY0 : Y 0 = P 0)
    (hY : ∀ n, Y (n + 1) = D (Y n) + algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * Y n)
    (n : ℕ) :
    Y n = ∑ k ∈ range (n + 1), algebraMap ℚ R (c n k) * b ^ (n - k) * P k := by
  induction n with
  | zero => simp [hY0, c_self]
  | succ n ih =>
    rw [hY, ih, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun k hk =>
      term_step D b ρ P hb hP (Nat.lt_succ_iff.mp (mem_range.mp hk)) (c n k)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    -- the curvature terms cancel
    have hC : ∑ k ∈ range (n + 1),
        algebraMap ℚ R (c n k * ((k : ℚ) * ((k : ℚ) - 1 / 2))) * b ^ (n - k) * P (k - 1) =
        ∑ k ∈ range (n + 1), algebraMap ℚ R (c n k * ((n : ℚ) - k)) * b ^ (n - k - 1) * P k := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, zero_mul, add_zero, sub_self,
        Nat.sub_self]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := mem_range.mp hj
      have : c n (j + 1) * (((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - 1 / 2)) =
          c n j * ((n : ℚ) - j) := by
        rw [mul_comm (c n j), c_curvature]; push_cast; ring
      rw [this, show n - (j + 1) = n - j - 1 by omega, Nat.add_sub_cancel]
    rw [hC, sub_self, mul_zero, add_zero]
    simp only [Nat.succ_eq_add_one]
    -- reorganize both sides
    have hA : ∑ k ∈ range (n + 1),
        algebraMap ℚ R (c n k * ((n : ℚ) + k + 1 / 2)) * b ^ (n + 1 - k) * P k =
        ∑ j ∈ range n, algebraMap ℚ R (c n (j + 1) * ((n : ℚ) + ((j + 1 : ℕ) : ℚ) + 1 / 2)) *
            b ^ (n - j) * P (j + 1) +
          algebraMap ℚ R (c n 0 * ((n : ℚ) + 1 / 2)) * b ^ (n + 1) * P 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.cast_zero, add_zero, Nat.sub_zero]
    have hT : ∑ k ∈ range (n + 1 + 1), algebraMap ℚ R (c (n + 1) k) * b ^ (n + 1 - k) * P k =
        ∑ j ∈ range n, algebraMap ℚ R (c n (j + 1) * ((n : ℚ) + ((j + 1 : ℕ) : ℚ) + 1 / 2)) *
            b ^ (n - j) * P (j + 1) +
          algebraMap ℚ R (c n 0 * ((n : ℚ) + 1 / 2)) * b ^ (n + 1) * P 0 +
          ∑ k ∈ range (n + 1), algebraMap ℚ R (c n k) * b ^ (n - k) * P (k + 1) := by
      rw [Finset.sum_range_succ']
      have h1 : ∀ j ∈ range (n + 1),
          algebraMap ℚ R (c (n + 1) (j + 1)) * b ^ (n + 1 - (j + 1)) * P (j + 1) =
            algebraMap ℚ R (c n (j + 1) * ((n : ℚ) + ((j + 1 : ℕ) : ℚ) + 1 / 2)) *
              b ^ (n - j) * P (j + 1) + algebraMap ℚ R (c n j) * b ^ (n - j) * P (j + 1) := by
        intro j _
        rw [c_diag, Nat.add_sub_add_right, map_add, add_mul, add_mul,
          mul_comm ((n : ℚ) + _ + _)]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ,
        c_eq_zero_of_lt (Nat.lt_succ_self n), c_diag_zero, mul_comm _ (c n 0)]
      simp only [zero_mul, map_zero, add_zero, Nat.sub_zero]
      abel
    rw [hA, hT]

/-- **Specialization at `b = 0`**: for any ring homomorphism killing `b`, `Y n ↦ P n`. -/
theorem m3_at_origin {S : Type*} [CommRing S] (f : R →+* S) (D : Derivation ℚ R R)
    (b ρ : R) (P Y : ℕ → R) (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    (hY0 : Y 0 = P 0)
    (hY : ∀ n, Y (n + 1) = D (Y n) + algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * Y n)
    (hf : f b = 0) (n : ℕ) : f (Y n) = f (P n) := by
  rw [m3_identity D b ρ P Y hb hP hY0 hY n, map_sum, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero fun k hk => ?_]
  · simp [c_self]
  · have : n - k ≠ 0 := by have := mem_range.mp hk; omega
    simp [hf, zero_pow this]

/-- **(M3) with formal powers.** If `E n` behaves like `A^(2n+1/2)`, i.e.
`D (E n) = (2n + 1/2) b E n` and `A² E n = E (n+1)`, then
`(A² D)ⁿ (E 0 * P 0) = E n * ∑ₖ c n k b^(n-k) P k`. -/
theorem m3_formal_powers (D : Derivation ℚ R R) (b ρ A2 : R) (P Y E : ℕ → R)
    (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    (hY0 : Y 0 = P 0)
    (hY : ∀ n, Y (n + 1) = D (Y n) + algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * Y n)
    (hE : ∀ n, D (E n) = algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * E n)
    (hA : ∀ n, A2 * E n = E (n + 1)) (n : ℕ) :
    (fun x => A2 * D x)^[n] (E 0 * P 0) =
      E n * ∑ k ∈ range (n + 1), algebraMap ℚ R (c n k) * b ^ (n - k) * P k := by
  rw [← m3_identity D b ρ P Y hb hP hY0 hY n]
  induction n with
  | zero => simp [hY0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hE, hY, ← hA]
    simp only [smul_eq_mul]
    ring

end Algebra

end StationaryEnds
