module

public import Mathlib

/-!
# Quotient binomial weights (Lemma 5)

The weight `qWeight p n j = (n + 1)^p / C(n, j)` controls the coefficients of a degree-`n`
harmonic polynomial expansion in powers `s^j` of `s = |x|²`.

* `qWeight_pos`: the weights are positive.
* `choose_mul_le`, `qWeight_submul`, `qWeight_sum_submul`: the Vandermonde product inequality
  `C(n,j) C(m,k) ≤ C(n+m, j+k)` makes the weighted norm submultiplicative, so the algebra
  constant is `1`.
* `deriv_monomial_cost`, `deriv_radial_cost`, `euler_minus_one_inv_bound`: Cartesian
  differentiation costs at most a factor `3`.
* `lap_radial_power_mul`: for an `ℓ`-homogeneous `P` (`eulerA P = ℓ • P`) over any commutative
  `ℝ`-algebra with three coordinate derivations,
  `Δ (s^j P) = 2j(2ℓ + 2j + 1) s^(j-1) P + s^j Δ P`.
* `liftRatio_n2`, `liftRatio_n3`, `liftRatio_ge4`, `lap_monomial_coeff_le`,
  `defect_ratio_lt_quarter`, `neumann_laplace_bound`: the degree-`2` lift costs `3/4`, the
  degree-`3` lift costs `8/15`, lifts in degree `≥ 4` cost at most `25/48`, each defect step
  contracts by less than `1/4`, and the Neumann series sums to at most `25/36 < 3/4`.
-/

@[expose] public section

namespace StationaryEnds

/-- The quotient binomial weight `(n + 1)^p / C(n, j)`. -/
noncomputable def qWeight (p n j : ℕ) : ℝ := ((n + 1 : ℝ) ^ p) / (n.choose j : ℝ)

theorem qWeight_pos {p n j : ℕ} (hj : j ≤ n) : 0 < qWeight p n j := by
  unfold qWeight
  exact div_pos (by positivity) (by exact_mod_cast Nat.choose_pos hj)

/-- Vandermonde product inequality. -/
theorem choose_mul_le (n m j k : ℕ) : n.choose j * m.choose k ≤ (n + m).choose (j + k) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact Nat.choose_le_choose k (by omega)
    | succ j =>
      show (n + 1).choose (j + 1) * m.choose k ≤ (n + 1 + m).choose (j + 1 + k)
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
        Nat.choose_succ_succ n j
      have h4 : (n + 1 + m).choose (j + 1 + k) =
          (n + m).choose (j + k) + (n + m).choose (j + 1 + k) := by
        have e1 : n + 1 + m = (n + m) + 1 := by omega
        have e2 : j + 1 + k = (j + k) + 1 := by omega
        rw [e1, e2]
        exact Nat.choose_succ_succ (n + m) (j + k)
      rw [h3, h4, add_mul]
      exact Nat.add_le_add h1 h2

theorem qWeight_submul {p n m j k : ℕ} (hj : j ≤ n) (hk : k ≤ m) :
    qWeight p (n + m) (j + k) ≤ qWeight p n j * qWeight p m k := by
  unfold qWeight
  have hcn : (0:ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hcm : (0:ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hcnm : (0:ℝ) < ((n + m).choose (j + k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + k ≤ n + m)
  have hC : (n.choose j : ℝ) * (m.choose k : ℝ) ≤ ((n + m).choose (j + k) : ℝ) := by
    exact_mod_cast choose_mul_le n m j k
  have hbase : ((n + m : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) := by
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hpow : (((n + m : ℕ) : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ p * ((m : ℝ) + 1) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase p
  rw [div_mul_div_comm, div_le_div_iff₀ hcnm (mul_pos hcn hcm)]
  exact le_trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    (mul_le_mul_of_nonneg_left hC (by positivity))

/-- Submultiplicativity of the weighted `ℓ¹` norm over finite index sets. -/
theorem qWeight_sum_submul {α β : Type*} (I₁ : Finset α) (I₂ : Finset β) (p : ℕ)
    (n j : α → ℕ) (m k : β → ℕ) (c : α → ℝ) (d : β → ℝ)
    (hj : ∀ a ∈ I₁, j a ≤ n a) (hk : ∀ b ∈ I₂, k b ≤ m b) :
    ∑ a ∈ I₁, ∑ b ∈ I₂, |c a * d b| * qWeight p (n a + m b) (j a + k b) ≤
      (∑ a ∈ I₁, |c a| * qWeight p (n a) (j a)) *
        (∑ b ∈ I₂, |d b| * qWeight p (m b) (k b)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [abs_mul]
  have h := qWeight_submul (p := p) (hj a ha) (hk b hb)
  have h1 : 0 ≤ |c a| * |d b| := by positivity
  calc |c a| * |d b| * qWeight p (n a + m b) (j a + k b)
      ≤ |c a| * |d b| * (qWeight p (n a) (j a) * qWeight p (m b) (k b)) :=
        mul_le_mul_of_nonneg_left h h1
    _ = |c a| * qWeight p (n a) (j a) * (|d b| * qWeight p (m b) (k b)) := by ring

theorem deriv_monomial_cost {p n j α_a : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hj : 2 * j ≤ n)
    (hα : α_a ≤ n - 2 * j) :
    (α_a : ℝ) * qWeight (p - 1) (n - 1) j ≤ qWeight p n j := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hjN : j ≤ N := by omega
  have hid : (N.choose j : ℝ) * ((N : ℝ) + 1) = ((N + 1).choose j : ℝ) * ((N : ℝ) + 1 - j) := by
    have h := Nat.choose_mul_succ_eq N j
    have h2 : ((N.choose j * (N + 1) : ℕ) : ℝ) = (((N + 1).choose j * (N + 1 - j) : ℕ) : ℝ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ N + 1)] at h2
    push_cast at h2
    linear_combination h2
  have hC0 : (0:ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjN
  have hC1 : (0:ℝ) < ((N + 1).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ N + 1)
  have hαr : (α_a : ℝ) + 2 * j ≤ (N : ℝ) + 1 := by
    have : α_a + 2 * j ≤ N + 1 := by omega
    exact_mod_cast this
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hα0 : (0:ℝ) ≤ α_a := Nat.cast_nonneg α_a
  have hM : (0:ℝ) < (N : ℝ) + 1 := by positivity
  have hpow : ((N : ℝ) + 1) ^ (q + 1) ≤ ((N : ℝ) + 1 + 1) ^ (q + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (q + 1)
  have key : (α_a : ℝ) * ((N : ℝ) + 1) ^ (q + 1) ≤
      ((N : ℝ) + 1 - j) * ((N : ℝ) + 1 + 1) ^ (q + 1) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left hpow (by linarith))
  simp only [Nat.add_sub_cancel]
  unfold qWeight
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ hC0 hC1]
  refine le_of_mul_le_mul_right ?_ hM
  calc (α_a : ℝ) * ((N : ℝ) + 1) ^ q * ((N + 1).choose j : ℝ) * ((N : ℝ) + 1)
      = ((α_a : ℝ) * ((N : ℝ) + 1) ^ (q + 1)) * ((N + 1).choose j : ℝ) := by ring
    _ ≤ (((N : ℝ) + 1 - j) * ((N : ℝ) + 1 + 1) ^ (q + 1)) * ((N + 1).choose j : ℝ) :=
        mul_le_mul_of_nonneg_right key hC1.le
    _ = ((N : ℝ) + 1 + 1) ^ (q + 1) * (N.choose j : ℝ) * ((N : ℝ) + 1) := by
        linear_combination (-(((N : ℝ) + 1 + 1) ^ (q + 1))) * hid

lemma succ_mul_choose (N J : ℕ) : (N + 1) * N.choose J = (N + 1).choose (J + 1) * (J + 1) := by
  induction N generalizing J with
  | zero =>
    cases J with
    | zero => simp
    | succ J => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < J + 1 + 1)]
  | succ N ih =>
    cases J with
    | zero => simp
    | succ J =>
      have h1 := ih J
      have h2 := ih (J + 1)
      have e1 : (N + 1).choose (J + 1) = N.choose J + N.choose (J + 1) :=
        Nat.choose_succ_succ N J
      have e2 : (N + 2).choose (J + 2) = (N + 1).choose (J + 1) + (N + 1).choose (J + 2) :=
        Nat.choose_succ_succ (N + 1) (J + 1)
      nlinarith

theorem deriv_radial_cost {p n j : ℕ} (hp : 1 ≤ p) (hj1 : 1 ≤ j) (hj : 2 * j ≤ n) :
    (2 * j : ℝ) * qWeight (p - 1) (n - 1) (j - 1) ≤ 2 * qWeight p n j := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  have hid : ((N : ℝ) + 1) * (N.choose J : ℝ) = ((N + 1).choose (J + 1) : ℝ) * ((J : ℝ) + 1) := by
    have h : (N + 1) * N.choose J = (N + 1).choose (J + 1) * (J + 1) := succ_mul_choose N J
    exact_mod_cast h
  have hC0 : (0:ℝ) < (N.choose J : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : J ≤ N)
  have hC1 : (0:ℝ) < ((N + 1).choose (J + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J + 1 ≤ N + 1)
  have hM : (0:ℝ) < (N : ℝ) + 1 := by positivity
  have hpow : ((N : ℝ) + 1) ^ (q + 1) ≤ ((N : ℝ) + 1 + 1) ^ (q + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (q + 1)
  simp only [Nat.add_sub_cancel]
  unfold qWeight
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hC0 hC1]
  refine le_of_mul_le_mul_right ?_ hM
  calc 2 * ((J : ℝ) + 1) * ((N : ℝ) + 1) ^ q * ((N + 1).choose (J + 1) : ℝ) * ((N : ℝ) + 1)
      = (2 * ((J : ℝ) + 1) * ((N + 1).choose (J + 1) : ℝ)) * ((N : ℝ) + 1) ^ (q + 1) := by ring
    _ ≤ (2 * ((J : ℝ) + 1) * ((N + 1).choose (J + 1) : ℝ)) * ((N : ℝ) + 1 + 1) ^ (q + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * ((N : ℝ) + 1 + 1) ^ (q + 1) * (N.choose J : ℝ) * ((N : ℝ) + 1) := by
        linear_combination (-2 * ((N : ℝ) + 1 + 1) ^ (q + 1)) * hid

theorem euler_minus_one_inv_bound {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) :
    qWeight 1 n j / (n - 1 : ℝ) ≤ 3 * qWeight 0 n j := by
  unfold qWeight
  have hC : (0:ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n : ℝ) - 1 := by linarith
  rw [pow_one, pow_zero, div_div, div_le_iff₀ (mul_pos hC hn1)]
  have e : 3 * (1 / (n.choose j : ℝ)) * ((n.choose j : ℝ) * ((n : ℝ) - 1)) =
      3 * ((n : ℝ) - 1) := by
    rw [one_div]
    calc 3 * (n.choose j : ℝ)⁻¹ * ((n.choose j : ℝ) * ((n : ℝ) - 1))
        = 3 * ((n.choose j : ℝ)⁻¹ * (n.choose j : ℝ)) * ((n : ℝ) - 1) := by ring
      _ = 3 * ((n : ℝ) - 1) := by rw [inv_mul_cancel₀ hC.ne']; ring
  rw [e]
  linarith

section Laplacian

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The radial square `s = x₀² + x₁² + x₂²`. -/
noncomputable def sA (x : Fin 3 → A) : A := ∑ i : Fin 3, x i ^ 2

/-- The Laplacian `∑ Dᵢ Dᵢ`. -/
noncomputable def lapA (D : Fin 3 → Derivation ℝ A A) (f : A) : A := ∑ i : Fin 3, D i (D i f)

/-- The Euler operator `∑ xᵢ Dᵢ`. -/
noncomputable def eulerA (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A) (f : A) : A :=
  ∑ i : Fin 3, x i * D i f

theorem der_mul (d : Derivation ℝ A A) (a b : A) : d (a * b) = a * d b + b * d a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem lap_mul (D : Fin 3 → Derivation ℝ A A) (f g : A) :
    lapA D (f * g) = f * lapA D g + g * lapA D f + 2 * ∑ i : Fin 3, D i f * D i g := by
  have h : ∀ i, D i (D i (f * g)) =
      f * D i (D i g) + g * D i (D i f) + 2 * (D i f * D i g) := by
    intro i
    rw [der_mul, map_add, der_mul, der_mul]
    ring
  simp only [lapA, Fin.sum_univ_three, h]
  ring

theorem euler_mul (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A) (f g : A) :
    eulerA D x (f * g) = f * eulerA D x g + g * eulerA D x f := by
  simp only [eulerA, Fin.sum_univ_three, der_mul]
  ring

theorem D_s (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) (i : Fin 3) :
    D i (sA x) = 2 * x i := by
  have h : ∀ k, D i (x k ^ 2) = if i = k then 2 * x i else 0 := by
    intro k
    rw [pow_two, der_mul, hDx]
    split_ifs with hik
    · subst hik; ring
    · ring
  unfold sA
  rw [map_sum]
  simp only [h]
  simp

theorem lap_s (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) :
    lapA D (sA x) = 6 := by
  have h : ∀ i, D i (D i (sA x)) = 2 := by
    intro i
    rw [D_s D x hDx, two_mul, map_add, hDx]
    norm_num
  simp only [lapA, Fin.sum_univ_three, h]
  norm_num

theorem euler_s (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) :
    eulerA D x (sA x) = 2 * sA x := by
  simp only [eulerA, D_s D x hDx]
  simp only [sA, Fin.sum_univ_three]
  ring

theorem grad_s (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) (f : A) :
    ∑ i : Fin 3, D i f * D i (sA x) = 2 * eulerA D x f := by
  simp only [D_s D x hDx, eulerA, Fin.sum_univ_three]
  ring

theorem euler_spow (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) (m : ℕ) :
    eulerA D x (sA x ^ m) = 2 * (m : A) * sA x ^ m := by
  induction m with
  | zero => simp [eulerA, Derivation.map_one_eq_zero]
  | succ m ih =>
    rw [pow_succ, euler_mul, ih, euler_s D x hDx]
    push_cast
    ring

theorem D_spow (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) (i : Fin 3) (m : ℕ) :
    D i (sA x ^ (m + 1)) = ((m : A) + 1) * sA x ^ m * (2 * x i) := by
  induction m with
  | zero => simp [D_s D x hDx]
  | succ m ih =>
    rw [pow_succ (sA x) (m + 1), der_mul, ih, D_s D x hDx]
    push_cast
    ring

theorem lap_spow (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) (k : ℕ) :
    lapA D (sA x ^ (k + 1)) = 2 * ((k : A) + 1) * (2 * (k : A) + 3) * sA x ^ k := by
  induction k with
  | zero => norm_num [lap_s D x hDx]
  | succ k ih =>
    rw [pow_succ (sA x) (k + 1), lap_mul, ih, lap_s D x hDx, grad_s D x hDx,
      euler_spow D x hDx]
    push_cast
    ring

/-- **Radial lift identity.** For `eulerA P = ℓ • P` and `1 ≤ j`,
`Δ (s^j P) = 2j(2ℓ + 2j + 1) s^(j-1) P + s^j Δ P`. -/
theorem lap_radial_power_mul (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) {ℓ j : ℕ} (hj : 1 ≤ j) (P : A)
    (hP : eulerA D x P = (ℓ : ℝ) • P) :
    lapA D (sA x ^ j * P) =
      (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1)) • (sA x ^ (j - 1) * P) +
        sA x ^ j * lapA D P := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [Algebra.smul_def] at hP ⊢
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one] at hP ⊢
  have hg : ∑ i : Fin 3, D i (sA x ^ (k + 1)) * D i P =
      2 * ((k : A) + 1) * sA x ^ k * eulerA D x P := by
    simp only [D_spow D x hDx, eulerA, Fin.sum_univ_three]
    ring
  rw [lap_mul, lap_spow D x hDx, hg, hP]
  push_cast
  ring

end Laplacian

/-- Cost ratio of the first right-inverse lift step. -/
noncomputable def liftRatio (ℓ j : ℕ) : ℝ :=
  (qWeight 2 (ℓ + 2 * j) j / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) /
    qWeight 0 (ℓ + 2 * j - 2) (j - 1)

theorem liftRatio_n2 : liftRatio 0 1 = 3 / 4 := by
  norm_num [liftRatio, qWeight, Nat.choose_one_right, Nat.choose_zero_right]

theorem liftRatio_n3 : liftRatio 1 1 = 8 / 15 := by
  norm_num [liftRatio, qWeight, Nat.choose_one_right, Nat.choose_zero_right]

theorem choose_two_step {N J : ℕ} (hJ : J ≤ N + 1) :
    ((N + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1) * ((N : ℝ) + 1 - J) =
      ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.choose J : ℝ) := by
  have h1 : (N + 1 + 1) * (N + 1).choose J = (N + 1 + 1).choose (J + 1) * (J + 1) :=
    succ_mul_choose (N + 1) J
  have e : N + 1 + 1 = N + 2 := by omega
  rw [e] at h1
  have h1r : ((N : ℝ) + 2) * ((N + 1).choose J : ℝ) =
      ((N + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1) := by
    exact_mod_cast h1
  have h2 : N.choose J * (N + 1) = (N + 1).choose J * (N + 1 - J) := Nat.choose_mul_succ_eq N J
  have h2c : ((N.choose J * (N + 1) : ℕ) : ℝ) = (((N + 1).choose J * (N + 1 - J) : ℕ) : ℝ) := by
    rw [h2]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hJ] at h2c
  push_cast at h2c
  linear_combination (-((N : ℝ) + 1 - J)) * h1r - ((N : ℝ) + 2) * h2c

theorem liftRatio_ge4 {ℓ j : ℕ} (hj : 1 ≤ j) (hn : 4 ≤ ℓ + 2 * j) : liftRatio ℓ j ≤ 25 / 48 := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  have e1 : ℓ + 2 * (J + 1) = ℓ + 2 * J + 2 := by omega
  have e2 : ℓ + 2 * J + 2 - 2 = ℓ + 2 * J := by omega
  have e3 : J + 1 - 1 = J := by omega
  have hid := choose_two_step (N := ℓ + 2 * J) (J := J) (by omega)
  have hC0 : (0:ℝ) < ((ℓ + 2 * J).choose J : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ ℓ + 2 * J)
  have hC2 : (0:ℝ) < ((ℓ + 2 * J + 2).choose (J + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J + 1 ≤ ℓ + 2 * J + 2)
  have ht : (2:ℝ) ≤ (ℓ : ℝ) + 2 * J := by
    have : 2 ≤ ℓ + 2 * J := by omega
    exact_mod_cast this
  unfold liftRatio qWeight
  rw [e1, e2, e3, pow_zero]
  push_cast at hid ⊢
  have hB : (0:ℝ) < 2 * ((J : ℝ) + 1) * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) := by positivity
  rw [div_div_eq_mul_div, div_one, div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hC2 hB)]
  have hnn : (0:ℝ) < ((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1) := by positivity
  have hm : (0:ℝ) ≤ (ℓ : ℝ) + J + 1 := by positivity
  have h1 : 12 * ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 ≤
      25 * (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht)
      (by positivity : (0:ℝ) ≤ 13 * ((ℓ : ℝ) + 2 * J) + 29)]
  have key : ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ : ℝ) + J + 1) ≤
      25 / 24 * (2 * ((ℓ : ℝ) + J + 1) + 1) *
        (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hm, hnn]
  have hCJ : (0:ℝ) ≤ ((ℓ + 2 * J + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hnn
  calc ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ + 2 * J).choose J : ℝ) *
        (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1))
      = (((ℓ + 2 * J + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1)) *
          (((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ : ℝ) + J + 1)) := by
        linear_combination (-((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2) * hid
    _ ≤ (((ℓ + 2 * J + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1)) *
          (25 / 24 * (2 * ((ℓ : ℝ) + J + 1) + 1) *
            (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1))) :=
        mul_le_mul_of_nonneg_left key hCJ
    _ = 25 / 48 * (((ℓ + 2 * J + 2).choose (J + 1) : ℝ) *
          (2 * ((J : ℝ) + 1) * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1))) *
          (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1)) := by
        ring

theorem lap_monomial_coeff_le {a b c ℓ : ℕ} (h : a + b + c = ℓ) :
    (a : ℝ) * (a - 1) + (b : ℝ) * (b - 1) + (c : ℝ) * (c - 1) ≤ (ℓ : ℝ) * (ℓ - 1) := by
  have hℓ : (ℓ : ℝ) = a + b + c := by exact_mod_cast h.symm
  rw [hℓ]
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0:ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]

theorem defect_ratio_lt_quarter {ℓ j : ℕ} (hℓ : 2 ≤ ℓ) (hj : 1 ≤ j) :
    ((ℓ : ℝ) * (ℓ - 1) / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) *
      (qWeight 0 (ℓ + 2 * j - 2) j / qWeight 0 (ℓ + 2 * j - 2) (j - 1)) < 1 / 4 := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  have e2 : ℓ + 2 * (J + 1) - 2 = ℓ + 2 * J := by omega
  have e3 : J + 1 - 1 = J := by omega
  have h := Nat.choose_succ_right_eq (ℓ + 2 * J) J
  have e4 : ℓ + 2 * J - J = ℓ + J := by omega
  rw [e4] at h
  have hr : ((ℓ + 2 * J).choose (J + 1) : ℝ) * ((J : ℝ) + 1) =
      ((ℓ + 2 * J).choose J : ℝ) * ((ℓ : ℝ) + J) := by
    exact_mod_cast h
  have hC1 : (0:ℝ) < ((ℓ + 2 * J).choose (J + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J + 1 ≤ ℓ + 2 * J)
  have hℓr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hLJ : (0:ℝ) < (ℓ : ℝ) + J := by linarith
  have hq : 1 / ((ℓ + 2 * J).choose (J + 1) : ℝ) / (1 / ((ℓ + 2 * J).choose J : ℝ)) =
      ((J : ℝ) + 1) / ((ℓ : ℝ) + J) := by
    rw [div_div_eq_mul_div, div_one, eq_div_iff hLJ.ne', mul_assoc, ← hr, ← mul_assoc,
      one_div, inv_mul_cancel₀ hC1.ne', one_mul]
  unfold qWeight
  rw [e2, e3]
  simp only [pow_zero]
  rw [hq]
  push_cast
  have hD : (0:ℝ) < 2 * ((J : ℝ) + 1) * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) * ((ℓ : ℝ) + J) :=
    mul_pos (by positivity) hLJ
  rw [div_mul_div_comm, div_lt_iff₀ hD]
  have hA : (0:ℝ) ≤ 4 * (ℓ : ℝ) * J + 2 * (J : ℝ) ^ 2 + 3 * J := by positivity
  have hB : (0:ℝ) < 4 * (ℓ : ℝ) * J + 2 * (J : ℝ) ^ 2 + 5 * (ℓ : ℝ) + 3 * J := by linarith
  nlinarith [mul_pos (by positivity : (0:ℝ) < (J : ℝ) + 1) hB]

theorem neumann_laplace_bound (M : ℕ) :
    ∑ k ∈ Finset.range M, (25 / 48 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 25 / 36 ∧ (25 / 36 : ℝ) < 3 / 4 := by
  have h : ∀ N : ℕ, ∑ k ∈ Finset.range N, (25 / 48 : ℝ) * (1 / 4 : ℝ) ^ k =
      25 / 36 * (1 - (1 / 4 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  refine ⟨?_, by norm_num⟩
  rw [h]
  have : (0:ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
  linarith

end StationaryEnds
