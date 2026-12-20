module

public import StationaryEnds.GermPolydisc

/-!
# Why the binomial weight is needed

The complex harmonic powers used in Sections 3 and 5 admit exact lower
bounds at two evaluation points. The cost statements quantify over every
finite representation of the homogeneous polynomial, with repeated
monomials allowed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.GermQuotient.Harmonic

open ComplexSeries Set Finset

/-- All attainable homogeneous costs for coefficient set `A` and
weight `w` on the powers of the squared radius. -/
def prices (A : Set ℂ) (w : ℕ → ℝ) (d : ℕ) (F : Z → ℂ) : Set ℝ :=
  {x | ∃ (k : ℕ) (c : ℕ → ℂ) (m : ℕ → QIdx),
    (∀ i ∈ range k, c i ∈ A ∧ qDeg (m i) = d) ∧
    (∀ z, F z = ∑ i ∈ range k, c i * monomial z (m i)) ∧
    x = ∑ i ∈ range k, ‖c i‖ * w (m i).2}

def power (a : ℂ) (n : ℕ) (z : Z) := (z 0 + a * z 1)^n

def tagged (j : ℕ) (F : Z → ℂ) (z : Z) := F z * quadratic z ^ j

def scale (b : ℂ) (F : Z → ℂ) (z : Z) := b * F z

def polar (e : ℂ) : Z := ![1,-Complex.I,e]

lemma quadratic_polar (e : ℂ) : quadratic (polar e) = e^2 := by
  simp [quadratic,polar,Fin.sum_univ_three,Complex.I_sq]

lemma power_polar (n : ℕ) (e : ℂ) :
    power Complex.I n (polar e) = 2^n := by
  simp [power,polar,Complex.I_mul_I]
  ring

lemma norm_monomial_polar {e : ℂ} (he : ‖e‖ ≤ 1) (m : QIdx) :
    ‖monomial (polar e) m‖ ≤ 1 := by
  rw [monomial,norm_mul,norm_prod,quadratic_polar,norm_pow,norm_pow]
  apply (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) he))).trans
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  fin_cases i <;> simp [polar,he]

lemma lower_bound {A : Set ℂ} {w : ℕ → ℝ} {d : ℕ} {F : Z → ℂ} {x D : ℝ} {z : Z}
    (hx : x ∈ prices A w d F) (hD : 0 ≤ D)
    (h : ∀ m, qDeg m = d → ‖monomial z m‖ * D ≤ w m.2) :
    ‖F z‖ * D ≤ x := by
  obtain ⟨k,c,m,hk,hf,rfl⟩ := hx
  rw [hf]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hD).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ (hk i hi).2) (norm_nonneg _)

def mark (n j k : ℕ) : QIdx := (![k,n-k,0],j)
def binom (n : ℕ) (a b : ℂ) (k : ℕ) : ℂ := b * n.choose k * a ^ (n-k)

lemma mark_degree {n k : ℕ} (hk : k ∈ range (n+1)) (j : ℕ) : qDeg (mark n j k) = n + 2*j := by
  rw [Finset.mem_range] at hk
  simp [mark,qDeg]
  omega

lemma represents (n j : ℕ) (a b : ℂ) (z : Z) :
    scale b (tagged j (power a n)) z =
      ∑ k ∈ range (n+1), binom n a b k * monomial z (mark n j k) := by
  rw [scale,tagged,power,add_pow,sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [binom,monomial,mark,Fin.prod_univ_three,mul_pow]
  ring

lemma binom_cost {a : ℂ} (ha : ‖a‖ = 1) (n : ℕ) (b : ℂ) :
    ∑ k ∈ range (n+1), ‖binom n a b k‖ = ‖b‖ * 2^n := by
  have h : ∑ k ∈ range (n+1), (n.choose k : ℝ) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  simp only [binom,norm_mul,norm_pow,ha,one_pow,mul_one,Complex.norm_natCast,← mul_sum,h]

lemma attain {a : ℂ} (ha : ‖a‖ = 1) (n j : ℕ) (b : ℂ) (w : ℕ → ℝ) :
    ‖b‖ * 2^n * w j ∈ prices Set.univ w (n+2*j) (scale b (tagged j (power a n))) := by
  refine ⟨n+1,binom n a b,mark n j,fun _ hk => ⟨Set.mem_univ _,mark_degree hk j⟩,
    represents n j a b,?_⟩
  rw [← binom_cost ha, sum_mul]
  rfl

lemma plain_lower {A : Set ℂ} {d : ℕ} {F : Z → ℂ} {x D : ℝ}
    (hx : x ∈ prices A (fun _ => D) d F) (hD : 0 ≤ D) :
    ‖F (polar 1)‖ * D ≤ x := by
  refine lower_bound hx hD fun m _ => ?_
  exact mul_le_of_le_one_left hD (norm_monomial_polar (by simp) _)

lemma binomial_lower {A : Set ℂ} {n p : ℕ} {F : Z → ℂ} {x : ℝ}
    (hx : x ∈ prices A (qWeight p n) n F) :
    ‖F (polar 0)‖ * (n+1:ℝ)^p ≤ x := by
  refine lower_bound hx (by positivity) fun m hm => ?_
  by_cases hj : m.2 = 0
  · rw [hj,qWeight,Nat.choose_zero_right,Nat.cast_one,div_one]
    exact mul_le_of_le_one_left (by positivity) (norm_monomial_polar (by simp) _)
  have hz : 0 < qWeight p n m.2 := qWeight_pos (hm ▸ snd_le_qDeg m)
  simp [monomial,quadratic_polar,zero_pow hj,hz.le]

/-- A second evaluation recovers the sharp weight of one radial factor. -/
def probe (d : ℕ) : ℂ := ((√(d:ℝ))⁻¹ : ℝ)

lemma probe_sq (d : ℕ) : ‖probe d ^ 2‖ = (d:ℝ)⁻¹ := by
  rw [norm_pow,probe,Complex.norm_of_nonneg (by positivity),inv_pow,
    Real.sq_sqrt (by positivity)]

lemma probe_le {d : ℕ} (hd : 0 < d) : ‖probe d‖ ≤ 1 := by
  have h : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [probe,Complex.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h)

lemma probe_lower {A : Set ℂ} {d p : ℕ} {F : Z → ℂ} {x : ℝ}
    (hx : x ∈ prices A (qWeight p d) d F) (hd : 0 < d) :
    ‖F (polar (probe d))‖ * (d+1:ℝ)^p ≤ x := by
  refine lower_bound hx (by positivity) fun m hm => ?_
  have hc : 0 < (d.choose m.2:ℝ) := by
    exact_mod_cast Nat.choose_pos (hm ▸ snd_le_qDeg m)
  have hk : (d.choose m.2 : ℝ) ≤ (d:ℝ) ^ m.2 := by
    exact_mod_cast Nat.choose_le_pow d m.2
  have h : ‖monomial (polar (probe d)) m‖ ≤ ((d:ℝ)^m.2)⁻¹ := by
    rw [monomial,norm_mul,norm_prod,quadratic_polar,norm_pow,probe_sq,inv_pow]
    refine mul_le_of_le_one_left (by positivity) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
    intro i _
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    fin_cases i <;> simp [polar,probe_le hd]
  rw [qWeight,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (inv_anti₀ hc hk)) (by positivity)

/-- Exact unweighted cost, including the radial inverse applied to the test harmonic. -/
theorem plain_price (n j : ℕ) (b : ℂ) {D : ℝ} (hD : 0 ≤ D) :
    IsLeast (prices Set.univ (fun _ => D) (n+2*j)
      (scale b (tagged j (power Complex.I n)))) (‖b‖ * 2^n * D) := by
  refine ⟨attain Complex.norm_I n j b (fun _ => D),fun x hx => ?_⟩
  have h := plain_lower hx hD
  simpa [scale,tagged,quadratic_polar,power_polar,norm_pow] using h

lemma scale_one (F : Z → ℂ) : scale 1 F = F := by funext z; simp [scale]

lemma tagged_zero (F : Z → ℂ) : tagged 0 F = F := by funext z; simp [tagged]

lemma base_price (n p : ℕ) :
    IsLeast (prices Set.univ (qWeight p n) n (power Complex.I n)) (2^n * (n+1:ℝ)^p) := by
  constructor
  · have h := attain Complex.norm_I n 0 1 (qWeight p n)
    simpa [scale_one,tagged_zero,show qWeight p n 0 = (n+1:ℝ)^p by simp [qWeight]] using h
  intro x hx
  simpa [power_polar,norm_pow] using binomial_lower hx

/-- The cost inequality from Section 5 is attained. -/
theorem radial_price (n p : ℕ) :
    IsLeast (prices Set.univ (qWeight p (n+2)) (n+2) (tagged 1 (power Complex.I n)))
      (2^n * (n+3:ℝ)^p / (n+2:ℝ)) := by
  constructor
  · have h := attain Complex.norm_I n 1 1 (qWeight p (n+2))
    have hw : qWeight p (n+2) 1 = (n+3:ℝ)^p / (n+2:ℝ) := by
      rw [qWeight,Nat.choose_one_right]
      push_cast
      ring
    simpa [scale_one,hw,mul_div_assoc] using h
  intro x hx
  have h := probe_lower hx (by omega)
  rw [tagged,power_polar,quadratic_polar,pow_one,norm_mul,norm_pow,Complex.norm_ofNat,
    probe_sq] at h
  push_cast at h
  convert h using 1
  ring

def inverse (a : ℂ) (n : ℕ) : Z → ℂ :=
  scale (((4*n+6:ℝ)⁻¹ : ℝ) : ℂ) (tagged 1 (power a n))

theorem inverse_price (n : ℕ) :
    IsLeast (prices Set.univ (fun _ => (n+3:ℝ)^2) (n+2) (inverse Complex.I n))
      (2^n * (n+3:ℝ)^2 / (4*n+6:ℝ)) := by
  unfold inverse
  have h := plain_price n 1 (((4*n+6:ℝ)⁻¹ : ℝ) : ℂ)
    (show 0 ≤ (n+3:ℝ)^2 by positivity)
  rw [Complex.norm_of_nonneg (by positivity)] at h
  convert h using 1
  ring

theorem power_price (n : ℕ) :
    IsLeast (prices Set.univ (fun _ => 1) n (power Complex.I n)) (2^n) := by
  simpa [scale_one,tagged_zero] using plain_price n 0 1 (zero_le_one : (0:ℝ) ≤ 1)

theorem tagged_price (n : ℕ) :
    IsLeast (prices Set.univ (fun _ => 1) (n+2) (tagged 1 (power Complex.I n))) (2^n) := by
  simpa [scale_one] using plain_price n 1 1 (zero_le_one : (0:ℝ) ≤ 1)

end StationaryEnds.GermQuotient.Harmonic
