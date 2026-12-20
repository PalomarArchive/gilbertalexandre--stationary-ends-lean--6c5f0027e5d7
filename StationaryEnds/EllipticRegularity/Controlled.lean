module

public import StationaryEnds.EllipticRegularity.ScaledSobolev
public import StationaryEnds.EllipticRegularity.Majorants
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Controlled functions and polynomial composition

A smooth function `f` is *controlled* at order `k` on `B(x₀, ρ)` with constant `C`, relative to an
`L²` majorant sequence `y` and a sup majorant sequence `s`, if all its derivatives of order `j ≤ k`
have `L²` norm at most `C y_j` and all its derivatives of order `j ≤ k/2` are bounded by `C s_j`
(`Ctrl`). Controlled functions are closed under sums, constants and, whenever the majorants satisfy
the convolution inequalities of `Majorants.lean`, under products (`Ctrl.add`, `Ctrl.const`,
`Ctrl.mul`). Consequently a polynomial in controlled atoms is controlled with a constant depending
only on the polynomial, the atom constant and the convolution constant (`ctrl_eval`): this is the
Cauchy–Friedman majorant for polynomial nonlinearities.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric Finset
open scoped ContDiff

/-- `f` is controlled at order `k` on `B(x₀, ρ)` with constant `C` relative to `(y, s)`. -/
def Ctrl (x₀ : R3) (y s : ℕ → ℝ) (f : R3 → ℝ) (k : ℕ) (ρ C : ℝ) : Prop :=
  (∀ j ≤ k, LB x₀ f j ρ (C * y j)) ∧ ∀ j, 2 * j ≤ k → SB x₀ f j ρ (C * s j)

theorem ddl_zero : ∀ l : List (Fin 3), ddl l (fun _ : R3 => (0 : ℝ)) = fun _ => 0
  | [] => rfl
  | a :: l => ddl_const_of_ne_nil 0 (List.cons_ne_nil a l)

theorem Ctrl.mono {x₀ : R3} {y s : ℕ → ℝ} {f : R3 → ℝ} {k : ℕ} {ρ C C' : ℝ}
    (h : Ctrl x₀ y s f k ρ C) (hy : ∀ j, 0 ≤ y j) (hs : ∀ j, 0 ≤ s j) (hC : C ≤ C') :
    Ctrl x₀ y s f k ρ C' :=
  ⟨fun j hj => (h.1 j hj).mono_bound (mul_le_mul_of_nonneg_right hC (hy j)),
    fun j hj => (h.2 j hj).mono_bound (mul_le_mul_of_nonneg_right hC (hs j))⟩

theorem Ctrl.add {x₀ : R3} {y s : ℕ → ℝ} {f g : R3 → ℝ} {k : ℕ} {ρ C₁ C₂ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h₁ : Ctrl x₀ y s f k ρ C₁)
    (h₂ : Ctrl x₀ y s g k ρ C₂) : Ctrl x₀ y s (fun x => f x + g x) k ρ (C₁ + C₂) := by
  refine ⟨fun j hj l hl => ?_, fun j hj l hl x hx => ?_⟩
  · rw [ddl_add hf hg l, add_mul]
    exact (nb_add_le (contDiff_ddl hf l).continuous (contDiff_ddl hg l).continuous x₀ ρ).trans
      (add_le_add (h₁.1 j hj l hl) (h₂.1 j hj l hl))
  · rw [ddl_add hf hg l, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁.2 j hj l hl x hx) (h₂.2 j hj l hl x hx))

theorem Ctrl.const {x₀ : R3} {y s : ℕ → ℝ} (hy : ∀ j, 1 ≤ y j) (hs : ∀ j, 1 ≤ s j) (c : ℝ)
    (k : ℕ) {ρ V : ℝ} (hV : volume.real (ball x₀ ρ) ≤ V) :
    Ctrl x₀ y s (fun _ => c) k ρ (|c| * (1 + √V)) := by
  have hV0 : 0 ≤ V := measureReal_nonneg.trans hV
  have hC : 0 ≤ |c| * (1 + √V) := by positivity
  refine ⟨fun j _ l hl => ?_, fun j _ l hl x _ => ?_⟩
  · rcases l with _ | ⟨a, l⟩
    · rw [ddl_nil, nb_const]
      calc |c| * √(volume.real (ball x₀ ρ)) ≤ |c| * (1 + √V) := by
            gcongr
            linarith [Real.sqrt_le_sqrt hV, Real.sqrt_nonneg V]
        _ = |c| * (1 + √V) * 1 := by ring
        _ ≤ |c| * (1 + √V) * y j := by gcongr; exact hy j
    · rw [ddl_const_of_ne_nil c (List.cons_ne_nil a l), nb_zero]
      exact mul_nonneg hC (zero_le_one.trans (hy j))
  · rcases l with _ | ⟨a, l⟩
    · rw [ddl_nil]
      calc |c| = |c| * 1 * 1 := by ring
        _ ≤ |c| * (1 + √V) * s j := by
            gcongr
            · linarith [Real.sqrt_nonneg V]
            · exact hs j
    · rw [ddl_const_of_ne_nil c (List.cons_ne_nil a l), abs_zero]
      exact mul_nonneg hC (zero_le_one.trans (hs j))

/-- Convolution inequalities for the majorant pair `(y, s)` with constant `K`. -/
def ConvOK (y s : ℕ → ℝ) (K : ℝ) : Prop :=
  (∀ j, ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
      (if 2 * i ≤ j then s i * y (j - i) else y i * s (j - i)) ≤ K * y j) ∧
    ∀ j, ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (s i * s (j - i)) ≤ K * s j

theorem convOK_shift {q : ℝ} (hq : Big q) {e : ℕ} (he : e ≤ 1) :
    ConvOK (fun j => Aq q (j + e)) (fun j => Sq q (j + e)) (2 ^ 55) :=
  ⟨fun j => conv_A hq he j, fun j => conv_S hq he j⟩

theorem Ctrl.mul {x₀ : R3} {y s : ℕ → ℝ} {K : ℝ} (hK : ConvOK y s K) (hs0 : ∀ j, 0 ≤ s j)
    {f g : R3 → ℝ} {k : ℕ} {ρ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h₁ : Ctrl x₀ y s f k ρ C₁)
    (h₂ : Ctrl x₀ y s g k ρ C₂) : Ctrl x₀ y s (fun x => f x * g x) k ρ (K * C₁ * C₂) := by
  have hsf : ∀ i, 0 ≤ C₁ * s i := fun i => mul_nonneg hC₁ (hs0 i)
  have hsg : ∀ i, 0 ≤ C₂ * s i := fun i => mul_nonneg hC₂ (hs0 i)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have h := nb_ddl_mul_le hf hg (k := j) (sf := fun i => C₁ * s i) (yf := fun i => C₁ * y i)
      (sg := fun i => C₂ * s i) (yg := fun i => C₂ * y i) hsf hsg
      (fun i hi => h₁.2 i (by omega)) (fun i hi => h₁.1 i (by omega))
      (fun i hi => h₂.2 i (by omega)) (fun i hi => h₂.1 i (by omega))
    refine h.mono_bound ?_
    calc ∑ i ∈ range (j + 1), (j.choose i : ℝ) * pterm (fun i => C₁ * s i)
          (fun i => C₁ * y i) (fun i => C₂ * s i) (fun i => C₂ * y i) j i =
        C₁ * C₂ * ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
          (if 2 * i ≤ j then s i * y (j - i) else y i * s (j - i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold pterm
          split_ifs <;> ring
      _ ≤ C₁ * C₂ * (K * y j) := by gcongr; exact hK.1 j
      _ = K * C₁ * C₂ * y j := by ring
  · have h := abs_ddl_mul_le hf hg (k := j) (sf := fun i => C₁ * s i)
      (sg := fun i => C₂ * s i) hsf (fun i hi => h₁.2 i (by omega)) (fun i hi => h₂.2 i (by omega))
    refine h.mono_bound ?_
    calc ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (C₁ * s i * (C₂ * s (j - i))) =
        C₁ * C₂ * ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (s i * s (j - i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ C₁ * C₂ * (K * s j) := by gcongr; exact hK.2 j
      _ = K * C₁ * C₂ * s j := by ring

/-! ### Polynomials in controlled atoms -/

theorem contDiff_eval_comp {ι : Type*} (p : MvPolynomial ι ℝ) {a : ι → R3 → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : ContDiff ℝ ∞ (fun x => MvPolynomial.eval (fun i => a i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (ha n)

/-- **Cauchy–Friedman majorant for polynomial compositions.** A polynomial in atoms controlled
with constant `C₀` is controlled with a constant depending only on the polynomial, `C₀`, the
convolution constant `K` and a volume bound `V`; it is uniform in the order `k`, the ball and the
majorant sequences. -/
theorem ctrl_eval {ι : Type*} (p : MvPolynomial ι ℝ) {C₀ K V : ℝ} (hC₀ : 0 ≤ C₀)
    (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : R3) (y s : ℕ → ℝ) (k : ℕ) (ρ : ℝ) (a : ι → R3 → ℝ),
      (∀ j, 1 ≤ y j) → (∀ j, 1 ≤ s j) → ConvOK y s K → volume.real (ball x₀ ρ) ≤ V →
      (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, Ctrl x₀ y s (a i) k ρ C₀) →
      Ctrl x₀ y s (fun x => MvPolynomial.eval (fun i => a i x) p) k ρ C := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨|c| * (1 + √V), by positivity, fun x₀ y s k ρ a hy hs _ hvol _ _ => ?_⟩
    simpa using Ctrl.const hy hs c k hvol
  | add p q hp hq =>
    obtain ⟨Cp, hCp, hp⟩ := hp
    obtain ⟨Cq, hCq, hq⟩ := hq
    refine ⟨Cp + Cq, by positivity, fun x₀ y s k ρ a hy hs hc hvol ha hat => ?_⟩
    simpa using (hp x₀ y s k ρ a hy hs hc hvol ha hat).add (contDiff_eval_comp p ha)
      (contDiff_eval_comp q ha) (hq x₀ y s k ρ a hy hs hc hvol ha hat)
  | mul_X p n hp =>
    obtain ⟨Cp, hCp, hp⟩ := hp
    refine ⟨K * Cp * C₀, by positivity, fun x₀ y s k ρ a hy hs hc hvol ha hat => ?_⟩
    simpa using Ctrl.mul hc (fun j => zero_le_one.trans (hs j)) hCp hC₀ (contDiff_eval_comp p ha)
      (ha n) (hp x₀ y s k ρ a hy hs hc hvol ha hat) (hat n)

end StationaryEnds.Elliptic
