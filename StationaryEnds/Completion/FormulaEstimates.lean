module

public import StationaryEnds.Completion.CoupledFixedPoint

/-!
# Size and Lipschitz estimates on the mixed ball

The same finite algebraic proof controls each expression in the ordinary
Hölder spaces and in all nested spaces. Inputs have order one in the
radius. Products add orders, and differences cost at most one order.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


abbrev Formula (ι : Type) := Fields ι → Scalar

/-- Simultaneous size and difference estimates. Both constants work uniformly
for the two scales, including every nested parameter D ≥ 1. -/
structure EstimateWith {ι : Type} (L : ι → ℕ) (j k : ℕ) (F : Formula ι) (C : ℝ) : Prop where
  nn : 0 ≤ C
  size : ∀ (s : Scale) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ U, InBall s L δ U →
    Bound s j (C * δ^k) (F U)
  diff : ∀ (s : Scale) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ U V,
    InBall s L δ U → InBall s L δ V → ∀ r : ℝ, 0 ≤ r → InBall s L r (U-V) →
      Bound s j (C * δ^(k-1) * r) (F U - F V)

def Estimate {ι : Type} (L : ι → ℕ) (j k : ℕ) (F : Formula ι) : Prop :=
  ∃ C, EstimateWith L j k F C

variable {ι : Type} {L : ι → ℕ} {j k m : ℕ} {F G : Formula ι}

namespace Estimate

theorem fixed {u : Scalar} (h : ∃ C, 0 ≤ C ∧ ∀ s : Scale, Bound s j C u) :
    Estimate L j 0 (fun _ => u) := by
  obtain ⟨C, hc, hu⟩ := h
  refine ⟨C, hc, fun s _ _ _ _ _ => ?_, fun s _ _ _ _ _ _ _ r hr _ => ?_⟩
  · rw [pow_zero, mul_one]
    exact hu s
  · rw [sub_self]
    exact (Bound.zero s j).mono (by positivity)

theorem const (L : ι → ℕ) (j : ℕ) (c : ℝ) :
    Estimate L j 0 (fun _ _ => c) :=
  fixed ⟨_, abs_nonneg c, fun s => Bound.const s j c⟩

theorem coord (L : ι → ℕ) (j : ℕ) (i : Fin 3) :
    Estimate L j 0 (fun _ => cproj i) :=
  fixed ⟨3, by norm_num, fun s => Bound.coord s j i⟩

theorem input (L : ι → ℕ) (i : ι) :
    Estimate L (L i) 1 (fun U => U i) := by
  refine ⟨1, zero_le_one, fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ h => ?_⟩
  · simpa using h i
  · simpa using h i

theorem lower (h : Estimate L j k F) (hj : m ≤ j) : Estimate L m k F := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, hC.nn, fun s δ hd he U hu => (hC.size s δ hd he U hu).lower hj,
    fun s δ hd he U V hu hv r hr huv => (hC.diff s δ hd he U V hu hv r hr huv).lower hj⟩

theorem weaken (h : Estimate L j k F) (hk : m ≤ k) : Estimate L j m F := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, hC.nn, ?_, ?_⟩
  · intro s δ hd he U hu
    exact (hC.size s δ hd he U hu).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le he hk) hC.nn)
  · intro s δ hd he U V hu hv r hr huv
    exact (hC.diff s δ hd he U V hu hv r hr huv).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le he (by omega)) hC.nn) hr)

theorem add (h : Estimate L j k F) (g : Estimate L j k G) :
    Estimate L j k (F+G) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  refine ⟨C+D, add_nonneg hC.nn hD.nn, ?_, ?_⟩
  · intro s δ hd he U hu
    rw [add_mul]
    exact (hC.size s δ hd he U hu).add (hD.size s δ hd he U hu)
  · intro s δ hd he U V hu hv r hr huv
    rw [add_mul, add_mul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (hC.diff s δ hd he U V hu hv r hr huv).add (hD.diff s δ hd he U V hu hv r hr huv)

theorem sub (h : Estimate L j k F) (g : Estimate L j k G) :
    Estimate L j k (F-G) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  refine ⟨C+D, add_nonneg hC.nn hD.nn, ?_, ?_⟩
  · intro s δ hd he U hu
    rw [add_mul]
    exact (hC.size s δ hd he U hu).sub (hD.size s δ hd he U hu)
  · intro s δ hd he U V hu hv r hr huv
    rw [add_mul, add_mul, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    exact (hC.diff s δ hd he U V hu hv r hr huv).sub (hD.diff s δ hd he U V hu hv r hr huv)

theorem deriv (h : Estimate L (j+1) k F) (a : Fin 3) :
    Estimate L j k (fun U => dd a (F U)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, hC.nn, fun s δ hd he U hu => (hC.size s δ hd he U hu).deriv a,
    fun s δ hd he U V hu hv r hr huv =>
      (hC.size s δ hd he U hu).deriv_sub (hC.size s δ hd he V hv)
        (hC.diff s δ hd he U V hu hv r hr huv) a⟩

theorem radial (h : Estimate L 1 k F) {c : ℕ} (hc : 1 ≤ c) :
    Estimate L 1 k (fun U => radAvg c (F U)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, hC.nn, fun s δ hd he U hu => (hC.size s δ hd he U hu).radial hc,
    fun s δ hd he U V hu hv r hr huv =>
      (hC.size s δ hd he U hu).radial_sub (hC.size s δ hd he V hv)
        (hC.diff s δ hd he U V hu hv r hr huv) hc⟩

theorem mul (h : Estimate L j k F) (g : Estimate L j m G) :
    Estimate L j (k+m) (F*G) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := g
  let E := 8 * 2^j * C * D
  have he0 : 0 ≤ E := by unfold E; have := hC.nn; have := hD.nn; positivity
  refine ⟨E+E, add_nonneg he0 he0, ?_, ?_⟩
  · intro s δ hd he U hu
    refine ((hC.size s δ hd he U hu).mul (hD.size s δ hd he U hu)).mono ?_
    refine le_trans (b := E * δ^(k+m)) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he0) (by positivity))
    unfold E
    rw [pow_add]
    ring
  · intro s δ hd he U V hu hv r hr huv
    have h1 := (hC.diff s δ hd he U V hu hv r hr huv).mul (hD.size s δ hd he U hu)
    have h2 := (hC.size s δ hd he V hv).mul (hD.diff s δ hd he U V hu hv r hr huv)
    have ha : Bound s j (E * δ^(k+m-1) * r) ((F U - F V) * G U) := by
      refine h1.mono (le_trans (b := E * δ^(k-1+m) * r) (le_of_eq ?_) ?_)
      · unfold E; rw [pow_add]; ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hd.le he (by omega)) he0) hr
    have hb : Bound s j (E * δ^(k+m-1) * r) (F V * (G U - G V)) := by
      refine h2.mono (le_trans (b := E * δ^(k+(m-1)) * r) (le_of_eq ?_) ?_)
      · unfold E; rw [pow_add]; ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hd.le he (by omega)) he0) hr
    rw [add_mul, add_mul, Pi.mul_apply, Pi.mul_apply,
      show F U * G U - F V * G V = (F U - F V) * G U + F V * (G U - G V) by ring]
    exact ha.add hb

theorem zero (L : ι → ℕ) (j k : ℕ) : Estimate L j k 0 := by
  exact ⟨0, le_rfl,
    fun s _ _ _ _ _ => by rw [zero_mul]; exact Bound.zero s j,
    fun s _ _ _ _ _ _ _ _ _ _ => by simp only [zero_mul, Pi.zero_apply, sub_self]; exact Bound.zero s j⟩

theorem sum {α : Type} (S : Finset α) (Φ : α → Formula ι)
    (h : ∀ i, Estimate L j k (Φ i)) : Estimate L j k (∑ i ∈ S, Φ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem sum_apply {α : Type} [Fintype α] {Φ : α → Formula ι}
    (h : ∀ i, Estimate L j k (Φ i)) : Estimate L j k (fun U => ∑ i, Φ i U) := by
  simp_rw [← Finset.sum_apply]
  exact sum _ Φ h

end Estimate

theorem common_estimate {α : Type} [Fintype α] {ord : α → ℕ} {Φ : α → Formula ι}
    (h : ∀ i, Estimate L (ord i) k (Φ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, EstimateWith L (ord i) k (Φ i) C := by
  choose C hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => (hC i).nn), ?_⟩
  intro i
  have hle : C i ≤ ∑ j, C j := Finset.single_le_sum (fun i _ => (hC i).nn) (Finset.mem_univ i)
  refine ⟨(hC i).nn.trans hle, ?_, ?_⟩
  · intro s δ hd he U hu
    exact ((hC i).size s δ hd he U hu).mono (mul_le_mul_of_nonneg_right hle (by positivity))
  · intro s δ hd he U V hu hv r hr huv
    exact ((hC i).diff s δ hd he U V hu hv r hr huv).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hr)

end StationaryEnds.Completion.Coupled
