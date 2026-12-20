module

public import StationaryEnds.RiemannianAppendix.NetDistances

/-!
# Controlling every derivative needed on the lifted balls
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric Real
open scoped ContDiff

variable {P : Type} [MetricSpace P] {n N : ℕ} {δ M : ℝ}

namespace NetDistances

lemma jet_sum {f : Fin n → E3 → ℝ} {x : E3} {k : ℕ} {D : ℝ}
    (h : ∀ i, JetAt k D (f i) x) (S : Finset (Fin n)) :
    JetAt k (S.card * D) (fun y => ∑ i ∈ S, f i y) x := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using JetAt.constant k x (0:ℝ)
  | @insert i S hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm]
    exact (h i).sum ih

/-- A common jet bound depending on the scale, the number of balls
and the distance estimates. No lower bound on chart volume enters. -/
theorem uniform_jets (δ : ℝ) (N k : ℕ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type) [MetricSpace P] (n : ℕ) (A : NetDistances P n δ),
      n ≤ N → ∀ (φ : E3 → P) (x : E3),
        (∀ i, JetAt k M (A.d i ∘ φ) x) → ∀ i, JetAt k C (A.partition.ψ i ∘ φ) x := by
  obtain ⟨B,hB,h⟩ := JetAt.compose_compact (E := E3) (isCompact_closedBall (0:ℝ) M)
    (b := bump δ) (fun _ _ => (bump_smooth δ).contDiffAt) k hM
  let D := 1 + (1 + (N:ℝ)) * B
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have h₀ : B ≤ D := by unfold D; nlinarith [mul_nonneg (Nat.cast_nonneg N) hB]
  let S := Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) (N:ℝ)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1 / z.2) p :=
    fun _ hp => contDiffAt_fst.div contDiffAt_snd (zero_lt_one.trans_le hp.2.1).ne'
  obtain ⟨C,hC,hc⟩ := JetAt.compose_compact (E := E3) hs hf k hD
  refine ⟨C,hC,?_⟩
  intro P _ n A hn φ x hd i
  have hw (j : Fin n) : JetAt k B (A.weight j ∘ φ) x :=
    h _ _ (hd j) (by rw [mem_closedBall,dist_zero_right]; exact (hd j).value)
  have ht : JetAt k D (A.total ∘ φ) x := by
    have hu := jet_sum hw Finset.univ
    simp only [Finset.card_univ,Fintype.card_fin] at hu
    have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
    exact hu.mono le_rfl (by unfold D; nlinarith [mul_le_mul_of_nonneg_right hn' hB])
  apply hc _ x (((hw i).mono le_rfl h₀).pair ht)
  exact ⟨A.weight_bounds _ _,(A.total_bounds _).1,
    (A.total_bounds _).2.trans (by exact_mod_cast hn)⟩

lemma div_dist {x y a b : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dist (x/a) (y/b) ≤ dist x y + dist a b := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,
    show x/a - y/b = (x-y)/a + y * (b-a)/(a*b) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos ha',abs_of_pos (mul_pos ha' hb'),abs_mul,abs_sub_comm b a,
    abs_of_nonneg hy.1]
  exact add_le_add (div_le_self (abs_nonneg _) ha)
    ((div_le_self (mul_nonneg hy.1 (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le ha hb)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hy.2))

/-- One Lipschitz constant works on the entire piece. -/
theorem uniform_lip (δ : ℝ) (N : ℕ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type) [MetricSpace P] (n : ℕ) (A : NetDistances P n δ),
      n ≤ N → (∀ i x, ‖A.d i x‖ ≤ M) →
      (∀ i x y, dist (A.d i x) (A.d i y) ≤ M * dist x y) →
      ∀ i x y, dist (A.partition.ψ i x) (A.partition.ψ i y) ≤ C * dist x y := by
  have hc : ContDiff ℝ 1 (bump δ) := (bump_smooth δ).of_le (by simp)
  obtain ⟨L,hL⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℝ) M)
  have hm := zero_le_one.trans hM
  refine ⟨(1 + (N:ℝ)) * (L:ℝ) * M,by positivity,?_⟩
  intro P _ n A hn hd hl i x y
  have hv (j : Fin n) (z : P) : A.d j z ∈ closedBall (0:ℝ) M := by
    rw [mem_closedBall,dist_zero_right]
    exact hd j z
  have hw (j : Fin n) : dist (A.weight j x) (A.weight j y) ≤ (L:ℝ) * (M * dist x y) :=
    (hL.dist_le_mul _ (hv j x) _ (hv j y)).trans (mul_le_mul_of_nonneg_left (hl j x y) L.coe_nonneg)
  have ht : dist (A.total x) (A.total y) ≤ (n:ℝ) * ((L:ℝ) * (M * dist x y)) := by
    apply (dist_sum_sum_le Finset.univ (fun j => A.weight j x) (fun j => A.weight j y)).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  apply (div_dist (A.weight_bounds i y) (A.total_bounds x).1 (A.total_bounds y).1).trans
  apply (add_le_add (hw i) ht).trans
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  rw [← one_add_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hn' _) (by positivity)

end NetDistances

end StationaryEnds.RiemannianAppendix.Cut
