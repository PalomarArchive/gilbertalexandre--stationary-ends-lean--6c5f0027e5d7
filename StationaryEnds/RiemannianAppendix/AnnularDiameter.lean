module

public import StationaryEnds.RiemannianAppendix.AnnularPacking

/-!
# Uniform diameter from small-scale distance comparison

An annulus of fixed ratio is covered by uniformly many small
ambient balls. In a connected set covered by them, sample points
at equal increments of intrinsic distance from a fixed base point.
A large intrinsic diameter would require more balls than available.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


variable {X : Type*} [MetricSpace X] {o : X} {R c K : ℝ} {N : ℕ}

namespace Cut

def AnnularNet (o : X) (R c : ℝ) (N : ℕ) :=
  ∃ B : Finset X, B.card ≤ N ∧
    ball o (20*R) \ ball o R ⊆ ⋃ p ∈ B, ball p (c/4*R)

end Cut

namespace ExteriorNormals

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NoncompactSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {r₀ : ℝ} (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
include G hr

theorem wide_cover (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ᶠ S : ℝ in atTop, ∃ B : Finset X, B.card ≤ N ∧
      ball o (2^m * S) \ ball o S ⊆ ⋃ p ∈ B, ball p (a * S) := by
  classical
  induction m generalizing a with
  | zero =>
    refine ⟨0,Eventually.of_forall fun S => ⟨∅,by simp,?_⟩⟩
    simp
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih (half_pos ha)
    obtain ⟨M,_,hM⟩ := G.shell_cover_at hr ha
    refine ⟨M+N,?_⟩
    filter_upwards [hM,(tendsto_id.const_mul_atTop
      (by norm_num : (0:ℝ)<2)).eventually hN] with S hs ht
    obtain ⟨A,_,hA,ha,_⟩ := hs
    obtain ⟨B,hB,hb⟩ := ht
    refine ⟨A∪B,(Finset.card_union_le _ _).trans (Nat.add_le_add hA hB),?_⟩
    rintro z ⟨hz,hz'⟩
    by_cases h : z ∈ ball o (2*S)
    · obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (ha ⟨h,hz'⟩)
      exact mem_iUnion₂.mpr ⟨p,Finset.mem_union_left _ hp,he⟩
    rw [pow_succ,mul_assoc] at hz
    obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (hb ⟨hz,h⟩)
    refine mem_iUnion₂.mpr ⟨p,Finset.mem_union_right _ hp,?_⟩
    rwa [show a * S = a/2 * (2*S) by ring]

theorem nets (hc : 0 < c) :
    ∃ N : ℕ, ∀ᶠ S : ℝ in atTop, Cut.AnnularNet o S c N := by
  obtain ⟨N,hN⟩ := G.wide_cover hr 5 (div_pos hc (by norm_num : (0:ℝ)<4))
  refine ⟨N,?_⟩
  filter_upwards [hN,eventually_gt_atTop (0:ℝ)] with S hs hp
  obtain ⟨B,hB,hb⟩ := hs
  refine ⟨B,hB,fun z hz => hb ⟨?_,hz.2⟩⟩
  exact ball_subset_ball (by norm_num; linarith) hz.1

end ExteriorNormals


namespace Cut.AnnularNet

variable {P : Type*} [MetricSpace P] [PreconnectedSpace P]

theorem diameter (h : AnnularNet o R c N) (hc : 0 < c) (hR : 0 < R) (hK : 0 < K)
    (e : P → X) (hs : ∀ p, e p ∈ ball o (20*R) \ ball o R)
    (he : ∀ p q, dist (e p) (e q) ≤ c*R → dist p q ≤ K * dist (e p) (e q) / R)
    (x y : P) : dist x y ≤ N * (K*c) := by
  classical
  by_contra! hn
  obtain ⟨B,hB,hcov⟩ := h
  have hd (j : Fin (N+1)) : ∃ p : P, dist x p = (j.val : ℝ) * (K*c) := by
    have hj : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    refine intermediate_value_univ x y (continuous_const.dist continuous_id) ?_
    exact ⟨by simp; positivity,(mul_le_mul_of_nonneg_right hj (by positivity)).trans hn.le⟩
  choose p hp using hd
  have hq (j : Fin (N+1)) : ∃ q : B, dist (e (p j)) q.val < c/4*R := by
    obtain ⟨q,hq,he⟩ := mem_iUnion₂.mp (hcov (hs (p j)))
    exact ⟨⟨q,hq⟩,mem_ball.mp he⟩
  choose q hq using hq
  have hi : Function.Injective q := by
    intro i j heq
    by_contra hn
    wlog hij : i.val < j.val generalizing i j
    · exact this heq.symm (Ne.symm hn) (lt_of_le_of_ne (not_lt.mp hij) (mt Fin.ext (Ne.symm hn)))
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have h₁ := hq i
    rw [heq] at h₁
    have hsmall : dist (e (p i)) (e (p j)) < c * R := by
      refine (dist_triangle _ (q j).val _).trans_lt ?_
      rw [dist_comm (q j).val]
      linarith [hq j,mul_pos hc hR]
    have hfar : dist (p i) (p j) < K * c :=
      (he _ _ hsmall.le).trans_lt ((div_lt_iff₀ hR).mpr (by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left hsmall hK))
    linarith [dist_triangle x (p i) (p j),hp i,hp j,
      mul_le_mul_of_nonneg_right hij' (mul_pos hK hc).le]
  have hcard := Fintype.card_le_of_injective q hi
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  omega

end Cut.AnnularNet

end StationaryEnds.RiemannianAppendix
