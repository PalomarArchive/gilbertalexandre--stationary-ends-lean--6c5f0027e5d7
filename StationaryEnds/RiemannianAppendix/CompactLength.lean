module

public import StationaryEnds.RiemannianAppendix.LoopArclength

/-!
# Minimizers on compact length spaces

Mark a nearly minimizing arc by distance from its starting point.
Any two marked points are within the requisite distance up to the
total length excess, independently of the choice of hitting times.
Product compactness removes the excess simultaneously at all times.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {P : Type*} [MetricSpace P]

def Intrinsic (P : Type*) [MetricSpace P] : Prop :=
  ∀ x y : P, ∀ ε : ℝ, 0 < ε → ∃ p : ℝ → P, ContinuousOn p (Icc 0 1) ∧
    p 0 = x ∧ p 1 = y ∧ eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal (dist x y + ε)

namespace Intrinsic

theorem excess {p : ℝ → P} {ε : ℝ} (hε : 0 < ε)
    (hp : eVariationOn p (Icc 0 1) ≤ ENNReal.ofReal (dist (p 0) (p 1) + ε))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (p s) (p t) ≤ |dist (p 0) (p s) - dist (p 0) (p t)| + ε := by
  have aux {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (h : r ≤ u) :
      dist (p 0) (p r) + dist (p r) (p u) + dist (p u) (p 1) ≤ dist (p 0) (p 1) + ε := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) dist_nonneg,ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← edist_dist,← edist_dist,← edist_dist]
    have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    rw [← inter_self (Icc (0:ℝ) 1), ← eVariationOn.Icc_add_Icc p hu.1 hu.2 hu,
      ← eVariationOn.Icc_add_Icc p hr.1 h hr] at hp
    refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) hp
    · exact eVariationOn.edist_le p ⟨h₀,left_mem_Icc.mpr hr.1⟩ ⟨hr,right_mem_Icc.mpr hr.1⟩
    · exact eVariationOn.edist_le p ⟨hr,left_mem_Icc.mpr h⟩ ⟨hu,right_mem_Icc.mpr h⟩
    · exact eVariationOn.edist_le p ⟨hu,left_mem_Icc.mpr hu.2⟩ ⟨h₁,right_mem_Icc.mpr hu.2⟩
  rcases le_total s t with h|h
  · linarith [aux hs ht h,dist_triangle (p 0) (p t) (p 1),
      neg_le_abs (dist (p 0) (p s) - dist (p 0) (p t))]
  rw [dist_comm (p s)]
  linarith [aux ht hs h,dist_triangle (p 0) (p s) (p 1),
    le_abs_self (dist (p 0) (p s) - dist (p 0) (p t))]

def marks (x y : P) (ε : ℝ) := {q : ℝ → P |
    (∀ s ∈ Icc 0 1, dist x (q s) = dist x y * s) ∧
    dist (q 1) y ≤ ε ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (q s) (q t) ≤ dist x y * dist s t + ε}

theorem feasible (h : Intrinsic P) (x y : P) {ε : ℝ} (hε : 0 < ε) : (marks x y ε).Nonempty := by
  obtain ⟨p,hp,rfl,rfl,hl⟩ := h x y ε hε
  let d := dist (p 0) (p 1)
  have hc : ContinuousOn (fun t => dist (p 0) (p t)) (Icc 0 1) :=
    fun t ht => continuousWithinAt_const.dist (hp t ht)
  have hex (s : ℝ) (hs : s ∈ Icc 0 1) :
      ∃ t ∈ Icc (0:ℝ) 1, dist (p 0) (p t) = d * s := by
    apply intermediate_value_Icc zero_le_one hc
    rw [dist_self]
    exact ⟨mul_nonneg dist_nonneg hs.1,mul_le_of_le_one_right dist_nonneg hs.2⟩
  choose! τ ht he using hex
  refine ⟨p ∘ τ,he,?_,?_⟩
  · have hb := excess hε hl (ht 1 (by simp)) (right_mem_Icc.mpr zero_le_one)
    simpa [he 1 (by simp),d] using hb
  intro s hs t ht'
  have hb := excess hε hl (ht s hs) (ht t ht')
  rw [he _ hs,he _ ht',← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ d from dist_nonneg),
    ← Real.dist_eq] at hb
  exact hb

theorem marks_closed (x y : P) (ε : ℝ) : IsClosed (marks x y ε) := by
  unfold marks
  simp only [ofPred_and,ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro _
    exact isClosed_eq (by fun_prop) continuous_const
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) continuous_const
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

theorem marks_mono (x y : P) : Monotone (marks x y) := by
  intro a b hab q hq
  exact ⟨hq.1,hq.2.1.trans hab,fun s hs t ht =>
    (hq.2.2 s hs t ht).trans (add_le_add_right hab _)⟩

theorem geodesic [CompactSpace P] (h : Intrinsic P) (x y : P) :
    ∃ q : ℝ → P, q 0 = x ∧ q 1 = y ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (q s) (q t) ≤ dist x y * dist s t := by
  let Q : Ioi (0:ℝ) → Set (ℝ → P) := fun ε => marks x y ε
  have hd : Directed (· ⊇ ·) Q :=
    fun a b => ⟨⟨min a b,lt_min a.property b.property⟩,
      marks_mono x y (min_le_left _ _),marks_mono x y (min_le_right _ _)⟩
  have hc : ∀ i, IsClosed (Q i) := fun _ => marks_closed _ _ _
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Q hd
    (fun ε => feasible h x y ε.property) (fun ε => (hc ε).isCompact) hc
  have hm (ε : ℝ) (hε : 0 < ε) : q ∈ marks x y ε := mem_iInter.mp hq ⟨ε,hε⟩
  refine ⟨q,?_,?_,fun s hs t ht => ?_⟩
  · simpa [eq_comm] using (hm 1 one_pos).1 0 (left_mem_Icc.mpr zero_le_one)
  · exact dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => by
      simpa using (hm ε hε).2.1)
  exact le_of_forall_pos_le_add fun ε hε => (hm ε hε).2.2 s hs t ht

theorem minimize [CompactSpace P] (h : Intrinsic P) : HasMinimizers P := by
  intro x y
  obtain ⟨q,hx,hy,hl⟩ := h.geodesic x y
  have hh : LipschitzOnWith (dist x y).toNNReal q (Icc 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa [Real.coe_toNNReal _ dist_nonneg] using hl)
  refine ⟨q,hh.continuousOn,hx,hy,?_⟩
  have hb := variation_bound (p := q) (u := fun t => dist x y * t) (fun s hs t ht hst => by
    simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_sub] using hl t ht s hs)
  simpa using hb

end Intrinsic

end Cut

end StationaryEnds.RiemannianAppendix
