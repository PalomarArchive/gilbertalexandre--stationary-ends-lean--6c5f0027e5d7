module

public import StationaryEnds.RiemannianAppendix.LoopPeriods
public import StationaryEnds.RiemannianAppendix.SardCompactness

/-!
# Uniform regular bands for bounded families of circle maps

For each limiting lift the critical values, with all their integer
translates, form a null set. Choose one point outside this union for
all charts at once. Compactness on the smaller ball makes regularity
stable under uniform first-order convergence. This gives a common
positive lower bound on both band width and differential strength.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Module


namespace Cut.Sard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

theorem circle_dist (x y : ℝ) : dist (x : Circle) (y : Circle) ≤ dist x y := by
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq,Real.dist_eq]
  simpa using round_le (x-y) 0

def StrongOn (f : E → ℝ) (a w : ℝ) : Prop :=
  ∀ x ∈ closedBall (0:E) 1, ∀ t ∈ Icc a (a+w), (f x : Circle) = (t : Circle) →
    w ≤ ‖fderiv ℝ f x‖

def Band (f : ι → E → ℝ) (w : ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ a+w ≤ 1 ∧ ∀ i, StrongOn (f i) a w

omit [NormedSpace ℝ E] in
theorem small_ball : closedBall (0:E) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)

variable [FiniteDimensional ℝ E]

/-- A regular value simultaneously on every lift, taken modulo one. -/
theorem common_regular {g : ι → E → ℝ}
    (h : ∀ i, ContDiffOn ℝ (order (finrank ℝ E)) (g i) (ball 0 2)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ i, ∀ x ∈ closedBall (0:E) 1,
      (g i x : Circle) = (t : Circle) → fderiv ℝ (g i) x ≠ 0 := by
  let A := fun (i : ι) (k : ℤ) => (fun x => g i x - k) ''
    {x | x ∈ ball 0 2 ∧ fderiv ℝ (g i) x = 0}
  have hA : ∀ i k, volume (A i k) = 0 := by
    intro i k
    have h' := sard (f := fun x => g i x - k) (s := ball 0 2) (fun x hx =>
      ((h i).contDiffAt (isOpen_ball.mem_nhds hx)).sub contDiffAt_const)
    simpa only [A,fderiv_sub_const] using h'
  have hB : volume (⋃ i, ⋃ k, A i k) = 0 :=
    measure_iUnion_null (fun i => measure_iUnion_null (hA i))
  have hb : (Ioo (0:ℝ) 1 \ (⋃ i, ⋃ k, A i k)).Nonempty := by
    by_contra h₀
    have hm := measure_sdiff_null (s := Ioo (0:ℝ) 1) hB
    rw [not_nonempty_iff_eq_empty.mp h₀,measure_empty,Real.volume_Ioo] at hm
    simp at hm
  obtain ⟨t,ht,ht'⟩ := hb
  refine ⟨t,ht,fun i x hx he hd => ht' ?_⟩
  have hz : ((g i x - t : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  have hk' : (k:ℝ) = g i x - t := by simpa using hk
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,x,⟨small_ball hx,hd⟩,by linarith⟩⟩

theorem regular_gap {g : E → ℝ}
    (h : ContDiffOn ℝ (order (finrank ℝ E)) g (ball 0 2)) {a : ℝ}
    (ha : ∀ x ∈ closedBall (0:E) 1, (g x : Circle) = (a : Circle) → fderiv ℝ g x ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ closedBall (0:E) 1,
      L ≤ dist (g x : Circle) (a : Circle) + ‖fderiv ℝ g x‖ := by
  have hc := (AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn h.continuousOn
  have hd := h.continuousOn_fderiv_of_isOpen isOpen_ball
    (by exact_mod_cast order_pos (finrank ℝ E))
  let m := fun x => dist (g x : Circle) (a : Circle) + ‖fderiv ℝ g x‖
  have h₁ : ContinuousOn m (ball 0 2) := fun x hx =>
    ((hc x hx).dist continuousWithinAt_const).add (hd.norm x hx)
  refine (isCompact_closedBall 0 1).exists_forall_le' (h₁.mono small_ball) ?_
  intro x hx
  by_cases he : (g x : Circle) = (a : Circle)
  · exact add_pos_of_nonneg_of_pos dist_nonneg (norm_pos_iff.mpr (ha x hx he))
  · exact add_pos_of_pos_of_nonneg (dist_pos.mpr he) (norm_nonneg _)

theorem regular_stable {f : ℕ → E → ℝ} {g : E → ℝ} {w : ℕ → ℝ} {a : ℝ}
    (h : Limit f g (order (finrank ℝ E))) (hw : Tendsto w atTop (𝓝 0))
    (ha : ∀ x ∈ closedBall (0:E) 1, (g x : Circle) = (a : Circle) → fderiv ℝ g x ≠ 0) :
    ∀ᶠ n in atTop, StrongOn (f n) a (w n) := by
  obtain ⟨L,hL,hg⟩ := regular_gap h.smooth ha
  have h₁ := Metric.tendstoUniformlyOn_iff.mp h.values (L/4) (by positivity)
  have h₂ := Metric.tendstoUniformlyOn_iff.mp (h.derivatives (order_pos _)) (L/4) (by positivity)
  filter_upwards [h₁,h₂,hw.eventually (gt_mem_nhds (show 0 < L/4 by positivity))] with n hn hd hw'
  intro x hx t ht he
  have h₃ := (circle_dist _ _).trans_lt (hn x (small_ball hx))
  rw [he] at h₃
  have h₄ := (norm_sub_norm_le _ _).trans_lt (show ‖fderiv ℝ g x - fderiv ℝ (f n) x‖ < L/4 by
    rw [← dist_eq_norm]
    exact hd _ (small_ball hx))
  have h₅ : dist (t : Circle) (a : Circle) ≤ w n := by
    refine (circle_dist _ _).trans ?_
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  linarith [hg x hx,dist_triangle (g x : Circle) (t : Circle) (a : Circle)]

/-- Uniform Sard band in dimension `d`. The width depends only on the
number of lifts, the dimension and the common derivative bound. -/
theorem uniform_band (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (M : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ f : ι → E → ℝ,
      (∀ i, Bound (order (finrank ℝ E) + 1) M (f i)) → Band f w := by
  by_contra! H
  let w := fun n : ℕ => 1 / (n+1:ℝ)
  choose f hf hn using fun n => H (w n) (by unfold w; positivity)
  obtain ⟨φ,g,hφ,hg⟩ := finite_subsequence hf
  have hw : Tendsto (w ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨a,ha,hg'⟩ := common_regular (g := g) (fun i => (hg i).smooth)
  have h₁ : ∀ᶠ n in atTop, ∀ i, StrongOn (f (φ n) i) a (w (φ n)) :=
    eventually_all.mpr (fun i => regular_stable (hg i) hw (hg' i))
  have h₂ := hw.eventually (gt_mem_nhds (sub_pos.mpr ha.2))
  obtain ⟨n,h₃,h₄⟩ := (h₁.and h₂).exists
  exact hn (φ n) ⟨a,ha.1.le,by change w (φ n) < 1-a at h₄; linarith,h₃⟩

end Cut.Sard

end StationaryEnds.RiemannianAppendix
