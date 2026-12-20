module

public import Mathlib

/-! # Linear parallel transport on an infinite ray

On the tail the velocity coefficient has norm at most one half.
Successive Picard intervals therefore have a common length, even
before deriving a bound on the transported frame.
-/

@[expose] public section

namespace StationaryEnds.Completion.RayTransport

open Filter Topology Set Metric
open scoped ContDiff NNReal

set_option maxSynthPendingDepth 6

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {A : ℝ → R} {a b t : ℝ} {F G : ℝ → R}

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem lipschitz {z : R} (hz : ‖z‖ ≤ 1/2) :
    LipschitzWith 1 (fun x => x * z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,NNReal.coe_one,one_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by linarith))

private theorem local_solution (ha : ∀ t ∈ Icc (a-1) (a+1), ContinuousAt A t)
    (hb : ∀ t ∈ Icc (a-1) (a+1), ‖A t‖ ≤ 1/2) (U : R) :
    ∃ F : ℝ → R, F a = U ∧ ∀ t ∈ Ioo (a-1) (a+1), HasDerivAt F (F t * A t) t := by
  let c : Icc (a-1) (a+1) := ⟨a,by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun t x => x * A t) c U ‖U‖₊ 0 ‖U‖₊ 1 := by
    constructor
    · exact fun t ht => (lipschitz (hb t ht)).lipschitzOnWith
    · exact fun x _ t ht => (continuousAt_const.mul (ha t ht)).continuousWithinAt
    · intro t ht x hx
      change ‖x * A t‖ ≤ ‖U‖
      have h₁ : ‖x‖ ≤ 2 * ‖U‖ := by
        have hh : ‖x-U‖ ≤ ‖U‖ := by simpa [dist_eq_norm] using mem_closedBall.mp hx
        linarith [norm_sub_norm_le x U]
      exact (norm_mul_le _ _).trans ((mul_le_mul h₁ (hb t ht) (norm_nonneg _) (by positivity)).trans
        (by linarith))
    · simp [c]
  obtain ⟨f,hf,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,hf,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

omit [CompleteSpace R] in
private theorem unique (ha : ∀ t ∈ Ioo a b, ‖A t‖ ≤ 1/2)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt F (F t * A t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt G (G t * A t) t)
    (ht : t ∈ Ioo a b) (he : F t = G t) : EqOn F G (Ioo a b) :=
  ODE_solution_unique_of_mem_Ioo (s:=fun _ => univ) (v:=fun t u => u * A t)
    (fun t h => (lipschitz (ha t h)).lipschitzOnWith) ht
    (fun t h => ⟨hf t h,mem_univ _⟩) (fun t h => ⟨hg t h,mem_univ _⟩) he

private theorem finite_solution (hA : ∀ t, a-1 ≤ t → ContinuousAt A t)
    (hb : ∀ t, a-1 ≤ t → ‖A t‖ ≤ 1/2) (U : R) (n : ℕ) :
    ∃ F : ℝ → R, F a = U ∧ ∀ t ∈ Ioo (a-1) (a+((n:ℝ)+1)/2), HasDerivAt F (F t * A t) t := by
  induction n with
  | zero =>
    obtain ⟨f,hf,hd⟩ := local_solution (a:=a) (fun t ht => hA t ht.1)
      (fun t ht => hb t ht.1) U
    refine ⟨f,hf,fun t ht => hd t ⟨ht.1,?_⟩⟩
    push_cast at ht
    linarith [ht.2]
  | succ n ih =>
    obtain ⟨f,hf,hd⟩ := ih
    let c := a + (n:ℝ)/2
    let b := a + ((n:ℝ)+1)/2
    have hc : a ≤ c := by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have he : b = c + 1/2 := by unfold b c; ring
    have ha : a < b := by linarith
    obtain ⟨g,hg,hg'⟩ := local_solution (a:=c)
      (fun t ht => hA t (by linarith [ht.1])) (fun t ht => hb t (by linarith [ht.1])) (f c)
    have hfg : EqOn f g (Ioo (c-1) b) := unique
      (fun t ht => hb t (by linarith [ht.1]))
      (fun t ht => hd t ⟨by linarith [ht.1],ht.2⟩)
      (fun t ht => hg' t ⟨ht.1,by linarith [ht.2]⟩)
      ⟨by linarith,by linarith⟩ hg.symm
    let F := fun t => if t < b then f t else g t
    refine ⟨F,by unfold F; rw [ite_eq_left ha,hf],?_⟩
    intro t ht
    by_cases ht' : t < b
    · have h : F =ᶠ[𝓝 t] f :=
        (gt_mem_nhds ht').mono fun _ hx => ite_eq_left hx
      rw [h.self_of_nhds]
      exact (hd t ⟨ht.1,ht'⟩).congr_of_eventuallyEq h
    · have htc : c - 1 < t := by linarith
      have h : F =ᶠ[𝓝 t] g := by
        filter_upwards [lt_mem_nhds htc] with s hs
        unfold F
        split
        · exact hfg ⟨hs,by assumption⟩
        · rfl
      rw [h.self_of_nhds]
      apply (hg' t ⟨htc,?_⟩).congr_of_eventuallyEq h
      push_cast at ht
      unfold c
      linarith [ht.2]

theorem global_solution (hA : ∀ t, a-1 ≤ t → ContinuousAt A t)
    (hb : ∀ t, a-1 ≤ t → ‖A t‖ ≤ 1/2) (U : R) :
    ∃ F : ℝ → R, F a = U ∧ ∀ t, a-1 < t → HasDerivAt F (F t * A t) t := by
  choose f hf hd using finite_solution hA hb U
  let b := fun n : ℕ => a + ((n:ℝ)+1)/2
  have ha (n : ℕ) : a < b n := by unfold b; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh (t : ℝ) : ∃ n, t < b n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2*(t-a))
    exact ⟨n,by unfold b; linarith⟩
  choose N hN using hh
  let F := fun t => f (N t) t
  refine ⟨F,hf _,?_⟩
  intro t ht
  have he : F =ᶠ[𝓝 t] f (N t) := by
    filter_upwards [Ioo_mem_nhds ht (hN t)] with s hs
    let c := min (b (N s)) (b (N t))
    have hc : a < c := lt_min (ha _) (ha _)
    have hy : EqOn (f (N s)) (f (N t)) (Ioo (a-1) c) := unique
      (fun z hz => hb z hz.1.le)
      (fun z hz => hd _ z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩)
      (fun z hz => hd _ z ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩)
      ⟨by linarith,hc⟩ ((hf _).trans (hf _).symm)
    exact hy ⟨hs.1,lt_min (hN s) hs.2⟩
  exact (hd (N t) t ⟨ht,hN _⟩).congr_of_eventuallyEq he

omit [CompleteSpace R] in
theorem smooth_solution (hA : ContDiffOn ℝ ∞ A (Ioi a))
    (h : ∀ t, a < t → HasDerivAt F (F t * A t) t) : ContDiffOn ℝ ∞ F (Ioi a) := by
  have hd : DifferentiableOn ℝ F (Ioi a) := fun t ht =>
    (h t ht).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hd,by simp,(ih.mul (hA.of_le (by simp))).congr fun t ht => (h t ht).deriv⟩

end StationaryEnds.Completion.RayTransport
