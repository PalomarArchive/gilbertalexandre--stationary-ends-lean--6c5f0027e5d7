module

public import StationaryEnds.Completion.SurfaceCalculus

/-!
# Quadratic tangency of chords to a compact regular surface

The defining function has a uniform second-order Taylor estimate in a
neighborhood of the surface. This controls the normal component of every
chord and removes the apparent first-order singularity of the surface
Laplacian of the logarithm of its length.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {x y : E3}

theorem compact_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V} (hs : IsCompact S) (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) :
    ∃ K, LipschitzOnWith K f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro z hz
  obtain ⟨K,U,hU,h⟩ := (hf z hz).exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,h⟩

theorem level_chord {f : E3 → ℝ} {t : ℝ} (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x ∧ fderiv ℝ f x ≠ 0 ∧ f x = t) :
    ∃ C > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, |⟪normal f x,x-y⟫| ≤ C * ‖x-y‖^2 := by
  obtain ⟨r,hr,hU⟩ := hs.exists_cthickening_subset_open
    (isOpen_interior (s := {x | ContDiffAt ℝ 2 f x}))
    (fun x hx => mem_interior_iff_mem_nhds.mpr ((hf x hx).1.eventually (by simp)))
  have hu : ∀ z ∈ cthickening r S, ContDiffAt ℝ 2 f z :=
    fun _ h => interior_subset (hU h)
  obtain ⟨K,hK⟩ := compact_lipschitz (f := fderiv ℝ f) hs.cthickening
    (fun z hz => (hu z hz).fderiv_right (by norm_num))
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn (f := fun x => ‖fderiv ℝ f x‖⁻¹)
    (fun z hz => (((hf z hz).1.continuousAt_fderiv (by simp)).norm.inv₀
      (norm_ne_zero_iff.mpr (hf z hz).2.1)).continuousWithinAt)
  refine ⟨max (D * K) r⁻¹,lt_of_lt_of_le (inv_pos.mpr hr) (le_max_right _ _),?_⟩
  intro x hx y hy
  by_cases hr' : ‖y-x‖ ≤ r
  · have hB : closedBall x ‖y-x‖ ⊆ cthickening r S := fun z hz =>
      mem_cthickening_of_dist_le _ _ _ _ hx ((mem_closedBall.mp hz).trans hr')
    have hm := mem_closedBall_self (x := x) (norm_nonneg (y-x))
    have hn : y ∈ closedBall x ‖y-x‖ := mem_closedBall.mpr (by rw [dist_eq_norm])
    have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
      (φ := fderiv ℝ f x) (C := K * ‖y-x‖)
      (fun z hz => (hu z (hB hz)).differentiableAt (by simp))
      (fun z hz => (hK.norm_sub_le (hB hz) (hB hm)).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hz)
          (NNReal.coe_nonneg _))) hm hn
    rw [(hf y hy).2.2,(hf x hx).2.2,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at he
    rw [← neg_sub y x,inner_neg_right,abs_neg,norm_neg,normal_dot,abs_mul]
    calc
      _ ≤ D * (K * ‖y-x‖ * ‖y-x‖) := mul_le_mul (hD x hx) he (abs_nonneg _) (by
          exact (abs_nonneg _).trans (show |‖fderiv ℝ f x‖⁻¹| ≤ D from hD x hx))
      _ = D * K * ‖y-x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · calc
      _ ≤ ‖normal f x‖ * ‖x-y‖ := abs_real_inner_le_norm _ _
      _ = ‖x-y‖ := by rw [normal_unit (hf x hx).2.1,one_mul]
      _ ≤ r⁻¹ * ‖x-y‖^2 := by
        rw [norm_sub_rev,le_inv_mul_iff₀ hr,sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hr') (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

structure Bounded (S : Set E3) (N : E3 → E3) (C : ℝ) : Prop extends Embedded S N where
  large : 1 ≤ C
  chord : ∀ x ∈ S, ∀ y ∈ S, |⟪N x,x-y⟫| ≤ C * ‖x-y‖^2
  lipschitz : ∀ x ∈ S, ∀ y ∈ S, ‖N x - N y‖ ≤ C * ‖x-y‖
  diameter : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ C
  dN : ∀ x ∈ S, ‖fderiv ℝ N x‖ ≤ C
  mean : ∀ x ∈ S, |H N x| ≤ C
  dH : ∀ x ∈ S, ‖fderiv ℝ (H N) x‖ ≤ C

theorem Embedded.bounds (B : Embedded S N) : ∃ C, Bounded S N C := by
  obtain ⟨f,t,hn,h⟩ := B.level
  obtain ⟨K,_,hK⟩ := level_chord (f := f) (t := t) B.compact (fun x hx =>
    ⟨(h x hx).1.of_le (by simp),(h x hx).2.1,(h x hx).2.2.self_of_nhds.mp hx⟩)
  rw [← hn] at hK
  obtain ⟨L,hL⟩ := compact_lipschitz B.compact fun x hx => (B.smooth hx).of_le (by simp)
  obtain ⟨M,hM⟩ := (B.compact.prod B.compact).exists_bound_of_continuousOn
    (f := fun z : E3 × E3 => z.1-z.2) (continuous_fst.sub continuous_snd).continuousOn
  obtain ⟨D,hD⟩ := B.compact.exists_bound_of_continuousOn (f := fderiv ℝ N)
    fun x hx => ((B.smooth hx).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨A,hA⟩ := B.compact.exists_bound_of_continuousOn (f := H N)
    fun x hx => (B.H_smooth hx).continuousAt.continuousWithinAt
  obtain ⟨E,hE⟩ := B.compact.exists_bound_of_continuousOn (f := fderiv ℝ (H N))
    fun x hx => ((B.H_smooth hx).continuousAt_fderiv (by simp)).continuousWithinAt
  apply Filter.Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,eventually_ge_atTop (L:ℝ),
    eventually_ge_atTop M,eventually_ge_atTop D,eventually_ge_atTop A,eventually_ge_atTop E]
    with C hc hk hl hm hd ha he
  exact ⟨B,hc,
    fun x hx y hy => (hK x hx y hy).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)),
    fun _ hx _ hy => (hL.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),
    fun x hx y hy => (hM (x,y) ⟨hx,hy⟩).trans hm,
    fun x hx => (hD x hx).trans hd,fun x hx => (hA x hx).trans ha,
    fun x hx => (hE x hx).trans he⟩

/-- The integral identities consumed by the intrinsic Poisson solver. -/
structure Balanced (S : Set E3) (N : E3 → E3) (σ : Measure S) : Prop where
  finite : IsFiniteMeasure σ
  positive : 0 < σ univ
  lap : ∀ f : E3 → ℝ, (∀ x ∈ S, ContDiffAt ℝ 2 f x) →
    (∫ x : S, laplace N f x.val ∂σ) = 0
  parts : ∀ f : E3 → ℝ, (∀ x ∈ S, ContDiffAt ℝ 1 f x) → ∀ i,
    (∫ x : S, D N i f x.val ∂σ) =
      ∫ x : S, f x.val * ⟪ev i,N x.val⟫ * H N x.val ∂σ

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
