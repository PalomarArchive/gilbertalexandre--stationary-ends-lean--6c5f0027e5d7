module

public import Mathlib

/-!
# Finite jet estimates at a point

These estimates are local in the source of a chart. A smooth formula
applied to a bounded jet has a uniform bound whenever the input values
lie in a compact subset of the formula's smooth domain.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric
open scoped ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure JetAt (k : ℕ) (D : ℝ) (f : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ D

namespace JetAt

variable {x : E} {f : E → F} {u : E → G} {k : ℕ} {C D : ℝ}

theorem value (h : JetAt k D f x) : ‖f x‖ ≤ D := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le _)

theorem mono (h : JetAt k D f x) {i : ℕ} (hi : i ≤ k) (hc : D ≤ C) :
    JetAt i C f x :=
  ⟨h.smooth,fun j hj => (h.bound j (hj.trans hi)).trans hc⟩

theorem deriv (h : JetAt (k+1) D f x) : JetAt k D (fderiv ℝ f) x := by
  refine ⟨h.smooth.fderiv_right (by simp),fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ (Nat.succ_le_succ hj)

theorem pair (h : JetAt k D f x) (hu : JetAt k D u x) :
    JetAt k D (fun y => (f y,u y)) x := by
  refine ⟨h.smooth.prodMk hu.smooth,fun j hj => ?_⟩
  rw [iteratedFDeriv_prodMk h.smooth hu.smooth (by simp : (j : WithTop ℕ∞) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (h.bound j hj) (hu.bound j hj)

theorem postcomp (h : JetAt k D f x) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) :
    JetAt k D (L ∘ f) x := by
  refine ⟨L.contDiff.contDiffAt.comp _ h.smooth,fun j hj => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left h.smooth (by simp)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h.bound _ hj)

theorem nearby (h : JetAt k D f x) :
    ∃ U : Set E, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ k f U := by
  have hf : ContDiffAt ℝ k f x := h.smooth.of_le (by simp)
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (hf.eventually (by simp))
  exact ⟨U,hx,ho,fun _ hy => (show ContDiffAt ℝ k f _ from hU hy).contDiffWithinAt⟩

theorem precomp (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) {z : G} (h : JetAt k D f (L z)) :
    JetAt k D (f ∘ L) z := by
  obtain ⟨U,hz,ho,hs⟩ := h.nearby
  have hp := ho.preimage L.continuous
  refine ⟨h.smooth.comp z L.contDiff.contDiffAt,fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [← iteratedFDerivWithin_of_isOpen j hp (show z ∈ L ⁻¹' U from hz),
    L.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn hp.uniqueDiffOn hz hj',
    iteratedFDerivWithin_of_isOpen j ho hz]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.bound j hj)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hL

theorem comp {b : F → G} (hg : JetAt k C b (f x)) (hf : JetAt k D f x)
    (hc : 0 ≤ C) (hd : 1 ≤ D) :
    JetAt k (k.factorial * C * D^k) (b ∘ f) x := by
  obtain ⟨V,hv,hVo,hV⟩ := hg.nearby
  obtain ⟨W,hw,hWo,hW⟩ := hf.nearby
  obtain ⟨U,hU,hUo,hu⟩ := _root_.mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hw)
    (hf.smooth.continuousAt.preimage_mem_nhds (hVo.mem_nhds hv)))
  have hsu : U ⊆ W := hU.trans inter_subset_left
  have hst : MapsTo f U V := fun _ hy => (hU hy).2
  refine ⟨hg.smooth.comp _ hf.smooth,fun j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen _ hUo hu]
  refine le_trans (b := j.factorial * C * D^j) ?_ ?_
  · refine norm_iteratedFDerivWithin_comp_le hV (hW.mono hsu) (by exact_mod_cast hj)
      hVo.uniqueDiffOn hUo.uniqueDiffOn hst hu ?_ ?_
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen _ hVo hv]
      exact hg.bound i (hi.trans hj)
    · intro i hi hi'
      rw [iteratedFDerivWithin_of_isOpen _ hUo hu]
      exact (hf.bound i (hi'.trans hj)).trans (le_self_pow₀ hd (Nat.ne_of_gt hi))
  have hD : 0 ≤ D := zero_le_one.trans hd
  gcongr

theorem compact {s : Set E} (hs : IsCompact s) {f : E → F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ s, JetAt k D f x := by
  have hh (j : ℕ) : ∃ C, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
    hs.exists_bound_of_continuousOn (fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (k := j) (by simp)).continuousWithinAt)
  choose C hC using hh
  obtain ⟨M,hM⟩ := ((Finset.range (k+1)).finite_toSet.image C).bddAbove
  refine ⟨max 1 M,le_max_left _ _,fun x hx => ⟨hf _ hx,fun j hj => ?_⟩⟩
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hC j x hx).trans ((hM (Set.mem_image_of_mem C hm)).trans (le_max_right _ _))

theorem compose_compact {s : Set F} (hs : IsCompact s) {b : F → G}
    (hb : ∀ z ∈ s, ContDiffAt ℝ ∞ b z) (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : E → F) (x : E), JetAt k D f x → f x ∈ s →
      JetAt k M (b ∘ f) x := by
  obtain ⟨C,hC,h⟩ := compact hs hb k
  have hc := zero_le_one.trans hC
  have hd := zero_le_one.trans hD
  exact ⟨k.factorial * C * D^k, by positivity, fun f x hf hx => (h _ hx).comp hf hc hD⟩

end JetAt

end StationaryEnds.RiemannianAppendix
