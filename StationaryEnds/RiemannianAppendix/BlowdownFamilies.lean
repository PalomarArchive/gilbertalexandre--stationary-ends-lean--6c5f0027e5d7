module

public import StationaryEnds.RiemannianAppendix.BlowdownGaussian

/-!
# Uniform smooth bounds in moving coordinate neighborhoods

Local uniform bounds on derivatives are stable under the fixed
changes of variables used to develop a polar limit. The estimates
below use only finite orders at each step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {F G V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : E3}

/-- Jointly local in the parameter and eventual in the sequence index. -/
def around (x : E3) := (atTop : Filter ℕ) ×ˢ 𝓝 x

lemma on_compact {K : Set E3} (hk : IsCompact K) {P : ℕ → E3 → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in around x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  by_contra he
  obtain ⟨σ,hσ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  push Not at hbad
  choose z hz hn using hbad
  obtain ⟨x,hx,τ,hτ,hc⟩ := hk.tendsto_subseq hz
  obtain ⟨n,hh⟩ := (((hσ.comp hτ.tendsto_atTop).prodMk hc).eventually (h x hx)).exists
  exact hn (τ n) hh

structure BoundedJets (f : ℕ → E3 → F) (x : E3) : Prop where
  smooth : ∀ᶠ p in around x, ContDiffAt ℝ ∞ (f p.1) p.2
  bound : ∀ k : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ p in around x, ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C

namespace BoundedJets

variable {f : ℕ → E3 → F} {g : ℕ → E3 → G}

theorem of_orders (hs : ∀ᶠ p in around x, ContDiffAt ℝ ∞ (f p.1) p.2)
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ p in around x, ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C) :
    BoundedJets f x := by
  choose C hC using h
  refine ⟨hs,fun k => ?_⟩
  obtain ⟨M,hM⟩ := ((Finset.range (k+1)).finite_toSet.image C).bddAbove
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  have hh : ∀ᶠ p in around x, ∀ j ∈ Finset.range (k+1),
      ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C j := (eventually_all_finset _).mpr fun j _ => hC j
  filter_upwards [hh] with p hp
  intro j hj
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hp j hm).trans ((hM (Set.mem_image_of_mem C hm)).trans (le_max_right _ _))

lemma fixed {a : E3 → F} (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) :
    BoundedJets (fun _ => a) x := by
  refine of_orders (tendsto_snd.eventually ha) fun j => ?_
  have h := (ha.self_of_nhds.continuousAt_iteratedFDeriv
    (k := j) (by simp)).norm.tendsto
  exact ⟨_,tendsto_snd.eventually ((h.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h' => h'.le)⟩

lemma constant (a : F) : BoundedJets (fun _ _ => a) x :=
  fixed (Eventually.of_forall fun _ => contDiffAt_const)

lemma deriv (hf : BoundedJets f x) :
    BoundedJets (fun n => fderiv ℝ (f n)) x := by
  refine ⟨hf.smooth.mono (fun _ hp => hp.fderiv_right (by simp)),fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.bound (k+1)
  refine ⟨C,hC,hb.mono fun p hp j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hp _ (Nat.succ_le_succ hj)

lemma smooth_on {a : E3 → F} (ha : ContDiffAt ℝ ∞ a x) (j : ℕ) :
    ∃ U : Set E3, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ j a U := by
  have h : ContDiffAt ℝ j a x := ha.of_le (by simp)
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (h.eventually (by simp))
  exact ⟨U,hx,ho,fun _ hy => (show ContDiffAt ℝ j a _ from hU hy).contDiffWithinAt⟩

lemma comp_bound {a : E3 → F} {b : E3 → E3}
    (ha : ContDiffAt ℝ ∞ a (b x)) (hb : ContDiffAt ℝ ∞ b x)
    {C D : ℝ} (hD : 1 ≤ D) {j : ℕ}
    (hf : ∀ i ≤ j, ‖iteratedFDeriv ℝ i a (b x)‖ ≤ C)
    (hg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i b x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (a ∘ b) x‖ ≤ j.factorial * C * D^j := by
  obtain ⟨V,hv,hVo,hV⟩ := smooth_on ha j
  obtain ⟨W,hw,hWo,hW⟩ := smooth_on hb j
  obtain ⟨U,hU,hUo,hu⟩ := _root_.mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hw)
    (hb.continuousAt.preimage_mem_nhds (hVo.mem_nhds hv)))
  have hsu : U ⊆ W := hU.trans inter_subset_left
  have hst : MapsTo b U V := fun _ hy => (hU hy).2
  rw [← iteratedFDerivWithin_of_isOpen _ hUo hu]
  refine norm_iteratedFDerivWithin_comp_le hV (hW.mono hsu) le_rfl hVo.uniqueDiffOn
    hUo.uniqueDiffOn hst hu ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ hVo hv]
    exact hf i hi
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen _ hUo hu]
    exact (hg i hi').trans (le_self_pow₀ hD (Nat.ne_of_gt hi))

theorem comp {a : E3 → E3} (hf : BoundedJets f (a x))
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) :
    BoundedJets (fun n => f n ∘ a) x := by
  have ht : Tendsto (fun p : ℕ × E3 => (p.1,a p.2)) (around x) (around (a x)) :=
    tendsto_fst.prodMk (ha.self_of_nhds.continuousAt.tendsto.comp tendsto_snd)
  have hh := (ht.eventually hf.smooth).and (tendsto_snd.eventually ha)
  refine of_orders (hh.mono fun p hp => hp.1.comp (f := a) p.2 hp.2) fun j => ?_
  obtain ⟨C,_,hC⟩ := hf.bound j
  obtain ⟨D,hD,hD'⟩ := (fixed ha).bound j
  refine ⟨j.factorial * C * D^j,?_⟩
  filter_upwards [hh,ht.eventually hC,hD'] with p hp hq hu
  exact comp_bound (a := f p.1) (b := a) hp.1 hp.2 hD hq hu

theorem bilinear (L : F →L[ℝ] G →L[ℝ] V) (hf : BoundedJets f x) (hg : BoundedJets g x) :
    BoundedJets (fun n y => L (f n y) (g n y)) x := by
  have hh := hf.smooth.and hg.smooth
  refine of_orders (hh.mono fun p hp =>
    (L.contDiff.contDiffAt.comp _ hp.1).clm_apply hp.2) fun j => ?_
  obtain ⟨C,hC,hC'⟩ := hf.bound j
  obtain ⟨D,hD,hD'⟩ := hg.bound j
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * C * D,?_⟩
  filter_upwards [hh,hC',hD'] with p hp hq hu
  obtain ⟨U,hu',ho,hU⟩ := smooth_on hp.1 j
  obtain ⟨W,hw',hw,hW⟩ := smooth_on hp.2 j
  have hV := ho.inter hw
  have hx : p.2 ∈ U ∩ W := ⟨hu',hw'⟩
  rw [← iteratedFDerivWithin_of_isOpen _ hV hx]
  apply (L.norm_iteratedFDerivWithin_le_of_bilinear (hU.mono inter_subset_left)
    (hW.mono inter_subset_right) hV.uniqueDiffOn hx le_rfl).trans
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ‖L‖ from norm_nonneg L)
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen _ hV hx,iteratedFDerivWithin_of_isOpen _ hV hx]
  have hle := hq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hle' := hu (j-i) (Nat.sub_le j i)
  gcongr

lemma left (L : F →L[ℝ] G) (hf : BoundedJets f x) :
    BoundedJets (fun n y => L (f n y)) x :=
  bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (constant L) hf

lemma compose_linear {b : ℕ → E3 → G →L[ℝ] V} {a : ℕ → E3 → F →L[ℝ] G}
    (hb : BoundedJets b x) (ha : BoundedJets a x) :
    BoundedJets (fun n y => (b n y).comp (a n y)) x :=
  bilinear (ContinuousLinearMap.compL ℝ F G V) hb ha

theorem sub {a b : ℕ → E3 → F} (ha : BoundedJets a x) (hb : BoundedJets b x) :
    BoundedJets (fun n => a n - b n) x := by
  have hs := ha.smooth.and hb.smooth
  refine of_orders (hs.mono fun _ hp => hp.1.sub hp.2) fun j => ?_
  obtain ⟨C,_,hC⟩ := ha.bound j
  obtain ⟨D,_,hD⟩ := hb.bound j
  refine ⟨C+D,?_⟩
  filter_upwards [hs,hC,hD] with p hp hq hu
  rw [iteratedFDeriv_sub_apply (hp.1.of_le (by simp)) (hp.2.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hq _ le_rfl) (hu _ le_rfl))

theorem congr {a : ℕ → E3 → F} (hf : BoundedJets f x)
    (he : ∀ᶠ p in around x, a p.1 =ᶠ[𝓝 p.2] f p.1) :
    BoundedJets a x := by
  refine ⟨(hf.smooth.and he).mono (fun _ hp => hp.1.congr_of_eventuallyEq hp.2),fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with p hp he'
  intro j hj
  rw [(he'.iteratedFDeriv ℝ j).self_of_nhds]
  exact hp _ hj

end BoundedJets

end StationaryEnds.RiemannianAppendix.Blowdown
