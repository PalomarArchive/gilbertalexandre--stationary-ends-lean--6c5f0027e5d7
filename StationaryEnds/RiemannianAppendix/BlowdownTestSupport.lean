module

public import StationaryEnds.RiemannianAppendix.BlowdownGaussian
public import StationaryEnds.RiemannianAppendix.BlowdownRays
public import StationaryEnds.RiemannianAppendix.BlowdownEnergyLimit

/-!
# Compact support in the physical half of a band

A fixed bump in the radial parameter gives smooth compactly supported
tests in the original physical coordinates. A finite disk argument
makes inverse estimates simultaneous over a compact subband.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def middle : Set ℝ := Icc (1/2 : ℝ) (3/2)

lemma middle_radii : middle ⊆ radii := Icc_subset_Ioo (by norm_num) (by norm_num)

def bump : ContDiffBump (1:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

lemma bump_vanish {t : ℝ} (ht : t ∉ middle) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/4 ≤ |t-1|
  exact le_of_not_gt fun h => ht (by
    rw [abs_lt] at h
    exact ⟨by linarith,by linarith⟩)

variable {Y : Type*}

def cylinder (I : Set ℝ) (Y : Type*) := I ×ˢ (univ : Set Y)

variable [Nonempty Y]

def cut (U : ℝ × Y → E3) :=
  (U '' cylinder radii Y).indicator
    (fun x => bump (Function.invFunOn U (cylinder radii Y) x).1)

variable {U : ℝ × Y → E3}

lemma cut_eval (hi : InjOn U (cylinder radii Y)) {z : ℝ × Y} (hz : z.1 ∈ radii) :
    cut U (U z) = bump z.1 := by
  have hh : z ∈ cylinder radii Y := ⟨hz,mem_univ _⟩
  rw [cut,indicator_of_mem (mem_image_of_mem U hh),hi.leftInvOn_invFunOn hh]

lemma cut_nonneg (U : ℝ × Y → E3) : 0 ≤ cut U := by
  intro x
  by_cases hx : x ∈ U '' cylinder radii Y
  · rw [cut,indicator_of_mem hx]
    exact bump.nonneg
  rw [cut,indicator_of_notMem hx]
  exact le_rfl

lemma cut_support (hi : InjOn U (cylinder radii Y))
    (hc : IsCompact (U '' cylinder middle Y)) :
    tsupport (cut U) ⊆ U '' cylinder middle Y := by
  refine closure_minimal ?_ hc.isClosed
  intro x hx
  by_cases hz : x ∈ U '' cylinder radii Y
  · obtain ⟨z,hz,rfl⟩ := hz
    refine mem_image_of_mem _ ⟨?_,mem_univ _⟩
    exact by_contra fun ht => hx ((cut_eval hi hz.1).trans (bump_vanish ht))
  exact False.elim (hx (indicator_of_notMem hz _))

lemma smooth_from_comp {F : E3 → E3} {f : E3 → ℝ} {u : E3}
    (hF : RegularAt F u) (hf : ContDiffAt ℝ ∞ (f ∘ F) u) :
    ContDiffAt ℝ ∞ f (F u) := by
  obtain ⟨L,hL⟩ := hF.isomorphism
  have hi := hF.1.to_localInverse hL (by simp)
  have hl := hF.1.localInverse_apply_image hL (by simp)
  have hr := (hF.1.hasStrictFDerivAt hL (by simp)).eventually_right_inverse
  refine (ContDiffAt.comp (F u) (show ContDiffAt ℝ ∞ (f ∘ F) _ by rwa [hl]) hi).congr_of_eventuallyEq ?_
  exact hr.mono fun _ he => congrArg f he.symm

def radialBump (t : ℝ) (u : E3) := bump (t * (1 + (split u).1))

lemma radialBump_smooth (t : ℝ) : ContDiff ℝ ∞ (radialBump t) :=
  bump.contDiff.comp (contDiff_const.mul (contDiff_const.add split.contDiff.fst))

variable [MetricSpace Y] {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {G : ℕ → ℝ × Y → E3}
  {D : RadialJacobi} {y : Y} {t : ℝ}

namespace Gaussian

variable (A : Gaussian Φ o g S G D t y)

omit [Nonempty Y] in
lemma around_transfer (ht : 0 < t) {P : ℕ → ℝ × Y → Prop}
    (h : ∀ᶠ p in around 0, P p.1 (normalMap t A.e p.2)) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,y), P p.1 p.2 := by
  obtain ⟨d,hd,hh⟩ := around_ball (P := fun n u => P n (normalMap t A.e u)) h
  have hs := mem_interior_iff_mem_nhds.mp (A.compact_neighborhood ht hd)
  filter_upwards [tendsto_fst.eventually hh,tendsto_snd.eventually
    (show ∀ᶠ z in 𝓝 (t,y), z ∈ normalMap t A.e '' closedBall 0 d from hs)] with p hp hz
  obtain ⟨u,hu,he⟩ := hz
  rw [← he]
  exact hp u hu

omit [Nonempty Y] in
include A in
lemma transfer_cont (ht : 0 < t) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,y), ContinuousAt (G p.1) p.2 := by
  obtain ⟨d,hd,hs⟩ := nhds_basis_closedBall.mem_iff.mp A.param.center
  have he := A.compact_neighborhood ht hd
  filter_upwards [tendsto_fst.eventually A.param.maps,tendsto_snd.eventually
    (show ∀ᶠ z in 𝓝 (t,y), z ∈ interior (normalMap t A.e '' closedBall 0 d) from isOpen_interior.mem_nhds he)] with p hp hz
  have hc : ContinuousOn (G p.1 ∘ normalMap t A.e) (closedBall 0 d) :=
    fun _ hu => (hp _ (hs hu)).continuousAt.continuousWithinAt
  exact (compact_transfer (isCompact_closedBall _ _) A.map_cont.continuousOn hc).continuousAt
    (mem_interior_iff_mem_nhds.mp hz)

omit [Nonempty Y] in
lemma transfer_regular (hg : ContDiff ℝ ∞ g) (hS : Tendsto S atTop atTop) :
    ∀ᶠ p in around 0, RegularAt (G p.1 ∘ normalMap t A.e) p.2 := by
  obtain ⟨R,c,B,_,hb⟩ := A.param.bounds hg hS A.pos
  have hh : ∀ᶠ u in 𝓝 (0:E3), u ∈ ball 0 (2*R) :=
    ball_mem_nhds _ (mul_pos two_pos hb.radius)
  filter_upwards [tendsto_fst.eventually hb.chart,tendsto_snd.eventually hh]
    with p hp hz
  exact hp.regular hz

lemma cut_local (ht : t ∈ middle) (hi : ∀ᶠ n in atTop, InjOn (G n) (cylinder radii Y)) :
    ∀ᶠ p in around 0, cut (G p.1) ∘ (G p.1 ∘ normalMap t A.e) =ᶠ[𝓝 p.2] radialBump t := by
  have ht' : (normalMap t A.e 0).1 ∈ radii := by simpa [normalMap] using middle_radii ht
  have hv : ∀ᶠ u in 𝓝 (0:E3), (normalMap t A.e u).1 ∈ radii :=
    A.map_cont.fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds ht')
  filter_upwards [tendsto_fst.eventually hi,tendsto_snd.eventually hv.eventually_nhds]
    with p hp hz
  exact hz.mono fun u hu => cut_eval hp hu

include A in
lemma cut_smooth (ht : t ∈ middle) (hg : ContDiff ℝ ∞ g) (hS : Tendsto S atTop atTop)
    (hi : ∀ᶠ n in atTop, InjOn (G n) (cylinder radii Y)) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,y), ContDiffAt ℝ ∞ (cut (G p.1)) (G p.1 p.2) := by
  apply A.around_transfer (P := fun n z => ContDiffAt ℝ ∞ (cut (G n)) (G n z))
    (band_pos (radii_subset (middle_radii ht)))
  filter_upwards [A.cut_local ht hi,A.transfer_regular hg hS] with p hp hr
  exact smooth_from_comp hr ((radialBump_smooth t).contDiffAt.congr_of_eventuallyEq hp)

omit [Nonempty Y] in
include A in
lemma radius_control (ht : t ∈ middle) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,y),
      dist (Φ (G p.1 p.2)) o / S p.1 ∈ Ioo (1/4:ℝ) 2 := by
  apply A.around_transfer (P := fun n z => dist (Φ (G n z)) o / S n ∈ Ioo (1/4:ℝ) 2)
    (band_pos (radii_subset (middle_radii ht)))
  have h : TendstoUniformlyOn
      (fun p : ℕ × E3 => fun u => dist (Φ (G p.1 (normalMap t A.e u))) o / S p.1)
      (fun u => (normalMap t A.e u).1) (around 0) A.param.K :=
    fun V hV => tendsto_fst.eventually (A.radius V hV)
  have hs : Tendsto Prod.snd (around 0) (𝓝[A.param.K] (0:E3)) := by
    rw [nhdsWithin_eq_nhds.mpr A.param.center]
    exact tendsto_snd
  have h₀ : (normalMap t A.e 0).1 ∈ Ioo (1/4:ℝ) 2 := by
    simp only [normalMap,map_zero,Prod.fst_zero,add_zero,mul_one]
    exact ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩
  exact (h.tendsto_comp A.map_cont.fst.continuousAt.continuousWithinAt hs).eventually
    (isOpen_Ioo.mem_nhds h₀)

end Gaussian

lemma compact_uniform {Z : Type*} [MetricSpace Z] {K : Set Z} (hk : IsCompact K)
    {P : ℕ → Z → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  by_contra he
  obtain ⟨σ,hσ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  push Not at hbad
  choose z hz hn using hbad
  obtain ⟨x,hx,τ,hτ,hc⟩ := hk.tendsto_subseq hz
  obtain ⟨n,hh⟩ := (((hσ.comp hτ.tendsto_atTop).prodMk hc).eventually (h x hx)).exists
  exact hn (τ n) hh

end StationaryEnds.RiemannianAppendix.Blowdown
