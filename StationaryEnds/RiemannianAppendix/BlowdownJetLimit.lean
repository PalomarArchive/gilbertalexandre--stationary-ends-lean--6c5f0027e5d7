module

public import StationaryEnds.RiemannianAppendix.BlowdownPullback

/-!
# Derivatives of the limiting metric

Subtracting two subsequences in the local interpolation estimate gives
Cauchy convergence of derivatives. Thus the coordinate limits carry the
metric jets of the original sequence, including all second derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E3} {f : ℕ → E3 → F} {H : E3 → F} {U : Set E3}

namespace BoundedJets

lemma subsequence (hb : BoundedJets f x) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) :
    BoundedJets (f ∘ σ) x := by
  have ht : Tendsto (fun p : ℕ × E3 => (σ p.1,p.2)) (around x) (around x) :=
    (hs.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨ht.eventually hb.smooth,fun k => by
    obtain ⟨C,hC,hc⟩ := hb.bound k
    exact ⟨C,hC,ht.eventually hc⟩⟩

lemma cauchy_deriv (hU : IsOpen U) (hb : ∀ y ∈ U, BoundedJets f y)
    (hf : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (H y)))
    {K : Set E3} (hk : IsCompact K) (hKU : K ⊆ U) :
    UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop K := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  by_contra hn
  push Not at hn
  choose σ hσ τ hτ z hz hd using hn
  have hs := tendsto_atTop_mono hσ tendsto_id
  have ht := tendsto_atTop_mono hτ tendsto_id
  let d := fun n => f (σ n) - f (τ n)
  have hh (y : E3) (hy : y ∈ U) : BoundedJets d y :=
    ((hb y hy).subsequence hs).sub ((hb y hy).subsequence ht)
  have hc (y : E3) (hy : y ∈ U) : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ‖d n y‖ ≤ δ := by
    intro δ hδ
    have hg := ((hf y hy).comp hs).sub ((hf y hy).comp ht)
    rw [sub_self] at hg
    filter_upwards [Metric.tendsto_nhds.mp hg _ hδ] with n hh
    rw [dist_zero_right] at hh
    exact hh.le
  have hp := compact hU hh hc hk hKU 1 (half_pos he)
  have h₁ := on_compact hk (P := fun n y => ContDiffAt ℝ ∞ (f (σ n)) y ∧
    ContDiffAt ℝ ∞ (f (τ n)) y) (fun y hy =>
    ((hb y (hKU hy)).subsequence hs).smooth.and ((hb y (hKU hy)).subsequence ht).smooth)
  obtain ⟨n,h₂,h₃⟩ := (hp.and h₁).exists
  obtain ⟨h₄,h₅⟩ := h₃ _ (hz n)
  have hl := h₂ _ (hz n)
  rw [norm_iteratedFDeriv_one] at hl
  unfold d at hl
  rw [fderiv_sub (h₄.differentiableAt (by simp)) (h₅.differentiableAt (by simp)),
    ← dist_eq_norm] at hl
  exact (not_le.mpr (hl.trans_lt (half_lt_self he))) (hd n)

variable [CompleteSpace F]

theorem deriv_limit (hU : IsOpen U) (hb : ∀ y ∈ U, BoundedJets f y)
    (hf : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (H y))) (hx : x ∈ U) :
    DifferentiableAt ℝ H x ∧ Tendsto (fun n => fderiv ℝ (f n) x) atTop
      (𝓝 (fderiv ℝ H x)) := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hh := cauchy_deriv hU hb hf (isCompact_closedBall x r) hs
  let G := fun y => limUnder atTop (fun n => fderiv ℝ (f n) y)
  have ht : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) G atTop (closedBall x r) := by
    apply hh.tendstoUniformlyOn_of_tendsto
    intro y hy
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hh.cauchySeq hy)
    unfold G
    rwa [ha.limUnder_eq]
  have hd : HasFDerivAt H (G x) x := hasFDerivAt_of_tendstoUniformlyOnFilter
    (ht.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (closedBall_mem_nhds x hr)))
    ((hb x hx).smooth.mono fun _ h => (h.differentiableAt (by simp)).hasFDerivAt)
    (eventually_of_mem (hU.mem_nhds hx) fun _ hy => hf _ hy)
  exact ⟨hd.differentiableAt,hd.fderiv.symm ▸ ht.tendsto_at (mem_closedBall_self hr.le)⟩

omit [CompleteSpace F] in
lemma transfer (hb : ∀ y ∈ U, BoundedJets f y)
    (hf : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (H y))) (hx : x ∈ U) :
    Tendsto (fun p => f p.1 p.2) (around x) (𝓝 (H x)) := by
  have h₀ := (hb x hx).sub (constant (H x))
  have hh : SmallAt (fun n => f n - fun _ => H x) x := h₀.small (by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (hf x hx) ε he] with n hn
    rw [dist_eq_norm] at hn
    exact hn.le)
  exact Metric.tendsto_nhds.mpr fun ε he => (hh _ (half_pos he)).mono fun p hp => by
    rw [dist_eq_norm]
    exact hp.trans_lt (half_lt_self he)

end BoundedJets

structure JetLimit (f : ℕ → E3 → F) (H : E3 → F) (U : Set E3) : Prop where
  domain : IsOpen U
  bounded : ∀ y ∈ U, BoundedJets f y
  pointwise : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (H y))

namespace JetLimit

lemma tendsto (h : JetLimit f H U) (hx : x ∈ U) :
    Tendsto (fun p => f p.1 p.2) (around x) (𝓝 (H x)) :=
  BoundedJets.transfer h.bounded h.pointwise hx

variable [CompleteSpace F]

lemma deriv (h : JetLimit f H U) :
    JetLimit (fun n => fderiv ℝ (f n)) (fderiv ℝ H) U :=
  ⟨h.domain,fun y hy => (h.bounded y hy).deriv,fun _ hy =>
    (BoundedJets.deriv_limit h.domain h.bounded h.pointwise hy).2⟩

lemma smooth (h : JetLimit f H U) : ContDiffOn ℝ ∞ H U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx =>
      (BoundedJets.deriv_limit h.domain h.bounded h.pointwise hx).1.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen h.domain]
    exact ⟨fun _ hx =>
      (BoundedJets.deriv_limit h.domain h.bounded h.pointwise hx).1.differentiableWithinAt,
      by simp,ih h.deriv⟩

end JetLimit

lemma Parametrization.bounded.jetLimit {g : E3 → Bil3} {S : ℕ → ℝ} {G : ℕ → E3 → E3}
    {H : E3 → Bil3} {P : Parametrization g S G H} (hb : P.bounded) (hg : ContDiff ℝ ∞ g) :
    JetLimit (fun n => scaledPullback g (S n) (G n)) H (interior P.K) := by
  refine ⟨isOpen_interior,?_,fun _ hx => P.metric.tendsto_at (interior_subset hx)⟩
  intro y hy
  have hK : ∀ᶠ p in around y, p.2 ∈ P.K :=
    tendsto_snd.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hy))
  refine BoundedJets.of_orders (((tendsto_fst.eventually P.maps).and hK).mono fun p hp =>
    smooth_pullback hg (hp.1 _ hp.2)) fun j => ?_
  obtain ⟨C,hC⟩ := hb j
  exact ⟨C,((tendsto_fst.eventually hC).and hK).mono fun _ hp => hp.1 _ hp.2⟩

end StationaryEnds.RiemannianAppendix.Blowdown
