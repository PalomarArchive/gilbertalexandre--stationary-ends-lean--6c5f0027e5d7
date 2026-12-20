module

public import StationaryEnds.RiemannianAppendix.BlowdownDistance

/-!
# Uniform metric estimates from a positive definite limit

Start with convergence on a parameter neighborhood and a positive
definite form at its center. Compactness of the unit sphere produces
two-sided estimates on a smaller ball simultaneously for all large
indices. The lower bound gives quantitative comparisons between any
of the nearby metrics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

lemma bilinear_le (A : Bil3) (v : E3) : A v v ≤ ‖A‖ * ‖v‖ ^ 2 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact ((A v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (A.le_opNorm v) (norm_nonneg _))

lemma change_metric {A B : Bil3} {δ : ℝ} (h : ‖A-B‖ ≤ δ) (v : E3) :
    A v v ≤ B v v + δ * ‖v‖^2 := by
  have hh := (bilinear_le (A-B) v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [sub_apply,sub_apply] at hh
  linarith

lemma elliptic {A : Bil3} (h : ∀ v, v ≠ 0 → 0 < A v v) :
    ∃ b > (0:ℝ), ∀ v, b * ‖v‖^2 ≤ A v v := by
  have hc : Continuous (fun v : E3 => A v v) := A.continuous.clm_apply continuous_id
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:E3) 1).exists_isMinOn
    (show (sphere (0:E3) 1).Nonempty from ⟨outward,by simp [norm_outward]⟩) hc.continuousOn
  have hn : ‖u‖ = 1 := by simpa using hu
  refine ⟨A u u,h u (norm_pos_iff.mp (by rw [hn]; exact one_pos)),?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  obtain ⟨h₁,h₂⟩ := RadialMap.unit_vector hp
  have he : ‖v‖⁻¹ • v ∈ sphere (0:E3) 1 := by rw [mem_sphere,dist_zero_right,h₁]
  have hq := mul_le_mul_of_nonneg_right (hm he) (sq_nonneg ‖v‖)
  have hid : A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 = A v v := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    field_simp
  exact hq.trans_eq hid

private lemma reverse_norm (A B : Bil3) : ‖A-B‖ = ‖B-A‖ := norm_sub_rev A B

private lemma triangle_norm (A B C : Bil3) : ‖A-C‖ ≤ ‖A-B‖ + ‖B-C‖ := by
  have h {E : Type} [NormedAddCommGroup E] (a b c : E) :
      ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simp only [← dist_eq_norm]
    exact dist_triangle a b c
  exact h A B C

/-- The metric lower bound holds on a ball of twice the working radius. -/
structure Bounds (g : E3 → Bil3) (S : ℕ → ℝ) (F : ℕ → E3 → E3)
    (H : E3 → Bil3) (R c B : ℝ) : Prop where
  radius : 0 < R
  coefficient : 0 < c
  constant : 0 < B
  chart : ∀ᶠ n in atTop, MetricChart g (S n) (F n) R c
  upper : ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 R, ∀ v,
    scaledPullback g (S n) (F n) x v v ≤ B^2 * ‖v‖^2
  lower : ∀ x ∈ closedBall 0 R, ∀ v, c^2 * ‖v‖^2 ≤ H x v v
  limit : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 R,
    ‖scaledPullback g (S n) (F n) x - H x‖ ≤ ε

variable {g H : E3 → Bil3} {S : ℕ → ℝ} {F : ℕ → E3 → E3} {R c B : ℝ}

theorem Parametrization.bounds (A : Parametrization g S F H) (hg : ContDiff ℝ ∞ g)
    (hS : Tendsto S atTop atTop) (hpos : ∀ v, v ≠ 0 → 0 < H 0 v v) :
    ∃ R c B, closedBall (0:E3) R ⊆ A.K ∧ Bounds g S F H R c B := by
  obtain ⟨b,hb,hb'⟩ := elliptic hpos
  let c := √(b/2)
  let B := √(‖H 0‖ + b)
  have hc : 0 < c := by unfold c; positivity
  have hB : 0 < B := by unfold B; positivity
  have hc' : c^2 = b/2 := Real.sq_sqrt (by positivity)
  have hB' : B^2 = ‖H 0‖ + b := Real.sq_sqrt (by positivity)
  have hz : {u | ‖H u - H 0‖ < b/4} ∈ 𝓝 (0:E3) := by
    have hh {E : Type} [NormedAddCommGroup E] {f : E3 → E} (hc : ContinuousAt f 0) :
        {u | ‖f u - f 0‖ < b/4} ∈ 𝓝 (0:E3) := by
      have h := (hc.sub (continuousAt_const (y := f 0))).norm
      exact h.preimage_mem_nhds (gt_mem_nhds (by simp; positivity))
    exact hh (E := Bil3) (A.cont hg)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem A.center hz)
  let R := r/2
  have hR : 0 < R := half_pos hr
  have hk : ball (0:E3) (2*R) ⊆ A.K := fun x hx => (hr' (by
    simpa only [R,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hx)).1
  have hq : closedBall (0:E3) R ⊆ ball 0 (2*R) := closedBall_subset_ball (by linarith)
  have hh : ∀ x ∈ ball (0:E3) (2*R), ‖H x - H 0‖ ≤ b/4 :=
    fun x hx => le_of_lt ((hr' (by simpa only [R,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hx)).2)
  have hlim (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ ball (0:E3) (2*R),
      ‖scaledPullback g (S n) (F n) x - H x‖ ≤ ε := by
    have hf {E : Type} [NormedAddCommGroup E] {f : ℕ → E3 → E} {h : E3 → E}
        (h₀ : TendstoUniformlyOn f h atTop A.K) := Metric.tendstoUniformlyOn_iff.mp h₀ _ he
    filter_upwards [hf (E := Bil3) A.metric] with n hn
    intro x hx
    have hdist {E : Type} [NormedAddCommGroup E] {a b : E} (h : dist a b < ε) :
        ‖b-a‖ ≤ ε := by rw [← dist_eq_norm,dist_comm]; exact h.le
    exact hdist (E := Bil3) (hn x (hk hx))
  have hm : ∀ᶠ n in atTop, ∀ x ∈ ball (0:E3) (2*R),
      ‖scaledPullback g (S n) (F n) x - H 0‖ ≤ b/2 := by
    filter_upwards [hlim _ (show 0 < b/4 by positivity)] with n hn
    intro x hx
    refine (triangle_norm _ (H x) _).trans ?_
    linarith [hn x hx,hh x hx]
  have hlow {M : Bil3} (hM : ‖M - H 0‖ ≤ b/2) (v : E3) :
      c^2 * ‖v‖^2 ≤ M v v := by
    rw [reverse_norm] at hM
    rw [hc']
    linarith [change_metric hM v,hb' v]
  refine ⟨R,c,B,hq.trans hk,hR,hc,hB,?_,?_,
    fun x hx => hlow ((hh x (hq hx)).trans (by linarith)),
    fun ε he => (hlim ε he).mono fun _ hn x hx => hn x (hq hx)⟩
  · filter_upwards [A.inj,A.maps,hS.eventually (eventually_gt_atTop 0),hm] with n hi hd hs hn
    exact ⟨hR,hs,hc,hi.mono hk,fun x hx => hd x (hk hx),fun x hx => hlow (hn x hx)⟩
  · filter_upwards [hm] with n hn
    intro x hx v
    rw [hB']
    linarith [change_metric (hn x (hq hx)) v,bilinear_le (H 0) v,
      mul_nonneg hb.le (sq_nonneg ‖v‖)]

namespace Bounds

variable (A : Bounds g S F H R c B)

private lemma ratio {L M : Bil3} {δ : ℝ} (hd : 0 < δ)
    (hm : ‖M-L‖ ≤ δ * c^2) (hl : ∀ v, c^2 * ‖v‖^2 ≤ L v v) (v : E3) :
    M v v ≤ (1+δ)^2 * L v v := by
  have h0 : 0 ≤ L v v := (by positivity : 0 ≤ c^2 * ‖v‖^2).trans (hl v)
  linarith [change_metric hm v,mul_le_mul_of_nonneg_left (hl v) hd.le,
    mul_nonneg (show 0 ≤ δ + δ^2 by positivity) h0]

include A in
theorem compare {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ atTop, ∀ x ∈ closedBall 0 R, ∀ v,
      scaledPullback g (S p.1) (F p.1) x v v ≤
        (1+δ)^2 * scaledPullback g (S p.2) (F p.2) x v v := by
  have h := A.limit _ (half_pos (mul_pos hd (pow_pos A.coefficient 2)))
  filter_upwards [tendsto_fst.eventually h,tendsto_snd.eventually h,
    tendsto_snd.eventually A.chart] with p hn hm hc
  intro x hx v
  refine ratio hd ?_ (hc.bound x (hc.collar hx)) v
  exact (triangle_norm _ (H x) _).trans (by
    rw [reverse_norm (H x)]
    exact (add_le_add (hn x hx) (hm x hx)).trans_eq (add_halves _))

include A in
theorem to_limit {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 R, ∀ v,
      H x v v ≤ (1+δ)^2 * scaledPullback g (S n) (F n) x v v := by
  filter_upwards [A.limit _ (mul_pos hd (pow_pos A.coefficient 2)),A.chart] with n hn hc
  intro x hx v
  refine ratio hd ?_ (hc.bound _ (hc.collar hx)) v
  rw [reverse_norm]
  exact hn x hx

end Bounds

end StationaryEnds.RiemannianAppendix.Blowdown
