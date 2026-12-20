module

public import StationaryEnds.Completeness.IntrinsicLength
public import StationaryEnds.Completeness.EscapingSegment
public import StationaryEnds.Completeness.RampIndex

/-!
# From a subcritical conformal metric to orbit completeness

An incomplete orbit metric admits a finite escaping minimizing
geodesic. Apply the logarithmic index estimate on every sufficiently
short terminal interval. The same escaping curve then has finite
intrinsic length in each subcritical conformal metric.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


open scoped ENNReal

lemma Terminal.continuous (H : Terminal C Φ q u b) : ContinuousOn q (Ioc 0 b) :=
  fun t ht => ((H.unit t ht).tangent _ (left_mem_Icc.mpr ht.2)).continuousAt.continuousWithinAt

lemma Terminal.shorten (H : Terminal C Φ q u b) (ha : a ∈ Ioc 0 b) :
    Terminal C Φ q u a := by
  refine ⟨ha.1,fun d hd => ?_,fun c d hc hcd hd => H.distance c d hc hcd (hd.trans ha.2),
    H.escapes⟩
  exact unit_subarc (H.unit d ⟨hd.1,hd.2.trans ha.2⟩) le_rfl ha.2

lemma Terminal.incomplete (H : Terminal C Φ q u b) : ¬ Complete g := by
  have he (a : ℝ) (ha : a ∈ Ioc 0 b) : (∫ t in a..b, speed g q u t) ≤ b := by
    have hh : EqOn (speed g q u) (fun _ => (1:ℝ)) (uIcc a b) := by
      rw [uIcc_of_le ha.2]
      intro t ht
      simp [speed,(H.unit _ ha).unit t ht]
    rw [intervalIntegral.integral_congr hh, intervalIntegral.integral_const,smul_eq_mul,mul_one]
    linarith [ha.1]
  have hf := finite_length (fun a ha => (H.unit a ha).admissible)
    (fun a ha => speed_integrable C.smooth.continuous ha.2 (H.unit a ha).admissible) he
  exact fun h => hf.ne (h.2 b H.positive q H.continuous H.escapes)

def conformal (g : E3 → Bil3) (ℓ : E3 → ℝ) (p : ℝ) (x : E3) : Bil3 :=
  exp (-p * ℓ x) ^ 2 • g x

variable {ℓ : E3 → ℝ} {p : ℝ}

lemma conformal_speed (g : E3 → Bil3) (ℓ : E3 → ℝ) (p : ℝ)
    (q u : ℝ → E3) (t : ℝ) :
    speed (conformal g ℓ p) q u t = exp (-p * ℓ (q t)) * speed g q u t := by
  simp only [speed,conformal,smul_apply,smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (exp_pos _).le]

lemma Terminal.weight_speed (H : Terminal C Φ q u b) (ℓ : E3 → ℝ) (p : ℝ) {t : ℝ}
    (ht : t ∈ Ioc 0 b) :
    speed (conformal g ℓ p) q u t = weight p (ℓ ∘ q) t := by
  rw [conformal_speed,Completeness.speed,(H.unit _ ht).unit _ (left_mem_Icc.mpr ht.2),
    Real.sqrt_one,mul_one]
  rfl

variable [MeasurableSpace X] {μ : Measure X}

theorem complete_of_proper [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g) :
    Complete g := by
  refine ⟨intrinsic_finite h.smooth.continuous,fun b hb q _ hq => length_eq_top ?_⟩
  intro M
  have ht := (tendsto_dist_right_cocompact_atTop (Φ (q b))).comp
    (Φ.isClosedEmbedding.tendsto_cocompact.comp hq)
  obtain ⟨a,ha',hm⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    (ht.eventually (eventually_ge_atTop M))).exists
  exact ⟨a,ha',by rw [intrinsic_eq_dist h ha]; exact ENNReal.ofReal_le_ofReal hm⟩

theorem proper_of_complete [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (hg : Complete g) : ProperSpace X := by
  by_contra hn
  obtain ⟨_,_,_,hd⟩ := escaping_segment h ha C hn
  exact hd.incomplete hg

theorem complete_iff_proper [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) : Complete g ↔ ProperSpace X :=
  ⟨proper_of_complete h ha C,fun _ => complete_of_proper h ha⟩

/-- The exterior part of the stationary Ricci bound. -/
def LapseBound (C : MetricConnection g) (ℓ : E3 → ℝ) : Prop :=
  ∀ᶠ x in cocompact E3, ContDiffAt ℝ ∞ ℓ x ∧
    ∀ v : E3, 2 * (fderiv ℝ ℓ x v)^2 ≤ C.ricci x v

theorem Terminal.oscillation (H : Terminal C Φ q u b) (h : Physical μ Φ g)
    (hl : LapseBound C ℓ) :
    ∃ d ∈ Ioc 0 b, ContinuousOn (ℓ ∘ q) (Ioc 0 d) ∧ ∀ a ∈ Ioc 0 d,
      |ℓ (q d) - ℓ (q a)| ≤ log (d/a)/2 + 3 := by
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (H.escapes.eventually hl)
  let d := min b r / 2
  have h₀ : 0 < d := half_pos (lt_min H.positive hr)
  have h₁ : 2*d ≤ b := by unfold d; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _
  have h₂ : 2*d ≤ r := by unfold d; rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _
  have hd : d ∈ Ioc 0 b := ⟨h₀,by linarith⟩
  refine ⟨d,hd,?_,?_⟩
  · intro x hx
    have hi : x ∈ Ioc 0 r := ⟨hx.1,by linarith [hx.2]⟩
    exact (hs hi).1.continuousAt.comp_continuousWithinAt ((H.shorten hd).continuous x hx)
  intro a ha
  have hp := half_pos ha.1
  have hq : a/2 ≤ 2*d := by linarith [ha.2]
  have hi : Icc (a/2) (2*d) ⊆ Ioc 0 r := fun _ ht =>
    ⟨hp.trans_le ht.1,ht.2.trans h₂⟩
  exact log_bound h ha.1 ha.2
    (unit_subarc (H.unit _ ⟨hp,hq.trans h₁⟩) le_rfl h₁) (H.distance _ _ hp hq h₁)
    (fun _ ht => (hs (hi ht)).1) (fun _ ht => (hs (hi ht)).2 _)

theorem Terminal.conformal_finite (H : Terminal C Φ q u b) (h : Physical μ Φ g)
    (hl : LapseBound C ℓ) (hp : |p| < 2) :
    ∃ d ∈ Ioc 0 b, curveLength (conformal g ℓ p) q d < ⊤ := by
  obtain ⟨d,hd,hc,ho⟩ := H.oscillation h hl
  have G := H.shorten hd
  let M := 2*d*exp (3*|p| - p * ℓ (q d)) / (2 - |p|)
  have he (a : ℝ) (ha : a ∈ Ioc 0 d) :
      IntervalIntegrable (speed (conformal g ℓ p) q u) volume a d ∧
      (∫ x in a..d, speed (conformal g ℓ p) q u x) ≤ M := by
    have hi : Icc a d ⊆ Ioc 0 d := fun _ ht => ⟨ha.1.trans_le ht.1,ht.2⟩
    obtain ⟨hj,hm⟩ := subcritical_integral hp ha.1 ha.2 (hc.mono hi)
      (fun t ht => ho t (hi ht))
    have hf : EqOn (weight p (ℓ ∘ q)) (speed (conformal g ℓ p) q u) (uIcc a d) := by
      rw [uIcc_of_le ha.2]
      exact fun _ ht => (G.weight_speed ℓ p (hi ht)).symm
    exact ⟨IntervalIntegrable.congr (hf.mono uIoc_subset_uIcc) hj,
      (intervalIntegral.integral_congr hf).symm.le.trans hm⟩
  exact ⟨d,hd,finite_length (fun a ha => (G.unit a ha).admissible)
    (fun a ha => (he a ha).1) (fun a ha => (he a ha).2)⟩

theorem proper_of_subcritical [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hl : LapseBound C ℓ) (hp : |p| < 2) (hc : Complete (conformal g ℓ p)) : ProperSpace X := by
  by_contra hn
  obtain ⟨q,u,b,H⟩ := escaping_segment h ha C hn
  obtain ⟨d,hd,hf⟩ := H.conformal_finite h hl hp
  exact hf.ne (hc.2 d hd.1 q (H.shorten hd).continuous H.escapes)

theorem complete_of_subcritical [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hl : LapseBound C ℓ) (hp : |p| < 2) (hc : Complete (conformal g ℓ p)) : Complete g := by
  have := proper_of_subcritical h ha hl hp hc
  exact complete_of_proper h ha

theorem gamma_of_rest [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hl : LapseBound C ℓ) (hc : Complete (conformal g ℓ 1)) : Complete g :=
  complete_of_subcritical h ha hl (by norm_num : |(1:ℝ)| < 2) hc

end StationaryEnds.Completeness
