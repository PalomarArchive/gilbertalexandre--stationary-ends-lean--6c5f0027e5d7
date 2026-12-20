module

public import Mathlib

/-!
# Outgoing geodesic straightening (eq. `eq:straighten`)

Section 8 of `Stationary-Ends.tex` (lines 585–590). In a Cartesian exterior chart with
`γ - I = O(|y|^{-3/2})` and Christoffel field `Γ = O(|y|^{-5/2})`, `DΓ = O(|y|^{-7/2})`, the
outgoing `γ`-geodesic in the direction of a unit vector `n` is `Y(R) = R n + w(R)` with
`w(R) = -∫_R^∞ (s - R) Γ(s n + w(s))(n + w'(s), n + w'(s)) ds` (eq. (35)).

* **Contraction** (`straightenMap`, `contractingWith_straightenMap`): on the closed set of bounded
  continuous pairs `(w, v)` with `|w(R)| ≤ δ R^{-1/2}`, `|v(R)| ≤ δ R^{-3/2}`, the pair version
  `(w, v) ↦ (-∫_R^∞ (s - R) F, ∫_R^∞ F)` of eq. (35), `F(s) = Γ(s n + w)(n + v, n + v)`, is a
  `½`-contraction once `R₀` exceeds an explicit threshold in the decay constant `C`
  (`Radii`, `radii_of_threshold`).
* **Fixed point** (`geodesic_straightening`): the unique fixed point gives `w` with
  `w' = v`, the weighted bounds, eq. (35) literally (with `∂_s w`), `w ∈ C²` and the geodesic
  equation `w'' + Γ(R n + w)(n + w', n + w') = 0`.
-/

@[expose] public section

set_option maxSynthPendingDepth 6

namespace StationaryEnds.Completion

open Filter Topology Metric Set MeasureTheory
open scoped BoundedContinuousFunction

/-! ### Power weights -/

section Weights

theorem rpow_neg_le_of_le {s t a : ℝ} (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a) :
    t ^ (-a) ≤ s ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos hs hst (neg_nonpos.2 ha)

theorem rpow_neg_le_one' {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) : s ^ (-a) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.2 ha)

theorem half_rpow_neg {s : ℝ} (hs : 0 < s) (a : ℝ) : (s / 2) ^ (-a) = 2 ^ a * s ^ (-a) := by
  rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

theorem two_rpow_five_halves_le : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 := by
  calc (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 2 ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 8 := by norm_num

theorem two_rpow_seven_halves_le : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 := by
  calc (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 2 ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 16 := by norm_num

/-- `s · s^{-a} = s^{1-a}`. -/
theorem mul_rpow_neg {s : ℝ} (hs : 0 < s) (a : ℝ) : s * s ^ (-a) = s ^ (-(a - 1)) := by
  rw [show -(a - 1) = 1 + -a by ring, Real.rpow_add hs, Real.rpow_one]

/-- `∫_R^∞ s^{-3/2} ds = 2 R^{-1/2}`. -/
theorem integral_Ioi_rpow_three_halves {R : ℝ} (hR : 0 < R) :
    ∫ s in Ioi R, s ^ (-(3 / 2 : ℝ)) = 2 * R ^ (-(1 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hR,
    show (-(3 / 2 : ℝ) + 1) = -(1 / 2) by norm_num]
  ring

/-- `∫_R^∞ s^{-5/2} ds = ⅔ R^{-3/2}`. -/
theorem integral_Ioi_rpow_five_halves {R : ℝ} (hR : 0 < R) :
    ∫ s in Ioi R, s ^ (-(5 / 2 : ℝ)) = 2 / 3 * R ^ (-(3 / 2 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hR,
    show (-(5 / 2 : ℝ) + 1) = -(3 / 2) by norm_num]
  ring

end Weights

/-! ### Tail integrals `∫_R^∞` -/

section Tails

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Splitting `∫_{(a, ∞)} = ∫_a^m + ∫_{(m, ∞)}`. -/
theorem integral_Ioi_eq_sub {H : ℝ → E} {a m : ℝ} (ham : a ≤ m) (hi : IntegrableOn H (Ioi a)) :
    ∫ s in Ioi m, H s = (∫ s in Ioi a, H s) - ∫ s in a..m, H s := by
  rw [intervalIntegral.integral_of_le ham, ← Ioc_union_Ioi_eq_Ioi ham,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (Ioc_subset_Ioi_self)) (hi.mono_set (Ioi_subset_Ioi ham))]
  abel

omit [CompleteSpace E] in
/-- `R ↦ ∫_{(max R a, ∞)} H` is continuous for continuous `H` integrable near `+∞`. -/
theorem continuous_tail_integral {H : ℝ → E} {a : ℝ} (hc : Continuous H)
    (hi : IntegrableOn H (Ioi a)) : Continuous fun R => ∫ s in Ioi (max R a), H s := by
  have : (fun R => ∫ s in Ioi (max R a), H s) =
      fun R => (∫ s in Ioi a, H s) - ∫ s in a..max R a, H s := by
    funext R
    exact integral_Ioi_eq_sub (le_max_right R a) hi
  rw [this]
  exact continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun x y => hc.intervalIntegrable x y) a).comp (continuous_id.max continuous_const))

/-- `d/dR ∫_R^∞ H = -H(R)` for `R > a`. -/
theorem hasDerivAt_tail_integral {H : ℝ → E} {a R : ℝ} (hc : Continuous H)
    (hi : IntegrableOn H (Ioi a)) (hR : a < R) :
    HasDerivAt (fun R => ∫ s in Ioi R, H s) (-H R) R := by
  have h1 : HasDerivAt (fun R => (∫ s in Ioi a, H s) - ∫ s in a..R, H s) (0 - H R) R :=
    (hasDerivAt_const R _).sub (hc.integral_hasStrictDerivAt a R).hasDerivAt
  rw [zero_sub] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hR] with R' hR'
  exact integral_Ioi_eq_sub (le_of_lt hR') hi

/-- The weighted tail `-∫_R^∞ (s - R) H(s) ds` has derivative `∫_R^∞ H`. -/
theorem hasDerivAt_weighted_tail {H : ℝ → E} {a R : ℝ} (hc : Continuous H)
    (hi : IntegrableOn H (Ioi a)) (hi' : IntegrableOn (fun s => s • H s) (Ioi a))
    (hR : a < R) :
    HasDerivAt (fun R => -∫ s in Ioi R, (s - R) • H s) (∫ s in Ioi R, H s) R := by
  have hsplit : ∀ R', a < R' →
      (-∫ s in Ioi R', (s - R') • H s) = R' • (∫ s in Ioi R', H s) - ∫ s in Ioi R', s • H s := by
    intro R' hR'
    have e : ∀ s, (s - R') • H s = s • H s - R' • H s := fun s => sub_smul _ _ _
    simp_rw [e]
    have hA : IntegrableOn (fun s => s • H s) (Ioi R') := hi'.mono_set (Ioi_subset_Ioi hR'.le)
    have hB : IntegrableOn (fun s => R' • H s) (Ioi R') :=
      (hi.mono_set (Ioi_subset_Ioi hR'.le)).smul R'
    have e2 : ∫ s in Ioi R', (s • H s - R' • H s) =
        (∫ s in Ioi R', s • H s) - ∫ s in Ioi R', R' • H s := integral_sub hA hB
    rw [e2, integral_smul]
    abel
  have h1 := ((hasDerivAt_id R).smul (hasDerivAt_tail_integral hc hi hR)).sub
    (hasDerivAt_tail_integral ((continuous_id.smul hc)) hi' hR)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id, Pi.smul_apply', one_smul, smul_neg]
    abel
  · filter_upwards [Ioi_mem_nhds hR] with R' hR'
    exact hsplit R' hR'

end Tails

/-! ### The straightening operator -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Decay of the Christoffel field on `|y| ≥ ρ`: `Γ = O(|y|^{-5/2})`, `DΓ = O(|y|^{-7/2})`. -/
structure ChristoffelDecay (Γ : E → E →L[ℝ] E →L[ℝ] E) (C ρ : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  rho_pos : 0 < ρ
  diff : ∀ y : E, ρ ≤ ‖y‖ → DifferentiableAt ℝ Γ y
  bound : ∀ y : E, ρ ≤ ‖y‖ → ‖Γ y‖ ≤ C * ‖y‖ ^ (-(5 / 2 : ℝ))
  dbound : ∀ y : E, ρ ≤ ‖y‖ → ‖fderiv ℝ Γ y‖ ≤ C * ‖y‖ ^ (-(7 / 2 : ℝ))

/-- Admissible radii: `R₀ ≥ 1`, `R₀ ≥ 2ρ`, `64 C ≤ δ ≤ R₀ / 2` and `384 C ≤ √R₀`. -/
structure Radii (C ρ δ R₀ : ℝ) : Prop where
  one_le : 1 ≤ R₀
  rho_le : 2 * ρ ≤ R₀
  delta_ge : 64 * C ≤ δ
  delta_le : 2 * δ ≤ R₀
  contr : 384 * C ≤ R₀ ^ (1 / 2 : ℝ)

/-- The explicit threshold: with `δ = 64 C`, every `R₀ ≥ max(1, 2ρ, 128 C, (384 C)²)` is admissible. -/
theorem radii_of_threshold {C ρ R₀ : ℝ}
    (hR : max (max 1 (2 * ρ)) (max (128 * C) ((384 * C) ^ 2)) ≤ R₀) :
    Radii C ρ (64 * C) R₀ := by
  simp only [max_le_iff] at hR
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR
  refine ⟨h1, h2, le_rfl, by linarith, ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le h4

/-- The geodesic forcing `F = Γ(s n + w)(n + v, n + v)` at a point `p = (w, v)`. -/
noncomputable def forcing (Γ : E → E →L[ℝ] E →L[ℝ] E) (n : E) (p : E × E) (s : ℝ) : E :=
  Γ (s • n + p.1) (n + p.2) (n + p.2)

/-- The forcing along a bounded continuous candidate, frozen below `R₀`. -/
noncomputable def forcingC (Γ : E → E →L[ℝ] E →L[ℝ] E) (n : E) (R₀ : ℝ) (f : ℝ →ᵇ (E × E)) (s : ℝ) : E :=
  forcing Γ n (f (max s R₀)) (max s R₀)

/-- The pair version of eq. (35): `(w, v) ↦ (-∫_R^∞ (s - R) F, ∫_R^∞ F)`, frozen below `R₀`. -/
noncomputable def straightenOp (Γ : E → E →L[ℝ] E →L[ℝ] E) (n : E) (R₀ : ℝ) (f : ℝ →ᵇ (E × E)) (R : ℝ) :
    E × E :=
  (-∫ s in Ioi (max R R₀), (s - max R R₀) • forcingC Γ n R₀ f s,
    ∫ s in Ioi (max R R₀), forcingC Γ n R₀ f s)

/-- The weighted ball `|w(R)| ≤ δ R^{-1/2}`, `|v(R)| ≤ δ R^{-3/2}` (frozen below `R₀`). -/
def admissible (δ R₀ : ℝ) : Set (ℝ →ᵇ (E × E)) :=
  {f | ∀ R, ‖(f R).1‖ ≤ δ * max R R₀ ^ (-(1 / 2 : ℝ)) ∧
    ‖(f R).2‖ ≤ δ * max R R₀ ^ (-(3 / 2 : ℝ))}

omit [NormedSpace ℝ E] in
theorem isClosed_admissible (δ R₀ : ℝ) : IsClosed (admissible (E := E) δ R₀) := by
  have : admissible (E := E) δ R₀ = ⋂ R : ℝ,
      ({f : ℝ →ᵇ (E × E) | ‖(f R).1‖ ≤ δ * max R R₀ ^ (-(1 / 2 : ℝ))} ∩
       {f | ‖(f R).2‖ ≤ δ * max R R₀ ^ (-(3 / 2 : ℝ))}) := by
    ext f; simp [admissible, forall_and]
  rw [this]
  refine isClosed_iInter fun R => IsClosed.inter ?_ ?_
  · exact isClosed_le (continuous_norm.comp (continuous_fst.comp (continuous_eval_const R)))
      continuous_const
  · exact isClosed_le (continuous_norm.comp (continuous_snd.comp (continuous_eval_const R)))
      continuous_const

omit [NormedSpace ℝ E] in
theorem zero_mem_admissible {δ R₀ : ℝ} (hδ : 0 ≤ δ) (hR₀ : 0 < R₀) :
    (0 : ℝ →ᵇ (E × E)) ∈ admissible δ R₀ := by
  intro R
  have hm : 0 < max R R₀ := lt_max_of_lt_right hR₀
  simp only [FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, norm_zero]
  exact ⟨by positivity, by positivity⟩

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {C ρ δ R₀ : ℝ} {n : E}

omit [NormedSpace ℝ E] in
/-- Geometry of the weighted ball at radius `s ≥ R₀`: `|w| ≤ s/2`, `|v| ≤ 1/2`. -/
theorem ball_geometry (hR : Radii C ρ δ R₀) (hC : 0 ≤ C) {s : ℝ} (hs : R₀ ≤ s) {p : E × E}
    (hp1 : ‖p.1‖ ≤ δ * s ^ (-(1 / 2 : ℝ))) (hp2 : ‖p.2‖ ≤ δ * s ^ (-(3 / 2 : ℝ))) :
    ‖p.1‖ ≤ s / 2 ∧ ‖p.2‖ ≤ 1 / 2 := by
  have hs1 : 1 ≤ s := hR.one_le.trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hδ0 : 0 ≤ δ := by linarith [hR.delta_ge, hC]
  have hδs : δ ≤ s / 2 := by linarith [hR.delta_le]
  constructor
  · calc ‖p.1‖ ≤ δ * s ^ (-(1 / 2 : ℝ)) := hp1
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (rpow_neg_le_one' hs1 (by norm_num)) hδ0
      _ ≤ s / 2 := by linarith
  · calc ‖p.2‖ ≤ δ * s ^ (-(3 / 2 : ℝ)) := hp2
      _ ≤ s / 2 * s ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = s ^ (-(1 / 2 : ℝ)) / 2 := by
          rw [div_mul_eq_mul_div, mul_rpow_neg hs0, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      _ ≤ 1 / 2 := by linarith [rpow_neg_le_one' hs1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

/-- On the ball `|y - s n| ≤ s/2` (with `|n| = 1`, `s ≥ R₀ ≥ 2ρ`): `|y| ≥ s/2 ≥ ρ`. -/
theorem norm_ge_of_mem_ball (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1) {s : ℝ} (hs : R₀ ≤ s) {y : E}
    (hy : ‖y - s • n‖ ≤ s / 2) : s / 2 ≤ ‖y‖ ∧ ρ ≤ ‖y‖ := by
  have hs0 : 0 < s := zero_lt_one.trans_le (hR.one_le.trans hs)
  have h : s / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le (s • n) (s • n - y)
    rw [sub_sub_cancel, norm_smul, hn, mul_one, Real.norm_of_nonneg hs0.le, norm_sub_rev] at this
    linarith
  exact ⟨h, by linarith [hR.rho_le]⟩

/-- `|Γ(y)| ≤ 8 C s^{-5/2}` on the ball `|y - s n| ≤ s/2`. -/
theorem norm_Gamma_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {s : ℝ} (hs : R₀ ≤ s) {y : E} (hy : ‖y - s • n‖ ≤ s / 2) :
    ‖Γ y‖ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le (hR.one_le.trans hs)
  obtain ⟨h1, h2⟩ := norm_ge_of_mem_ball hR hn hs hy
  calc ‖Γ y‖ ≤ C * ‖y‖ ^ (-(5 / 2 : ℝ)) := hΓ.bound y h2
    _ ≤ C * (s / 2) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_of_le (by positivity) h1 (by norm_num))
          hΓ.C_nonneg
    _ = C * 2 ^ (5 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) := by rw [half_rpow_neg hs0]; ring
    _ ≤ C * 8 * s ^ (-(5 / 2 : ℝ)) := by
        gcongr
        · exact hΓ.C_nonneg
        · exact two_rpow_five_halves_le
    _ = 8 * C * s ^ (-(5 / 2 : ℝ)) := by ring

/-- Lipschitz bound `|Γ(y₁) - Γ(y₂)| ≤ 16 C s^{-7/2} |y₁ - y₂|` on the convex ball
`|y - s n| ≤ s/2`. -/
theorem norm_Gamma_sub_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {s : ℝ} (hs : R₀ ≤ s) {y₁ y₂ : E} (hy₁ : ‖y₁ - s • n‖ ≤ s / 2)
    (hy₂ : ‖y₂ - s • n‖ ≤ s / 2) :
    ‖Γ y₁ - Γ y₂‖ ≤ 16 * C * s ^ (-(7 / 2 : ℝ)) * ‖y₁ - y₂‖ := by
  have hs0 : 0 < s := zero_lt_one.trans_le (hR.one_le.trans hs)
  have hmem : ∀ {y : E}, y ∈ closedBall (s • n) (s / 2) ↔ ‖y - s • n‖ ≤ s / 2 := by
    intro y; rw [mem_closedBall, dist_eq_norm]
  refine (convex_closedBall (s • n) (s / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hΓ.diff y (norm_ge_of_mem_ball hR hn hs (hmem.1 hy)).2) (fun y hy => ?_)
    (hmem.2 hy₂) (hmem.2 hy₁)
  obtain ⟨h1, h2⟩ := norm_ge_of_mem_ball hR hn hs (hmem.1 hy)
  calc ‖fderiv ℝ Γ y‖ ≤ C * ‖y‖ ^ (-(7 / 2 : ℝ)) := hΓ.dbound y h2
    _ ≤ C * (s / 2) ^ (-(7 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_of_le (by positivity) h1 (by norm_num))
          hΓ.C_nonneg
    _ = C * 2 ^ (7 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ)) := by rw [half_rpow_neg hs0]; ring
    _ ≤ C * 16 * s ^ (-(7 / 2 : ℝ)) := by
        gcongr
        · exact hΓ.C_nonneg
        · exact two_rpow_seven_halves_le
    _ = 16 * C * s ^ (-(7 / 2 : ℝ)) := by ring

/-- The forcing on the weighted ball: `|F| ≤ 32 C s^{-5/2}`. -/
theorem norm_forcing_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {s : ℝ} (hs : R₀ ≤ s) {p : E × E}
    (hp1 : ‖p.1‖ ≤ δ * s ^ (-(1 / 2 : ℝ))) (hp2 : ‖p.2‖ ≤ δ * s ^ (-(3 / 2 : ℝ))) :
    ‖forcing Γ n p s‖ ≤ 32 * C * s ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨g1, g2⟩ := ball_geometry hR hΓ.C_nonneg hs hp1 hp2
  have hy : ‖s • n + p.1 - s • n‖ ≤ s / 2 := by rw [add_sub_cancel_left]; exact g1
  have ha : ‖n + p.2‖ ≤ 3 / 2 := by
    calc ‖n + p.2‖ ≤ ‖n‖ + ‖p.2‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [hn]; linarith
  have hG := norm_Gamma_le hΓ hR hn hs hy
  have hw : 0 ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) := (norm_nonneg _).trans hG
  calc ‖forcing Γ n p s‖ ≤ ‖Γ (s • n + p.1)‖ * ‖n + p.2‖ * ‖n + p.2‖ :=
        (Γ (s • n + p.1)).le_opNorm₂ _ _
    _ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) * (3 / 2) * (3 / 2) := by gcongr
    _ ≤ 32 * C * s ^ (-(5 / 2 : ℝ)) := by nlinarith

/-- Lipschitz dependence of the forcing on the pair: `|F(p) - F(q)| ≤ 96 C s^{-5/2} |p - q|`. -/
theorem norm_forcing_sub_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {s : ℝ} (hs : R₀ ≤ s) {p q : E × E}
    (hp1 : ‖p.1‖ ≤ δ * s ^ (-(1 / 2 : ℝ))) (hp2 : ‖p.2‖ ≤ δ * s ^ (-(3 / 2 : ℝ)))
    (hq1 : ‖q.1‖ ≤ δ * s ^ (-(1 / 2 : ℝ))) (hq2 : ‖q.2‖ ≤ δ * s ^ (-(3 / 2 : ℝ))) :
    ‖forcing Γ n p s - forcing Γ n q s‖ ≤ 96 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ := by
  have hs1 : 1 ≤ s := hR.one_le.trans hs
  obtain ⟨gp1, gp2⟩ := ball_geometry hR hΓ.C_nonneg hs hp1 hp2
  obtain ⟨gq1, gq2⟩ := ball_geometry hR hΓ.C_nonneg hs hq1 hq2
  have hyp : ‖s • n + p.1 - s • n‖ ≤ s / 2 := by rw [add_sub_cancel_left]; exact gp1
  have hyq : ‖s • n + q.1 - s • n‖ ≤ s / 2 := by rw [add_sub_cancel_left]; exact gq1
  have hap : ‖n + p.2‖ ≤ 3 / 2 := by
    calc ‖n + p.2‖ ≤ ‖n‖ + ‖p.2‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [hn]; linarith
  have haq : ‖n + q.2‖ ≤ 3 / 2 := by
    calc ‖n + q.2‖ ≤ ‖n‖ + ‖q.2‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [hn]; linarith
  have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hd2 : ‖(n + p.2) - (n + q.2)‖ ≤ ‖p - q‖ := by
    rw [add_sub_add_left_eq_sub]; exact norm_snd_le (p - q)
  have hGq := norm_Gamma_le hΓ hR hn hs hyq
  have hL := norm_Gamma_sub_le hΓ hR hn hs hyp hyq
  rw [add_sub_add_left_eq_sub] at hL
  have h75 : s ^ (-(7 / 2 : ℝ)) ≤ s ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hC := hΓ.C_nonneg
  have hw : 0 ≤ s ^ (-(5 / 2 : ℝ)) := by positivity
  set a := n + p.2
  set b := n + q.2
  set A := Γ (s • n + p.1)
  set B := Γ (s • n + q.1)
  have e : forcing Γ n p s - forcing Γ n q s = (A - B) a a + B (a - b) a + B b (a - b) := by
    simp only [forcing, sub_apply, map_sub, A, B, a, b]
    abel
  rw [e]
  have t1 : ‖(A - B) a a‖ ≤ 16 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ * (3 / 2) * (3 / 2) := by
    calc ‖(A - B) a a‖ ≤ ‖A - B‖ * ‖a‖ * ‖a‖ := (A - B).le_opNorm₂ _ _
      _ ≤ (16 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖) * (3 / 2) * (3 / 2) := by
          gcongr
          calc ‖A - B‖ ≤ 16 * C * s ^ (-(7 / 2 : ℝ)) * ‖p.1 - q.1‖ := hL
            _ ≤ 16 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ := by gcongr
  have t2 : ‖B (a - b) a‖ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ * (3 / 2) := by
    calc ‖B (a - b) a‖ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ := B.le_opNorm₂ _ _
      _ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ * (3 / 2) := by gcongr
  have t3 : ‖B b (a - b)‖ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) * (3 / 2) * ‖p - q‖ := by
    calc ‖B b (a - b)‖ ≤ ‖B‖ * ‖b‖ * ‖a - b‖ := B.le_opNorm₂ _ _
      _ ≤ 8 * C * s ^ (-(5 / 2 : ℝ)) * (3 / 2) * ‖p - q‖ := by gcongr
  have hpq : 0 ≤ ‖p - q‖ := norm_nonneg _
  calc ‖(A - B) a a + B (a - b) a + B b (a - b)‖
      ≤ ‖(A - B) a a‖ + ‖B (a - b) a‖ + ‖B b (a - b)‖ := norm_add₃_le
    _ ≤ 96 * C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ := by
        have : 0 ≤ C * s ^ (-(5 / 2 : ℝ)) * ‖p - q‖ := by positivity
        nlinarith

end Operator

/-! ### The operator on the weighted ball -/

section OnBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {C ρ δ R₀ : ℝ} {n : E}

omit [NormedSpace ℝ E] in
theorem admissible_apply {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) {s : ℝ} (hs : R₀ ≤ s) :
    ‖(f s).1‖ ≤ δ * s ^ (-(1 / 2 : ℝ)) ∧ ‖(f s).2‖ ≤ δ * s ^ (-(3 / 2 : ℝ)) := by
  have := hf s
  rwa [max_eq_left hs] at this

theorem forcingC_eq {f : ℝ →ᵇ (E × E)} {s : ℝ} (hs : R₀ ≤ s) :
    forcingC Γ n R₀ f s = forcing Γ n (f s) s := by
  simp only [forcingC, max_eq_left hs]

theorem norm_forcingC_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (s : ℝ) :
    ‖forcingC Γ n R₀ f s‖ ≤ 32 * C * max s R₀ ^ (-(5 / 2 : ℝ)) := by
  have hm : R₀ ≤ max s R₀ := le_max_right _ _
  obtain ⟨h1, h2⟩ := admissible_apply hf hm
  exact norm_forcing_le hΓ hR hn hm h1 h2

theorem norm_forcingC_sub_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f g : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (hg : g ∈ admissible δ R₀) (s : ℝ) :
    ‖forcingC Γ n R₀ f s - forcingC Γ n R₀ g s‖ ≤
      96 * C * max s R₀ ^ (-(5 / 2 : ℝ)) * dist f g := by
  have hm : R₀ ≤ max s R₀ := le_max_right _ _
  obtain ⟨h1, h2⟩ := admissible_apply hf hm
  obtain ⟨h3, h4⟩ := admissible_apply hg hm
  refine (norm_forcing_sub_le hΓ hR hn hm h1 h2 h3 h4).trans ?_
  have hC := hΓ.C_nonneg
  have hm0 : 0 < max s R₀ := zero_lt_one.trans_le (hR.one_le.trans hm)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith)
    (Real.rpow_nonneg hm0.le _))
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist _

theorem continuous_forcingC (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) : Continuous (forcingC Γ n R₀ f) := by
  have hm : Continuous fun s : ℝ => max s R₀ := continuous_id.max continuous_const
  have hfm : Continuous fun s : ℝ => f (max s R₀) := f.continuous.comp hm
  have hy : Continuous fun s : ℝ => max s R₀ • n + (f (max s R₀)).1 :=
    (hm.smul continuous_const).add (continuous_fst.comp hfm)
  have ha : Continuous fun s : ℝ => n + (f (max s R₀)).2 :=
    continuous_const.add (continuous_snd.comp hfm)
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hs : R₀ ≤ max s R₀ := le_max_right _ _
  obtain ⟨h1, h2⟩ := admissible_apply hf hs
  obtain ⟨g1, -⟩ := ball_geometry hR hΓ.C_nonneg hs h1 h2
  have hyb : ‖max s R₀ • n + (f (max s R₀)).1 - max s R₀ • n‖ ≤ max s R₀ / 2 := by
    rw [add_sub_cancel_left]; exact g1
  have hΓc : ContinuousAt (fun s : ℝ => Γ (max s R₀ • n + (f (max s R₀)).1)) s :=
    ContinuousAt.comp (f := fun s : ℝ => max s R₀ • n + (f (max s R₀)).1) (g := Γ)
      (hΓ.diff _ (norm_ge_of_mem_ball hR hn hs hyb).2).continuousAt hy.continuousAt
  exact (hΓc.clm_apply ha.continuousAt).clm_apply ha.continuousAt

theorem integrableOn_forcingC (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) {m : ℝ} (hm : R₀ ≤ m) :
    IntegrableOn (forcingC Γ n R₀ f) (Ioi m) := by
  have hm0 : 0 < m := zero_lt_one.trans_le (hR.one_le.trans hm)
  refine Integrable.mono' (g := fun s : ℝ => 32 * C * s ^ (-(5 / 2 : ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hm0).const_mul (32 * C))
    (continuous_forcingC hΓ hR hn hf).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have := norm_forcingC_le hΓ hR hn hf s
  rwa [max_eq_left (hm.trans (le_of_lt hs))] at this

theorem integrableOn_smul_forcingC (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) {m : ℝ} (hm : R₀ ≤ m) :
    IntegrableOn (fun s => s • forcingC Γ n R₀ f s) (Ioi m) := by
  have hm0 : 0 < m := zero_lt_one.trans_le (hR.one_le.trans hm)
  refine Integrable.mono' (g := fun s : ℝ => 32 * C * s ^ (-(3 / 2 : ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hm0).const_mul (32 * C))
    ((continuous_id.smul (continuous_forcingC hΓ hR hn hf)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs0 : 0 < s := hm0.trans hs
  have := norm_forcingC_le hΓ hR hn hf s
  rw [max_eq_left (hm.trans (le_of_lt hs))] at this
  rw [norm_smul, Real.norm_of_nonneg hs0.le]
  calc s * ‖forcingC Γ n R₀ f s‖ ≤ s * (32 * C * s ^ (-(5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left this hs0.le
    _ = 32 * C * (s * s ^ (-(5 / 2 : ℝ))) := by ring
    _ = 32 * C * s ^ (-(3 / 2 : ℝ)) := by
        rw [mul_rpow_neg hs0, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]

/-- `∫_m^∞ (s - m) F = ∫_m^∞ s F - m ∫_m^∞ F`. -/
theorem integral_weighted_eq (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) {m : ℝ} (hm : R₀ ≤ m) :
    ∫ s in Ioi m, (s - m) • forcingC Γ n R₀ f s =
      (∫ s in Ioi m, s • forcingC Γ n R₀ f s) - m • ∫ s in Ioi m, forcingC Γ n R₀ f s := by
  have e : ∀ s, (s - m) • forcingC Γ n R₀ f s = s • forcingC Γ n R₀ f s -
      m • forcingC Γ n R₀ f s := fun s => sub_smul _ _ _
  simp_rw [e]
  have hA := integrableOn_smul_forcingC hΓ hR hn hf hm
  have hB : IntegrableOn (fun s => m • forcingC Γ n R₀ f s) (Ioi m) :=
    (integrableOn_forcingC hΓ hR hn hf hm).smul m
  have e2 : ∫ s in Ioi m, (s • forcingC Γ n R₀ f s - m • forcingC Γ n R₀ f s) =
      (∫ s in Ioi m, s • forcingC Γ n R₀ f s) - ∫ s in Ioi m, m • forcingC Γ n R₀ f s :=
    integral_sub hA hB
  rw [e2, integral_smul]

theorem continuous_straightenOp (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) :
    Continuous (straightenOp Γ n R₀ f) := by
  have hc := continuous_forcingC hΓ hR hn hf
  have hi := integrableOn_forcingC hΓ hR hn hf le_rfl
  have hi' := integrableOn_smul_forcingC hΓ hR hn hf le_rfl
  have h2 := continuous_tail_integral hc hi
  have h1 := continuous_tail_integral (continuous_id.smul hc) hi'
  have e : straightenOp Γ n R₀ f = fun R =>
      (-((∫ s in Ioi (max R R₀), s • forcingC Γ n R₀ f s) -
        max R R₀ • ∫ s in Ioi (max R R₀), forcingC Γ n R₀ f s),
       ∫ s in Ioi (max R R₀), forcingC Γ n R₀ f s) := by
    funext R
    simp only [straightenOp]
    rw [integral_weighted_eq hΓ hR hn hf (le_max_right R R₀)]
  rw [e]
  exact ((h1.sub ((continuous_id.max continuous_const).smul h2)).neg).prodMk h2

/-- Bounds on the operator: `|w| ≤ 64 C m^{-1/2}`, `|v| ≤ (64/3) C m^{-3/2}`. -/
theorem straightenOp_bounds (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (R : ℝ) :
    ‖(straightenOp Γ n R₀ f R).1‖ ≤ 64 * C * max R R₀ ^ (-(1 / 2 : ℝ)) ∧
    ‖(straightenOp Γ n R₀ f R).2‖ ≤ 64 / 3 * C * max R R₀ ^ (-(3 / 2 : ℝ)) := by
  set m := max R R₀ with hmdef
  have hm : R₀ ≤ m := le_max_right _ _
  have hm0 : 0 < m := zero_lt_one.trans_le (hR.one_le.trans hm)
  have hC := hΓ.C_nonneg
  constructor
  · simp only [straightenOp, norm_neg]
    rw [← hmdef]
    have hg : Integrable (fun s : ℝ => 32 * C * s ^ (-(3 / 2 : ℝ))) (volume.restrict (Ioi m)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul _
    refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))).trans (le_of_eq ?_)
    · have hs0 : 0 < s := hm0.trans hs
      have hb := norm_forcingC_le hΓ hR hn hf s
      rw [max_eq_left (hm.trans (le_of_lt hs))] at hb
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (le_of_lt hs))]
      calc (s - m) * ‖forcingC Γ n R₀ f s‖ ≤ s * (32 * C * s ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul (by linarith) hb (norm_nonneg _) hs0.le
        _ = 32 * C * (s * s ^ (-(5 / 2 : ℝ))) := by ring
        _ = 32 * C * s ^ (-(3 / 2 : ℝ)) := by
            rw [mul_rpow_neg hs0, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
    · rw [integral_const_mul, integral_Ioi_rpow_three_halves hm0]; ring
  · simp only [straightenOp]
    rw [← hmdef]
    have hg : Integrable (fun s : ℝ => 32 * C * s ^ (-(5 / 2 : ℝ))) (volume.restrict (Ioi m)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul _
    refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))).trans (le_of_eq ?_)
    · have hb := norm_forcingC_le hΓ hR hn hf s
      rwa [max_eq_left (hm.trans (le_of_lt hs))] at hb
    · rw [integral_const_mul, integral_Ioi_rpow_five_halves hm0]; ring

/-- Lipschitz bounds on the operator: `192 C m^{-1/2} d` and `64 C m^{-3/2} d`. -/
theorem straightenOp_sub_bounds (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) {f g : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (hg : g ∈ admissible δ R₀)
    (R : ℝ) :
    ‖(straightenOp Γ n R₀ f R).1 - (straightenOp Γ n R₀ g R).1‖ ≤
      192 * C * max R R₀ ^ (-(1 / 2 : ℝ)) * dist f g ∧
    ‖(straightenOp Γ n R₀ f R).2 - (straightenOp Γ n R₀ g R).2‖ ≤
      64 * C * max R R₀ ^ (-(3 / 2 : ℝ)) * dist f g := by
  set m := max R R₀ with hmdef
  have hm : R₀ ≤ m := le_max_right _ _
  have hm0 : 0 < m := zero_lt_one.trans_le (hR.one_le.trans hm)
  have hC := hΓ.C_nonneg
  have hd := dist_nonneg (x := f) (y := g)
  have hFf := integrableOn_forcingC hΓ hR hn hf hm
  have hFg := integrableOn_forcingC hΓ hR hn hg hm
  constructor
  · simp only [straightenOp]
    rw [← hmdef]
    have hwf : IntegrableOn (fun s => (s - m) • forcingC Γ n R₀ f s) (Ioi m) := by
      have e : (fun s => (s - m) • forcingC Γ n R₀ f s) = fun s => s • forcingC Γ n R₀ f s -
          m • forcingC Γ n R₀ f s := funext fun s => sub_smul _ _ _
      rw [e]; exact (integrableOn_smul_forcingC hΓ hR hn hf hm).sub (hFf.smul m)
    have hwg : IntegrableOn (fun s => (s - m) • forcingC Γ n R₀ g s) (Ioi m) := by
      have e : (fun s => (s - m) • forcingC Γ n R₀ g s) = fun s => s • forcingC Γ n R₀ g s -
          m • forcingC Γ n R₀ g s := funext fun s => sub_smul _ _ _
      rw [e]; exact (integrableOn_smul_forcingC hΓ hR hn hg hm).sub (hFg.smul m)
    rw [neg_sub_neg, norm_sub_rev, ← integral_sub hwf hwg]
    have hgi : Integrable (fun s : ℝ => 96 * C * dist f g * s ^ (-(3 / 2 : ℝ)))
        (volume.restrict (Ioi m)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul _
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))).trans (le_of_eq ?_)
    · have hs0 : 0 < s := hm0.trans hs
      have hb := norm_forcingC_sub_le hΓ hR hn hf hg s
      rw [max_eq_left (hm.trans (le_of_lt hs))] at hb
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (le_of_lt hs))]
      calc (s - m) * ‖forcingC Γ n R₀ f s - forcingC Γ n R₀ g s‖
          ≤ s * (96 * C * s ^ (-(5 / 2 : ℝ)) * dist f g) :=
            mul_le_mul (by linarith) hb (norm_nonneg _) hs0.le
        _ = 96 * C * dist f g * (s * s ^ (-(5 / 2 : ℝ))) := by ring
        _ = 96 * C * dist f g * s ^ (-(3 / 2 : ℝ)) := by
            rw [mul_rpow_neg hs0, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
    · rw [integral_const_mul, integral_Ioi_rpow_three_halves hm0]; ring
  · simp only [straightenOp]
    rw [← hmdef, ← integral_sub hFf hFg]
    have hgi : Integrable (fun s : ℝ => 96 * C * dist f g * s ^ (-(5 / 2 : ℝ)))
        (volume.restrict (Ioi m)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul _
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))).trans (le_of_eq ?_)
    · have hb := norm_forcingC_sub_le hΓ hR hn hf hg s
      rw [max_eq_left (hm.trans (le_of_lt hs))] at hb
      linarith
    · rw [integral_const_mul, integral_Ioi_rpow_five_halves hm0]; ring

theorem straightenOp_mem (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (R : ℝ) :
    ‖(straightenOp Γ n R₀ f R).1‖ ≤ δ * max R R₀ ^ (-(1 / 2 : ℝ)) ∧
    ‖(straightenOp Γ n R₀ f R).2‖ ≤ δ * max R R₀ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨h1, h2⟩ := straightenOp_bounds hΓ hR hn hf R
  have hC := hΓ.C_nonneg
  have hm0 : 0 < max R R₀ := lt_max_of_lt_right (zero_lt_one.trans_le hR.one_le)
  have hδ := hR.delta_ge
  constructor
  · refine h1.trans ?_
    gcongr
  · refine h2.trans ?_
    gcongr
    linarith

theorem norm_straightenOp_le (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀) (hn : ‖n‖ = 1)
    {f : ℝ →ᵇ (E × E)} (hf : f ∈ admissible δ R₀) (R : ℝ) :
    ‖straightenOp Γ n R₀ f R‖ ≤ δ := by
  obtain ⟨h1, h2⟩ := straightenOp_mem hΓ hR hn hf R
  have hm1 : 1 ≤ max R R₀ := hR.one_le.trans (le_max_right _ _)
  have hδ : 0 ≤ δ := by linarith [hR.delta_ge, hΓ.C_nonneg]
  rw [Prod.norm_def]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_of_le_one_right hδ (rpow_neg_le_one' hm1 (by norm_num))
  · exact mul_le_of_le_one_right hδ (rpow_neg_le_one' hm1 (by norm_num))

/-- The straightening operator as a bounded continuous function. -/
noncomputable def straightenBCF (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) (f : admissible (E := E) δ R₀) : ℝ →ᵇ (E × E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (straightenOp Γ n R₀ f)
    (continuous_straightenOp hΓ hR hn f.2) δ (norm_straightenOp_le hΓ hR hn f.2)

theorem straightenBCF_apply (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) (f : admissible (E := E) δ R₀) (R : ℝ) :
    straightenBCF hΓ hR hn f R = straightenOp Γ n R₀ f R := rfl

/-- The straightening map of the weighted ball into itself. -/
noncomputable def straightenMap (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) : admissible (E := E) δ R₀ → admissible (E := E) δ R₀ := fun f =>
  ⟨straightenBCF hΓ hR hn f, fun R => straightenOp_mem hΓ hR hn f.2 R⟩

/-- **The contraction**: the straightening map is a `½`-contraction. -/
theorem contractingWith_straightenMap (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) : ContractingWith (1 / 2) (straightenMap hΓ hR hn) := by
  refine ⟨by norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  have hd := dist_nonneg (x := f) (y := g)
  rw [Subtype.dist_eq, Subtype.dist_eq, show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun R => ?_
  simp only [straightenMap, straightenBCF_apply]
  obtain ⟨h1, h2⟩ := straightenOp_sub_bounds hΓ hR hn f.2 g.2 R
  have hC := hΓ.C_nonneg
  set m := max R R₀
  have hm : R₀ ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := hR.one_le.trans hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  -- `192 C m^{-1/2} ≤ ½`.
  have hk : 192 * C * m ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hR0 : 0 < R₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR.one_le) _
    have h1' : m ^ (-(1 / 2 : ℝ)) ≤ R₀ ^ (-(1 / 2 : ℝ)) :=
      rpow_neg_le_of_le (zero_lt_one.trans_le hR.one_le) hm (by norm_num)
    rw [Real.rpow_neg (zero_lt_one.trans_le hR.one_le).le] at h1'
    calc 192 * C * m ^ (-(1 / 2 : ℝ)) ≤ 192 * C * (R₀ ^ (1 / 2 : ℝ))⁻¹ := by gcongr
      _ = (192 * C) / R₀ ^ (1 / 2 : ℝ) := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hR0]
          linarith [hR.contr]
  have h32 : m ^ (-(3 / 2 : ℝ)) ≤ m ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Prod.fst_sub]
    calc _ ≤ 192 * C * m ^ (-(1 / 2 : ℝ)) * dist (f : ℝ →ᵇ (E × E)) g := h1
      _ ≤ 1 / 2 * dist (f : ℝ →ᵇ (E × E)) g := by gcongr
  · rw [Prod.snd_sub]
    calc _ ≤ 64 * C * m ^ (-(3 / 2 : ℝ)) * dist (f : ℝ →ᵇ (E × E)) g := h2
      _ ≤ 192 * C * m ^ (-(1 / 2 : ℝ)) * dist (f : ℝ →ᵇ (E × E)) g := by gcongr; linarith
      _ ≤ 1 / 2 * dist (f : ℝ →ᵇ (E × E)) g := by gcongr

/-- Existence and uniqueness of the fixed point of the straightening map in the weighted ball. -/
theorem exists_unique_straighten_fixed [CompleteSpace E] (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) :
    ∃ f ∈ admissible (E := E) δ R₀, (∀ R, f R = straightenOp Γ n R₀ f R) ∧
      ∀ g ∈ admissible (E := E) δ R₀, (∀ R, g R = straightenOp Γ n R₀ g R) → g = f := by
  have hδ : 0 ≤ δ := by linarith [hR.delta_ge, hΓ.C_nonneg]
  have : CompleteSpace (admissible (E := E) δ R₀) := (isClosed_admissible δ R₀).completeSpace_coe
  have : Nonempty (admissible (E := E) δ R₀) :=
    ⟨⟨0, zero_mem_admissible hδ (zero_lt_one.trans_le hR.one_le)⟩⟩
  have hK := contractingWith_straightenMap hΓ hR hn
  set x := ContractingWith.fixedPoint _ hK
  have hx : straightenMap hΓ hR hn x = x := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨x.1, x.2, fun R => ?_, fun g hg hgfix => ?_⟩
  · have := congrArg (fun y : admissible (E := E) δ R₀ => (y : ℝ →ᵇ (E × E)) R) hx
    simp only [straightenMap, straightenBCF_apply] at this
    exact this.symm
  · have hfix : Function.IsFixedPt (straightenMap hΓ hR hn) ⟨g, hg⟩ := by
      apply Subtype.ext
      ext1 R
      simp only [straightenMap, straightenBCF_apply]
      exact (hgfix R).symm
    exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hK hfix)

end OnBall

/-! ### The straightened geodesic -/

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {C ρ δ R₀ : ℝ} {n : E}

/-- The conclusions of the straightening theorem for `w` with velocity `v`: weighted bounds, the
pair form of eq. (35), `w' = v`, `v' = -Γ(R n + w)(n + v, n + v)`. -/
def IsStraightened (Γ : E → E →L[ℝ] E →L[ℝ] E) (n : E) (δ R₀ : ℝ) (w v : ℝ → E) : Prop :=
  (∀ R, R₀ ≤ R → ‖w R‖ ≤ δ * R ^ (-(1 / 2 : ℝ)) ∧ ‖v R‖ ≤ δ * R ^ (-(3 / 2 : ℝ))) ∧
  (∀ R, R₀ ≤ R → w R = -∫ s in Ioi R, (s - R) • Γ (s • n + w s) (n + v s) (n + v s)) ∧
  (∀ R, R₀ ≤ R → v R = ∫ s in Ioi R, Γ (s • n + w s) (n + v s) (n + v s)) ∧
  (∀ R, R₀ < R → HasDerivAt w (v R) R) ∧
  (∀ R, R₀ < R → HasDerivAt v (-Γ (R • n + w R) (n + v R) (n + v R)) R)

/-- **Outgoing geodesic straightening** (eq. (35)): for admissible radii there is a pair `(w, v)`
in the weighted ball with `w' = v`, solving eq. (35) literally (with `∂_s w`), `w ∈ C²` on
`(R₀, ∞)`, the geodesic equation `w'' + Γ(R n + w)(n + w', n + w') = 0` (so `Y(R) = R n + w(R)`
is a `γ`-geodesic), and the pair is the unique continuous solution of the integral system in the
weighted ball. -/
theorem geodesic_straightening (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) :
    ∃ w v : ℝ → E, IsStraightened Γ n δ R₀ w v ∧
      (∀ R, R₀ ≤ R → w R =
        -∫ s in Ioi R, (s - R) • Γ (s • n + w s) (n + deriv w s) (n + deriv w s)) ∧
      ContDiffOn ℝ 2 w (Ioi R₀) ∧
      (∀ R, R₀ < R →
        deriv (deriv w) R + Γ (R • n + w R) (n + deriv w R) (n + deriv w R) = 0) ∧
      ∀ w' v' : ℝ → E, ContinuousOn w' (Ici R₀) → ContinuousOn v' (Ici R₀) →
        (∀ R, R₀ ≤ R → ‖w' R‖ ≤ δ * R ^ (-(1 / 2 : ℝ)) ∧ ‖v' R‖ ≤ δ * R ^ (-(3 / 2 : ℝ))) →
        (∀ R, R₀ ≤ R → w' R = -∫ s in Ioi R, (s - R) • Γ (s • n + w' s) (n + v' s) (n + v' s)) →
        (∀ R, R₀ ≤ R → v' R = ∫ s in Ioi R, Γ (s • n + w' s) (n + v' s) (n + v' s)) →
        EqOn w' w (Ici R₀) ∧ EqOn v' v (Ici R₀) := by
  obtain ⟨f, hf, hfix, huniq⟩ := exists_unique_straighten_fixed hΓ hR hn
  set w : ℝ → E := fun R => (f R).1 with hw
  set v : ℝ → E := fun R => (f R).2 with hv
  have hR1 := hR.one_le
  have hδ : 0 ≤ δ := by linarith [hR.delta_ge, hΓ.C_nonneg]
  have hc := continuous_forcingC hΓ hR hn hf
  have hi := integrableOn_forcingC hΓ hR hn hf le_rfl
  have hi' := integrableOn_smul_forcingC hΓ hR hn hf le_rfl
  -- The forcing along `f` on `(R, ∞)`.
  have hFeq : ∀ R, R₀ ≤ R → EqOn (forcingC Γ n R₀ f)
      (fun s => Γ (s • n + w s) (n + v s) (n + v s)) (Ioi R) := by
    intro R hR' s hs
    rw [forcingC_eq (hR'.trans (le_of_lt hs))]
    rfl
  have hwInt : ∀ R, R₀ ≤ R → w R = -∫ s in Ioi R, (s - R) • forcingC Γ n R₀ f s := by
    intro R hR'
    have := congrArg Prod.fst (hfix R)
    simp only [straightenOp, max_eq_left hR'] at this
    exact this
  have hvInt : ∀ R, R₀ ≤ R → v R = ∫ s in Ioi R, forcingC Γ n R₀ f s := by
    intro R hR'
    have := congrArg Prod.snd (hfix R)
    simp only [straightenOp, max_eq_left hR'] at this
    exact this
  -- Derivatives.
  have hdw : ∀ R, R₀ < R → HasDerivAt w (v R) R := by
    intro R hR'
    have h := hasDerivAt_weighted_tail hc hi hi' hR'
    rw [← hvInt R hR'.le] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hR'] with R'' hR''
    exact hwInt R'' (le_of_lt hR'')
  have hdv : ∀ R, R₀ < R → HasDerivAt v (-Γ (R • n + w R) (n + v R) (n + v R)) R := by
    intro R hR'
    have h := hasDerivAt_tail_integral hc hi hR'
    rw [forcingC_eq hR'.le] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hR'] with R'' hR''
    exact hvInt R'' (le_of_lt hR'')
  have hderiv : ∀ s, R₀ < s → deriv w s = v s := fun s hs => (hdw s hs).deriv
  refine ⟨w, v, ⟨fun R hR' => admissible_apply hf hR', fun R hR' => ?_, fun R hR' => ?_,
    hdw, hdv⟩, fun R hR' => ?_, ?_, fun R hR' => ?_, ?_⟩
  · rw [hwInt R hR']
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [hFeq R hR' hs]
  · rw [hvInt R hR']
    exact setIntegral_congr_fun measurableSet_Ioi (hFeq R hR')
  · rw [hwInt R hR']
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [hFeq R hR' hs, hderiv s (lt_of_le_of_lt hR' hs)]
  · -- `w ∈ C²` on `(R₀, ∞)`.
    have hvC1 : ContDiffOn ℝ 1 v (Ioi R₀) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun R hR' => (hdv R hR').differentiableAt.differentiableWithinAt,
        fun h => absurd h (by decide), ?_⟩
      rw [contDiffOn_zero]
      have : ContinuousOn (fun R => -forcingC Γ n R₀ f R) (Ioi R₀) := hc.neg.continuousOn
      refine this.congr fun R hR' => ?_
      rw [(hdv R hR').deriv]
      simp only [forcingC_eq (le_of_lt hR')]
      rfl
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun R hR' => (hdw R hR').differentiableAt.differentiableWithinAt,
      fun h => absurd h (by decide), hvC1.congr fun R hR' => hderiv R hR'⟩
  · have hev : deriv w =ᶠ[𝓝 R] v := by
      filter_upwards [Ioi_mem_nhds hR'] with R'' hR''
      exact hderiv R'' hR''
    rw [hev.deriv_eq, (hdv R hR').deriv, hderiv R hR']
    exact neg_add_cancel _
  · -- Uniqueness.
    intro w' v' hw' hv' hb' hW' hV'
    have hmax : ∀ R, max R R₀ ∈ Ici R₀ := fun R => le_max_right R R₀
    have hcont : Continuous fun R : ℝ => (w' (max R R₀), v' (max R R₀)) :=
      (hw'.comp_continuous (continuous_id.max continuous_const) hmax).prodMk
        (hv'.comp_continuous (continuous_id.max continuous_const) hmax)
    have hbd : ∀ R : ℝ, ‖(w' (max R R₀), v' (max R R₀))‖ ≤ δ := by
      intro R
      have hm1 : 1 ≤ max R R₀ := hR1.trans (le_max_right _ _)
      obtain ⟨b1, b2⟩ := hb' _ (le_max_right R R₀)
      rw [Prod.norm_mk]
      refine max_le (b1.trans ?_) (b2.trans ?_)
      · exact mul_le_of_le_one_right hδ (rpow_neg_le_one' hm1 (by norm_num))
      · exact mul_le_of_le_one_right hδ (rpow_neg_le_one' hm1 (by norm_num))
    set g : ℝ →ᵇ (E × E) := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont δ hbd
    have hgR : ∀ R, g R = (w' (max R R₀), v' (max R R₀)) := fun R => rfl
    have hg : g ∈ admissible δ R₀ := by
      intro R
      rw [hgR]
      exact hb' _ (le_max_right R R₀)
    have hgF : ∀ m, R₀ ≤ m → EqOn (forcingC Γ n R₀ g)
        (fun s => Γ (s • n + w' s) (n + v' s) (n + v' s)) (Ioi m) := by
      intro m hm s hs
      have hs' : R₀ ≤ s := hm.trans (le_of_lt hs)
      rw [forcingC_eq hs']
      simp only [forcing, hgR, max_eq_left hs']
    have hgfix : ∀ R, g R = straightenOp Γ n R₀ g R := by
      intro R
      have hm : R₀ ≤ max R R₀ := le_max_right R R₀
      rw [hgR]
      simp only [straightenOp]
      rw [setIntegral_congr_fun measurableSet_Ioi (hgF _ hm),
        setIntegral_congr_fun measurableSet_Ioi (fun s hs => by
          simp only [hgF _ hm hs] : EqOn (fun s => (s - max R R₀) • forcingC Γ n R₀ g s)
            (fun s => (s - max R R₀) • Γ (s • n + w' s) (n + v' s) (n + v' s)) (Ioi (max R R₀))),
        ← hW' _ hm, ← hV' _ hm]
    have hgf := huniq g hg hgfix
    refine ⟨fun R hR' => ?_, fun R hR' => ?_⟩
    · have := congrArg (fun h : ℝ →ᵇ (E × E) => (h R).1) hgf
      simp only [hgR, max_eq_left (show R₀ ≤ R from hR')] at this
      exact this
    · have := congrArg (fun h : ℝ →ᵇ (E × E) => (h R).2) hgf
      simp only [hgR, max_eq_left (show R₀ ≤ R from hR')] at this
      exact this

end Geodesic

/-! ### Unit speed, the Gauss lemma and the radial gauge -/

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Γ` is the Levi-Civita connection of a symmetric metric field `γ`, differentiable on
`|y| ≥ ρ`, in the coordinate-free Koszul form
`γ(Γ(u, v), w) = ½ (∂_u γ(w, v) + ∂_v γ(w, u) - ∂_w γ(u, v))`, i.e. the first-kind Christoffel
symbols `Γ_{k,ij} = ½ (∂_i γ_{kj} + ∂_j γ_{ki} - ∂_k γ_{ij})`. -/
structure LeviCivita (γ : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (ρ : ℝ) :
    Prop where
  symm : ∀ y u v, γ y u v = γ y v u
  diff : ∀ y : E, ρ ≤ ‖y‖ → DifferentiableAt ℝ γ y
  koszul : ∀ y : E, ρ ≤ ‖y‖ → ∀ u v w, γ y (Γ y u v) w =
    (1 / 2) * (fderiv ℝ γ y u w v + fderiv ℝ γ y v w u - fderiv ℝ γ y w u v)

variable {γ : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {ρ : ℝ}

/-- The derivative of a symmetric metric field is symmetric in the last two slots. -/
theorem LeviCivita.fderiv_symm (hLC : LeviCivita γ Γ ρ) {y : E} (hy : ρ ≤ ‖y‖) (u v w : E) :
    fderiv ℝ γ y u v w = fderiv ℝ γ y u w v := by
  set e := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv
  have hflip : (fun y => e (γ y)) = γ := by
    funext y'
    ext a b
    simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.coe_flipₗᵢ, ContinuousLinearMap.flip_apply]
    exact hLC.symm y' b a
  have h1 : HasFDerivAt (fun y => e (γ y)) ((e : _ →L[ℝ] _).comp (fderiv ℝ γ y)) y :=
    e.hasFDerivAt.comp y (hLC.diff y hy).hasFDerivAt
  rw [hflip] at h1
  have h2 := h1.fderiv
  have key : fderiv ℝ γ y u w v = (fderiv ℝ γ y u).flip w v :=
    congrArg (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => L u w v) h2
  rw [ContinuousLinearMap.flip_apply] at key
  exact key.symm

/-- **Constant speed identity**: `∂_a γ(a, a) - 2 γ(Γ(a, a), a) = 0`. -/
theorem LeviCivita.speed_identity (hLC : LeviCivita γ Γ ρ) {y : E} (hy : ρ ≤ ‖y‖) (a : E) :
    fderiv ℝ γ y a a a + γ y (-Γ y a a) a + γ y a (-Γ y a a) = 0 := by
  have hk := hLC.koszul y hy a a a
  rw [hLC.symm y a (-Γ y a a)]
  simp only [map_neg, neg_apply]
  rw [hk]
  ring

/-- **First variation (Gauss lemma) identity**: along a geodesic family with mixed partials
`∂_R Q = ∂_τ P = T`, `∂_R γ(P, Q) = ½ ∂_τ γ(P, P)`. -/
theorem LeviCivita.gauss_identity (hLC : LeviCivita γ Γ ρ) {y : E} (hy : ρ ≤ ‖y‖) (P Q T : E) :
    fderiv ℝ γ y P P Q + γ y (-Γ y P P) Q + γ y P T =
      (1 / 2) * (fderiv ℝ γ y Q P P + 2 * γ y T P) := by
  have hk := hLC.koszul y hy P P Q
  have hs := hLC.fderiv_symm hy P Q P
  simp only [map_neg, neg_apply]
  rw [hk, hLC.symm y P T, hs]
  ring

omit [InnerProductSpace ℝ E] in
/-- A function on `(R₀, ∞)` with vanishing derivative and limit `L` at `+∞` equals `L`. -/
theorem eq_of_hasDerivAt_zero_of_tendsto {φ : ℝ → ℝ} {R₀ L : ℝ}
    (hd : ∀ R, R₀ < R → HasDerivAt φ 0 R) (hl : Tendsto φ atTop (𝓝 L)) :
    ∀ R, R₀ < R → φ R = L := by
  intro R hR
  have hconst : ∀ R', R₀ < R' → φ R' = φ R := fun R' hR' =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hR' hR
  have : Tendsto φ atTop (𝓝 (φ R)) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop R₀] with R' hR'
    exact (hconst R' hR').symm
  exact tendsto_nhds_unique this hl

/-- Pointwise metric decay `|γ(y)(u, v) - ⟨u, v⟩| ≤ 4 C_γ R^{-3/2} |u| |v|` on the ball
`|y - R n| ≤ R/2`. -/
theorem metric_sub_inner_le {Cγ : ℝ} (hCγ : 0 ≤ Cγ)
    (hγ : ∀ y : E, ρ ≤ ‖y‖ → ∀ u v : E,
      |γ y u v - inner ℝ u v| ≤ Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖)
    {n y : E} (hn : ‖n‖ = 1) {R : ℝ} (hR0 : 0 < R) (hRρ : 2 * ρ ≤ R)
    (hy : ‖y - R • n‖ ≤ R / 2) (u v : E) :
    |γ y u v - inner ℝ u v| ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖ := by
  have h1 : R / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le (R • n) (R • n - y)
    rw [sub_sub_cancel, norm_smul, hn, mul_one, Real.norm_of_nonneg hR0.le, norm_sub_rev] at this
    linarith
  have hc : Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) := by
    calc Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) ≤ Cγ * (R / 2) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_of_le (by positivity) h1 (by norm_num)) hCγ
      _ = Cγ * 2 ^ (3 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by rw [half_rpow_neg hR0]; ring
      _ ≤ Cγ * 4 * R ^ (-(3 / 2 : ℝ)) := by
          gcongr
          calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
      _ = 4 * Cγ * R ^ (-(3 / 2 : ℝ)) := by ring
  refine (hγ y (by linarith) u v).trans ?_
  have := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  calc Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖ = Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * (‖u‖ * ‖v‖) := by
        ring
    _ ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * (‖u‖ * ‖v‖) := by gcongr
    _ = 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖ := by ring

variable {C δ R₀ : ℝ} {n : E}

/-- **Exact unit speed**: along every straightened outgoing geodesic of the Levi-Civita
connection of an asymptotically flat metric (`γ - I = O(|y|^{-3/2})`), `γ(Y)(Y', Y') ≡ 1`. -/
theorem straightened_unit_speed (hΓ : ChristoffelDecay Γ C ρ) (hR : Radii C ρ δ R₀)
    (hn : ‖n‖ = 1) {Cγ : ℝ} (hCγ : 0 ≤ Cγ) (hLC : LeviCivita γ Γ ρ)
    (hγ : ∀ y : E, ρ ≤ ‖y‖ → ∀ u v : E,
      |γ y u v - inner ℝ u v| ≤ Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖)
    {w v : ℝ → E} (hS : IsStraightened Γ n δ R₀ w v) :
    ∀ R, R₀ < R → γ (R • n + w R) (n + v R) (n + v R) = 1 := by
  obtain ⟨hb, -, -, hdw, hdv⟩ := hS
  have hC := hΓ.C_nonneg
  -- Geometry along the ray.
  have hgeo : ∀ R, R₀ ≤ R → ‖R • n + w R - R • n‖ ≤ R / 2 ∧ ‖v R‖ ≤ 1 / 2 := by
    intro R hR'
    obtain ⟨g1, g2⟩ := ball_geometry (p := (w R, v R)) hR hC hR' (hb R hR').1 (hb R hR').2
    rw [add_sub_cancel_left]
    exact ⟨g1, g2⟩
  refine eq_of_hasDerivAt_zero_of_tendsto (fun R hR' => ?_) ?_
  · -- The derivative of the speed vanishes.
    have hY : HasDerivAt (fun R => R • n + w R) (n + v R) R := by
      have := ((hasDerivAt_id R).smul_const n).fun_add (hdw R hR')
      rwa [one_smul] at this
    have hρ := (norm_ge_of_mem_ball hR hn hR'.le (hgeo R hR'.le).1).2
    have hγY : HasDerivAt (fun R => γ (R • n + w R)) (fderiv ℝ γ (R • n + w R) (n + v R)) R :=
      (hLC.diff _ hρ).hasFDerivAt.comp_hasDerivAt R hY
    have hA : HasDerivAt (fun R => n + v R) (-Γ (R • n + w R) (n + v R) (n + v R)) R := by
      have := (hdv R hR').const_add n
      exact this
    have h := (hγY.clm_apply hA).clm_apply hA
    rw [add_apply, hLC.speed_identity hρ] at h
    exact h
  · -- The limit at infinity is `|n|² = 1`.
    have hδ : 0 ≤ δ := by linarith [hR.delta_ge]
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun R =>
      (9 * Cγ + 3 * δ) * R ^ (-(3 / 2 : ℝ))) ?_ ?_)
    · filter_upwards [eventually_gt_atTop R₀] with R hR'
      have hR0 : 0 < R := zero_lt_one.trans_le (hR.one_le.trans hR'.le)
      obtain ⟨g1, g2⟩ := hgeo R hR'.le
      have hvR := (hb R hR'.le).2
      have hm := metric_sub_inner_le hCγ hγ hn hR0 (by linarith [hR.rho_le]) g1
      set a := n + v R
      have ha : ‖a‖ ≤ 3 / 2 := by
        calc ‖a‖ ≤ ‖n‖ + ‖v R‖ := norm_add_le _ _
          _ ≤ 3 / 2 := by rw [hn]; linarith
      have hinner : inner ℝ a a - 1 = 2 * inner ℝ n (v R) + inner ℝ (v R) (v R) := by
        rw [show a = n + v R from rfl, real_inner_add_add_self, real_inner_self_eq_norm_sq n, hn]
        ring
      have hsplit : γ (R • n + w R) a a - 1 =
          (γ (R • n + w R) a a - inner ℝ a a) + (inner ℝ a a - 1) := by ring
      have hw0 : 0 ≤ R ^ (-(3 / 2 : ℝ)) := by positivity
      rw [Real.norm_eq_abs, hsplit]
      have t1 : |γ (R • n + w R) a a - inner ℝ a a| ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * (3 / 2) *
          (3 / 2) := (hm a a).trans (by gcongr)
      have t2 : |inner ℝ a a - 1| ≤ 3 * ‖v R‖ := by
        rw [hinner]
        have h1 := abs_real_inner_le_norm n (v R)
        have h2 := abs_real_inner_le_norm (v R) (v R)
        rw [hn, one_mul] at h1
        calc |2 * inner ℝ n (v R) + inner ℝ (v R) (v R)|
            ≤ 2 * |inner ℝ n (v R)| + |inner ℝ (v R) (v R)| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_two]
          _ ≤ 2 * ‖v R‖ + ‖v R‖ * ‖v R‖ := by gcongr
          _ ≤ 3 * ‖v R‖ := by nlinarith [norm_nonneg (v R)]
      calc |γ (R • n + w R) a a - inner ℝ a a + (inner ℝ a a - 1)|
          ≤ |γ (R • n + w R) a a - inner ℝ a a| + |inner ℝ a a - 1| := abs_add_le _ _
        _ ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * (3 / 2) * (3 / 2) + 3 * (δ * R ^ (-(3 / 2 : ℝ))) := by
            gcongr
            exact t2.trans (by gcongr)
        _ ≤ (9 * Cγ + 3 * δ) * R ^ (-(3 / 2 : ℝ)) := by nlinarith
    · have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul
        (9 * Cγ + 3 * δ)
      simpa using this

/-- **The speed variation vanishes**: if every member of a family `τ ↦ (Y(τ), P(τ))` has unit
speed `γ(Y)(P, P) = 1`, then `∂_Q γ(P, P) + 2 γ(∂_τ P, P) = 0` at `τ₀`. -/
theorem speed_variation_eq_zero (hLC : LeviCivita γ Γ ρ) {Y P : ℝ → E} {τ₀ : ℝ} {Qv Tv : E}
    (hρ : ρ ≤ ‖Y τ₀‖) (hY : HasDerivAt Y Qv τ₀) (hP : HasDerivAt P Tv τ₀)
    (hunit : ∀ᶠ τ in 𝓝 τ₀, γ (Y τ) (P τ) (P τ) = 1) :
    fderiv ℝ γ (Y τ₀) Qv (P τ₀) (P τ₀) + 2 * γ (Y τ₀) Tv (P τ₀) = 0 := by
  have hγY : HasDerivAt (fun τ => γ (Y τ)) (fderiv ℝ γ (Y τ₀) Qv) τ₀ :=
    (hLC.diff _ hρ).hasFDerivAt.comp_hasDerivAt τ₀ hY
  have h := (hγY.clm_apply hP).clm_apply hP
  have h0 : HasDerivAt (fun τ => γ (Y τ) (P τ) (P τ)) 0 τ₀ :=
    (hasDerivAt_const τ₀ (1 : ℝ)).congr_of_eventuallyEq hunit
  have := h.unique h0
  rw [add_apply, hLC.symm (Y τ₀) (P τ₀) Tv] at this
  linarith

/-- **Gauss lemma** (orthogonality): along a geodesic `R ↦ Y(R)` with velocity `P`, a variation
field `Q` with `∂_R Q = T = ∂_τ P` whose speed variation vanishes satisfies
`∂_R γ(P, Q) = ½ ∂_τ γ(P, P) = 0`; since `γ(P, Q) → 0` at infinity, `γ(P, Q) ≡ 0`. -/
theorem gauss_orthogonality (hLC : LeviCivita γ Γ ρ) {R₀ : ℝ} {Y P Q T : ℝ → E}
    (hρ : ∀ R, R₀ < R → ρ ≤ ‖Y R‖)
    (hY : ∀ R, R₀ < R → HasDerivAt Y (P R) R)
    (hP : ∀ R, R₀ < R → HasDerivAt P (-Γ (Y R) (P R) (P R)) R)
    (hQ : ∀ R, R₀ < R → HasDerivAt Q (T R) R)
    (hspeed : ∀ R, R₀ < R → fderiv ℝ γ (Y R) (Q R) (P R) (P R) + 2 * γ (Y R) (T R) (P R) = 0)
    (hlim : Tendsto (fun R => γ (Y R) (P R) (Q R)) atTop (𝓝 0)) :
    ∀ R, R₀ < R → γ (Y R) (P R) (Q R) = 0 := by
  refine eq_of_hasDerivAt_zero_of_tendsto (fun R hR => ?_) hlim
  have hγY : HasDerivAt (fun R => γ (Y R)) (fderiv ℝ γ (Y R) (P R)) R :=
    (hLC.diff _ (hρ R hR)).hasFDerivAt.comp_hasDerivAt R (hY R hR)
  have h := (hγY.clm_apply (hP R hR)).clm_apply (hQ R hR)
  rw [add_apply, hLC.gauss_identity (hρ R hR), hspeed R hR, mul_zero] at h
  exact h

/-- The Gauss pairing decays: with `|Y - R n| ≤ R/2`, `|P - n| ≤ K R^{-3/2}`,
`|Q - R t| ≤ K R^{-1/2}` and `⟨n, t⟩ = 0`, `γ(Y)(P, Q) = O(R^{-1/2}) → 0`. -/
theorem tendsto_gauss_pairing {Cγ : ℝ} (hCγ : 0 ≤ Cγ)
    (hγ : ∀ y : E, ρ ≤ ‖y‖ → ∀ u v : E,
      |γ y u v - inner ℝ u v| ≤ Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖)
    (hn : ‖n‖ = 1) {t : E} (hnt : inner ℝ n t = 0) {K : ℝ} (hK : 0 ≤ K) {Y P Q : ℝ → E}
    (hY : ∀ᶠ R in atTop, ‖Y R - R • n‖ ≤ R / 2)
    (hP : ∀ᶠ R in atTop, ‖P R - n‖ ≤ K * R ^ (-(3 / 2 : ℝ)))
    (hQ : ∀ᶠ R in atTop, ‖Q R - R • t‖ ≤ K * R ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun R => γ (Y R) (P R) (Q R)) atTop (𝓝 0) := by
  set M := (3 + ‖t‖) * K + 8 * Cγ * (‖t‖ + K)
  refine squeeze_zero_norm' (a := fun R => M * R ^ (-(1 / 2 : ℝ))) ?_ ?_
  · filter_upwards [hY, hP, hQ, eventually_ge_atTop (max 1 (max (2 * ρ) (K ^ 2)))] with
      R hY' hP' hQ' hR'
    simp only [max_le_iff] at hR'
    obtain ⟨hR1, hRρ, hRK⟩ := hR'
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    set p := P R - n
    set q := Q R - R • t
    have hPe : P R = n + p := by simp [p]
    have hQe : Q R = R • t + q := by simp [q]
    -- weights
    have w12 : R * R ^ (-(3 / 2 : ℝ)) = R ^ (-(1 / 2 : ℝ)) := by
      rw [mul_rpow_neg hR0, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    have w32 : R ^ (-(3 / 2 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have wpos : 0 ≤ R ^ (-(1 / 2 : ℝ)) := by positivity
    have w1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 := rpow_neg_le_one' hR1 (by norm_num)
    have hp1 : ‖p‖ ≤ 1 := by
      have hK1 : K * R ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        have : K ≤ R ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hRK
        calc K * R ^ (-(3 / 2 : ℝ)) ≤ R ^ (1 / 2 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by gcongr
          _ = R ^ (-1 : ℝ) := by rw [← Real.rpow_add hR0]; norm_num
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
      exact hP'.trans hK1
    have hq : ‖q‖ ≤ K * R ^ (-(1 / 2 : ℝ)) := hQ'
    have hm := metric_sub_inner_le hCγ hγ hn hR0 (by linarith) hY' (P R) (Q R)
    have hPn : ‖P R‖ ≤ 1 + 1 := by rw [hPe]; exact (norm_add_le _ _).trans (by rw [hn]; linarith)
    have hQn : ‖Q R‖ ≤ R * (‖t‖ + K) := by
      rw [hQe]
      calc ‖R • t + q‖ ≤ ‖R • t‖ + ‖q‖ := norm_add_le _ _
        _ ≤ R * ‖t‖ + K * 1 := by
            rw [norm_smul, Real.norm_of_nonneg hR0.le]; gcongr; exact hq.trans (by gcongr)
        _ ≤ R * (‖t‖ + K) := by nlinarith [norm_nonneg t]
    -- inner product part
    have hinner : inner ℝ (P R) (Q R) =
        R * inner ℝ n t + inner ℝ n q + R * inner ℝ p t + inner ℝ p q := by
      rw [hPe, hQe]
      simp only [inner_add_left, inner_add_right, real_inner_smul_right]
      ring
    rw [hnt, mul_zero, zero_add] at hinner
    have hi1 : |inner ℝ n q| ≤ K * R ^ (-(1 / 2 : ℝ)) := by
      refine (abs_real_inner_le_norm n q).trans ?_; rw [hn, one_mul]; exact hq
    have hi2 : |R * inner ℝ p t| ≤ ‖t‖ * K * R ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hR0]
      calc R * |inner ℝ p t| ≤ R * (‖p‖ * ‖t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p t) hR0.le
        _ ≤ R * (K * R ^ (-(3 / 2 : ℝ)) * ‖t‖) := by gcongr
        _ = ‖t‖ * K * (R * R ^ (-(3 / 2 : ℝ))) := by ring
        _ = ‖t‖ * K * R ^ (-(1 / 2 : ℝ)) := by rw [w12]
    have hi3 : |inner ℝ p q| ≤ K * R ^ (-(1 / 2 : ℝ)) := by
      refine (abs_real_inner_le_norm p q).trans ?_
      calc ‖p‖ * ‖q‖ ≤ 1 * (K * R ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = _ := one_mul _
    have hg : |γ (Y R) (P R) (Q R) - inner ℝ (P R) (Q R)| ≤
        8 * Cγ * (‖t‖ + K) * R ^ (-(1 / 2 : ℝ)) := by
      calc |γ (Y R) (P R) (Q R) - inner ℝ (P R) (Q R)| ≤
            4 * Cγ * R ^ (-(3 / 2 : ℝ)) * ‖P R‖ * ‖Q R‖ := hm
        _ ≤ 4 * Cγ * R ^ (-(3 / 2 : ℝ)) * (1 + 1) * (R * (‖t‖ + K)) := by gcongr
        _ = 8 * Cγ * (‖t‖ + K) * (R * R ^ (-(3 / 2 : ℝ))) := by ring
        _ = 8 * Cγ * (‖t‖ + K) * R ^ (-(1 / 2 : ℝ)) := by rw [w12]
    rw [Real.norm_eq_abs]
    have hsplit : γ (Y R) (P R) (Q R) = (γ (Y R) (P R) (Q R) - inner ℝ (P R) (Q R)) +
        (inner ℝ n q + R * inner ℝ p t + inner ℝ p q) := by rw [← hinner]; ring
    rw [hsplit]
    calc |γ (Y R) (P R) (Q R) - inner ℝ (P R) (Q R) + (inner ℝ n q + R * inner ℝ p t +
          inner ℝ p q)|
        ≤ |γ (Y R) (P R) (Q R) - inner ℝ (P R) (Q R)| + (|inner ℝ n q| + |R * inner ℝ p t| +
          |inner ℝ p q|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 8 * Cγ * (‖t‖ + K) * R ^ (-(1 / 2 : ℝ)) + (K * R ^ (-(1 / 2 : ℝ)) +
          ‖t‖ * K * R ^ (-(1 / 2 : ℝ)) + K * R ^ (-(1 / 2 : ℝ))) := by gcongr
      _ ≤ M * R ^ (-(1 / 2 : ℝ)) := by
          have : 0 ≤ K * R ^ (-(1 / 2 : ℝ)) := by positivity
          simp only [M]; nlinarith
  · have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul M
    simpa using this

/-- **Radial gauge of the pull-back** (algebra): if a linear map `A` (the Jacobian of the
straightening chart at `y = R n`) sends `n` to a unit `γ`-vector `γ(A n, A n) = 1` that is
`γ`-orthogonal to `A t` for every `t ⊥ n`, then the pulled-back metric `γ̃ = Aᵀ γ A` satisfies
`γ̃ n = n`, i.e. `γ̃(n, z) = ⟨n, z⟩` for all `z`. -/
theorem pulledBackMetric_radial_gauge {γy : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E} (hn : ‖n‖ = 1)
    (h1 : γy (A n) (A n) = 1) (h2 : ∀ t, inner ℝ n t = 0 → γy (A n) (A t) = 0) (z : E) :
    γy.bilinearComp A A n z = inner ℝ n z := by
  rw [ContinuousLinearMap.bilinearComp_apply]
  have hz : z = inner ℝ n z • n + (z - inner ℝ n z • n) := by abel
  have hperp : inner ℝ n (z - inner ℝ n z • n) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  rw [hz, map_add, map_smul, map_add, ContinuousLinearMap.map_smul, smul_eq_mul, h1,
    h2 _ hperp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hperp]
  ring

end Metric

/-! ### Non-vacuity: the conformally flat witness `γ = (1 + c |y|⁻²) I` -/

section Witness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product as a continuous bilinear map. -/
noncomputable def innerR : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem innerR_apply (y u : E) : innerR y u = inner ℝ y u := rfl

/-- The trilinear map `B(y)(u, v) = ⟨y, u⟩ v + ⟨y, v⟩ u - ⟨u, v⟩ y`. -/
noncomputable def confB : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E)).flip (ContinuousLinearMap.id ℝ E)).comp
      innerR +
    (ContinuousLinearMap.smulRightL ℝ E E).comp innerR -
    ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] E)).flip innerR).comp
      (ContinuousLinearMap.smulRightL ℝ E E).flip

@[simp] theorem confB_apply (y u v : E) :
    confB y u v = inner ℝ y u • v + inner ℝ y v • u - inner ℝ u v • y := by
  simp [confB]

theorem norm_confB_apply_le (y u v : E) : ‖confB y u v‖ ≤ 3 * ‖y‖ * ‖u‖ * ‖v‖ := by
  rw [confB_apply]
  have h1 := abs_real_inner_le_norm y u
  have h2 := abs_real_inner_le_norm y v
  have h3 := abs_real_inner_le_norm u v
  calc ‖inner ℝ y u • v + inner ℝ y v • u - inner ℝ u v • y‖
      ≤ ‖inner ℝ y u • v‖ + ‖inner ℝ y v • u‖ + ‖inner ℝ u v • y‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |inner ℝ y u| * ‖v‖ + |inner ℝ y v| * ‖u‖ + |inner ℝ u v| * ‖y‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y‖ * ‖u‖ * ‖v‖ + ‖y‖ * ‖v‖ * ‖u‖ + ‖u‖ * ‖v‖ * ‖y‖ := by gcongr
    _ = 3 * ‖y‖ * ‖u‖ * ‖v‖ := by ring

theorem norm_confB_y_le (y : E) : ‖confB y‖ ≤ 3 * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  exact norm_confB_apply_le y u v

theorem norm_confB_le : ‖(confB : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_confB_y_le

/-- The scalar `ψ(s) = -c / (s² + c s)`, so that `Γ(y) = ψ(|y|²) B(y)`. -/
noncomputable def psiC (c s : ℝ) : ℝ := -c / (s ^ 2 + c * s)

/-- `ψ'(s) = c (2s + c) / (s² + c s)²`. -/
noncomputable def dpsiC (c s : ℝ) : ℝ := c * (2 * s + c) / (s ^ 2 + c * s) ^ 2

theorem hasDerivAt_psiC {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    HasDerivAt (psiC c) (dpsiC c s) s := by
  have hne : s ^ 2 + c * s ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c * x) (2 * s + c) s := by
    have := (hasDerivAt_pow 2 s).fun_add ((hasDerivAt_id s).const_mul c)
    simpa using this
  have h2 := (h1.fun_inv hne).const_mul (-c)
  have e : psiC c = fun x => -c * (x ^ 2 + c * x)⁻¹ := by
    funext x; simp only [psiC, div_eq_mul_inv]
  rw [e]
  refine h2.congr_deriv ?_
  simp only [dpsiC]
  field_simp

/-- The Christoffel field `Γ(y) = ψ(|y|²) B(y)` of `γ = (1 + c |y|⁻²) I`. -/
noncomputable def confGamma (c : ℝ) (y : E) : E →L[ℝ] E →L[ℝ] E :=
  psiC c (‖y‖ ^ 2) • confB y

/-- The metric `γ = (1 + c |y|⁻²) ⟨·, ·⟩`. -/
noncomputable def confMetric (c : ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (1 + c / ‖y‖ ^ 2) • innerR

theorem confMetric_apply (c : ℝ) (y u v : E) :
    confMetric c y u v = (1 + c / ‖y‖ ^ 2) * inner ℝ u v := by
  simp [confMetric]

theorem confGamma_apply (c : ℝ) (y u v : E) :
    confGamma c y u v = psiC c (‖y‖ ^ 2) • (inner ℝ y u • v + inner ℝ y v • u - inner ℝ u v • y) := by
  simp [confGamma]

theorem hasFDerivAt_confGamma {c : ℝ} (hc : 0 ≤ c) {y : E} (hy : y ≠ 0) :
    HasFDerivAt (confGamma c) (psiC c (‖y‖ ^ 2) • confB +
      (dpsiC c (‖y‖ ^ 2) • (2 • innerSL ℝ y)).smulRight (confB y)) y := by
  have hs : 0 < ‖y‖ ^ 2 := by positivity
  have hφ := (hasDerivAt_psiC hc hs).comp_hasFDerivAt (f := fun y : E => ‖y‖ ^ 2) y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  exact hφ.smul ((confB (E := E)).hasFDerivAt (x := y))

/-- Bounds `|ψ(s)| ≤ c/s²` and `|ψ'(s)| ≤ 2c/s³`. -/
theorem abs_psiC_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) : |psiC c s| ≤ c / s ^ 2 := by
  rw [psiC, abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)

theorem abs_dpsiC_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) : |dpsiC c s| ≤ 2 * c / s ^ 3 := by
  rw [dpsiC, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (s ^ 2 + c * s) ^ 2 = s ^ 2 * (s + c) ^ 2 := by ring
  rw [h1]
  have : c * (2 * s + c) * s ^ 3 ≤ 2 * c * (s ^ 2 * (s + c) ^ 2) := by
    have hsc : 0 ≤ s + c := by linarith
    have : (2 * s + c) * s ≤ 2 * (s + c) ^ 2 := by nlinarith
    calc c * (2 * s + c) * s ^ 3 = c * s ^ 2 * ((2 * s + c) * s) := by ring
      _ ≤ c * s ^ 2 * (2 * (s + c) ^ 2) := by gcongr
      _ = 2 * c * (s ^ 2 * (s + c) ^ 2) := by ring
  linarith

/-- `|y|^{-k} ≤ |y|^{-a}` for `|y| ≥ 1` and `a ≤ k` (natural `k`). -/
theorem inv_pow_le_rpow {r : ℝ} (hr : 1 ≤ r) {k : ℕ} {a : ℝ} (ha : a ≤ k) :
    (r ^ k)⁻¹ ≤ r ^ (-a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- The witness Christoffel field decays: `ChristoffelDecay Γ (15 c) 1`. -/
theorem confGamma_decay {c : ℝ} (hc : 0 ≤ c) :
    ChristoffelDecay (confGamma (E := E) c) (15 * c) 1 := by
  refine ⟨by positivity, one_pos, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact (hasFDerivAt_confGamma hc (norm_pos_iff.1 (one_pos.trans_le hy))).differentiableAt
  · have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
    have hs : 0 < ‖y‖ ^ 2 := by positivity
    calc ‖confGamma c y‖ = |psiC c (‖y‖ ^ 2)| * ‖confB y‖ := by
          rw [confGamma, norm_smul, Real.norm_eq_abs]
      _ ≤ c / (‖y‖ ^ 2) ^ 2 * (3 * ‖y‖) :=
          mul_le_mul (abs_psiC_le hc hs) (norm_confB_y_le y) (norm_nonneg _) (by positivity)
      _ = 3 * c * (‖y‖ ^ 3)⁻¹ := by field_simp
      _ ≤ 3 * c * ‖y‖ ^ (-(5 / 2 : ℝ)) := by
          gcongr; exact inv_pow_le_rpow hy (by norm_num)
      _ ≤ 15 * c * ‖y‖ ^ (-(5 / 2 : ℝ)) := by
          have : 0 ≤ c * ‖y‖ ^ (-(5 / 2 : ℝ)) := by positivity
          nlinarith
  · have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
    have hs : 0 < ‖y‖ ^ 2 := by positivity
    rw [(hasFDerivAt_confGamma hc (norm_pos_iff.1 hy0)).fderiv]
    have hd : ‖dpsiC c (‖y‖ ^ 2) • (2 • innerSL ℝ y)‖ ≤ |dpsiC c (‖y‖ ^ 2)| * (2 * ‖y‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      refine norm_nsmul_le.trans ?_
      rw [innerSL_apply_norm]
      norm_num
    calc ‖psiC c (‖y‖ ^ 2) • confB + (dpsiC c (‖y‖ ^ 2) • (2 • innerSL ℝ y)).smulRight (confB y)‖
        ≤ ‖psiC c (‖y‖ ^ 2) • (confB : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)‖ +
          ‖(dpsiC c (‖y‖ ^ 2) • (2 • innerSL ℝ y)).smulRight (confB y)‖ := norm_add_le _ _
      _ ≤ |psiC c (‖y‖ ^ 2)| * ‖(confB : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)‖ +
          |dpsiC c (‖y‖ ^ 2)| * (2 * ‖y‖) * ‖confB y‖ := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
          gcongr
      _ ≤ c / (‖y‖ ^ 2) ^ 2 * 3 + 2 * c / (‖y‖ ^ 2) ^ 3 * (2 * ‖y‖) * (3 * ‖y‖) := by
          gcongr
          · exact abs_psiC_le hc hs
          · exact norm_confB_le
          · exact abs_dpsiC_le hc hs
          · exact norm_confB_y_le y
      _ = 15 * c * (‖y‖ ^ 4)⁻¹ := by field_simp; ring
      _ ≤ 15 * c * ‖y‖ ^ (-(7 / 2 : ℝ)) := by
          gcongr; exact inv_pow_le_rpow hy (by norm_num)

theorem hasFDerivAt_confMetric {c : ℝ} {y : E} (hy : y ≠ 0) :
    HasFDerivAt (confMetric c)
      (((-c / (‖y‖ ^ 2) ^ 2) • (2 • innerSL ℝ y)).smulRight innerR) y := by
  have hs : ‖y‖ ^ 2 ≠ 0 := by positivity
  have hk : HasDerivAt (fun s : ℝ => 1 + c / s) (-c / (‖y‖ ^ 2) ^ 2) (‖y‖ ^ 2) := by
    have h := (hasDerivAt_const (‖y‖ ^ 2) (1 : ℝ)).fun_add ((hasDerivAt_inv hs).const_mul c)
    have e : (fun s : ℝ => 1 + c / s) = fun s => 1 + c * s⁻¹ := by
      funext s; rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    field_simp
    ring
  exact (hk.comp_hasFDerivAt (f := fun y : E => ‖y‖ ^ 2) y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt).smul_const innerR

theorem fderiv_confMetric_apply {c : ℝ} {y : E} (hy : y ≠ 0) (u w v : E) :
    fderiv ℝ (confMetric c) y u w v = -c / (‖y‖ ^ 2) ^ 2 * (2 * inner ℝ y u) * inner ℝ w v := by
  rw [(hasFDerivAt_confMetric (c := c) hy).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerR_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]

/-- The witness metric is Levi-Civita for `Γ`. -/
theorem confMetric_leviCivita {c : ℝ} (hc : 0 ≤ c) :
    LeviCivita (confMetric (E := E) c) (confGamma c) 1 := by
  refine ⟨fun y u v => ?_, fun y hy => ?_, fun y hy u v w => ?_⟩
  · simp only [confMetric_apply]
    rw [real_inner_comm]
  · exact (hasFDerivAt_confMetric (c := c)
      (norm_pos_iff.1 (one_pos.trans_le hy))).differentiableAt
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hy)
    have hs : 0 < ‖y‖ ^ 2 := by positivity
    rw [fderiv_confMetric_apply hy0, fderiv_confMetric_apply hy0, fderiv_confMetric_apply hy0,
      confMetric_apply, confGamma_apply]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_left]
    have hpsi : (1 + c / ‖y‖ ^ 2) * psiC c (‖y‖ ^ 2) = -c / (‖y‖ ^ 2) ^ 2 := by
      rw [psiC]; field_simp
    rw [show ∀ X : ℝ, (1 + c / ‖y‖ ^ 2) * (psiC c (‖y‖ ^ 2) * X) =
      ((1 + c / ‖y‖ ^ 2) * psiC c (‖y‖ ^ 2)) * X from fun X => by ring, hpsi,
      real_inner_comm w v, real_inner_comm w u]
    ring

/-- The witness metric is asymptotically flat: `|γ(u, v) - ⟨u, v⟩| ≤ c |y|^{-3/2} |u| |v|`. -/
theorem confMetric_decay {c : ℝ} (hc : 0 ≤ c) (y : E) (hy : 1 ≤ ‖y‖) (u v : E) :
    |confMetric c y u v - inner ℝ u v| ≤ c * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖ := by
  have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
  rw [confMetric_apply, show (1 + c / ‖y‖ ^ 2) * inner ℝ u v - inner ℝ u v =
    c / ‖y‖ ^ 2 * inner ℝ u v by ring, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := abs_real_inner_le_norm u v
  have h2 : c / ‖y‖ ^ 2 ≤ c * ‖y‖ ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv]; gcongr; exact inv_pow_le_rpow hy (by norm_num)
  calc c / ‖y‖ ^ 2 * |inner ℝ u v| ≤ c * ‖y‖ ^ (-(3 / 2 : ℝ)) * (‖u‖ * ‖v‖) := by gcongr
    _ = _ := by ring

/-- The witness connection is not flat: `Γ(y)(y, y) = ψ(|y|²) |y|² y ≠ 0`. -/
theorem confGamma_ne_zero {c : ℝ} (hc : 0 < c) {y : E} (hy : y ≠ 0) :
    confGamma c y y y ≠ 0 := by
  have hs : 0 < ‖y‖ ^ 2 := by positivity
  rw [confGamma_apply, real_inner_self_eq_norm_sq]
  have hψ : psiC c (‖y‖ ^ 2) ≠ 0 := by
    rw [psiC]; exact div_ne_zero (neg_ne_zero.2 hc.ne') (by positivity)
  rw [show ‖y‖ ^ 2 • y + ‖y‖ ^ 2 • y - ‖y‖ ^ 2 • y = ‖y‖ ^ 2 • y by abel]
  exact smul_ne_zero hψ (smul_ne_zero hs.ne' hy)

/-- **Non-vacuity of the straightening theorem** (`straightening_schwarzschild_witness`): for the
non-flat asymptotically flat metric `γ = (1 + |y|⁻²) I` on any real inner product space, with
Christoffel field `Γ ≠ 0`, every unit direction `n` and every radius beyond the explicit threshold
admit a straightened outgoing geodesic `Y(R) = R n + w(R)` of exact unit speed. -/
theorem straightening_schwarzschild_witness [CompleteSpace E] :
    ChristoffelDecay (confGamma (E := E) 1) 15 1 ∧ LeviCivita (confMetric (E := E) 1)
      (confGamma 1) 1 ∧
    (∀ y : E, 1 ≤ ‖y‖ → ∀ u v : E,
      |confMetric 1 y u v - inner ℝ u v| ≤ 1 * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖) ∧
    (∀ y : E, y ≠ 0 → confGamma 1 y y y ≠ 0) ∧
    ∀ n : E, ‖n‖ = 1 → ∀ R₀ : ℝ, max (max 1 (2 * 1)) (max (128 * 15) ((384 * 15) ^ 2)) ≤ R₀ →
      ∃ w v : ℝ → E, IsStraightened (confGamma 1) n (64 * 15) R₀ w v ∧
        ContDiffOn ℝ 2 w (Ioi R₀) ∧
        (∀ R, R₀ < R → deriv (deriv w) R +
          confGamma 1 (R • n + w R) (n + deriv w R) (n + deriv w R) = 0) ∧
        ∀ R, R₀ < R → confMetric 1 (R • n + w R) (n + v R) (n + v R) = 1 := by
  have hΓ : ChristoffelDecay (confGamma (E := E) 1) 15 1 := by
    simpa using confGamma_decay (E := E) (c := 1) zero_le_one
  have hLC := confMetric_leviCivita (E := E) (c := 1) zero_le_one
  refine ⟨hΓ, hLC, fun y hy u v => confMetric_decay zero_le_one y hy u v,
    fun y hy => confGamma_ne_zero one_pos hy, fun n hn R₀ hR₀ => ?_⟩
  have hR := radii_of_threshold (C := 15) (ρ := 1) hR₀
  obtain ⟨w, v, hS, -, hC2, hgeo, -⟩ := geodesic_straightening hΓ hR hn
  exact ⟨w, v, hS, hC2, hgeo, straightened_unit_speed hΓ hR hn zero_le_one hLC
    (fun y hy u v => confMetric_decay zero_le_one y hy u v) hS⟩

end Witness

end StationaryEnds.Completion
