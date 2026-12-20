module

public import Mathlib

/-!
# Exterior rigidity: escaping flows, radial Gronwall uniqueness and Killing algebra

One-dimensional and finite-dimensional rigidity arguments of Section 6 of `Stationary-Ends.tex`
(Lemma `lem:Killing` and the chart identification of the companion note, lines 348–366).

* **Escaping flows** (`escaping_flow`, `escaping_invariant`). If a vector field `b` stays within
  `‖c‖/2` of a nonzero constant translation `c` outside the ball of radius `R₀`, then every
  trajectory of `±b` (sign chosen by `⟪γ 0, c⟫`) starting outside `6 R₀` stays outside `2 R₀`
  (indeed `2 ‖γ t‖² ≥ ‖γ 0‖²`) and escapes to infinity at linear rate; any scalar invariant along it
  equals its limit at infinity. This rules out a nonzero asymptotic spatial translation among the
  Killing fields of a nonflat end.
* **Integration from infinity** (`norm_le_of_deriv_decay`) and the **radial Gronwall uniqueness**
  (`radial_gronwall_uniqueness`): a ray difference with `a = O(R⁻¹)`, `a' = O(R⁻²)` and
  `‖a''‖ ≤ C (R⁻⁴ ‖a‖ + R⁻³ ‖a'‖)` vanishes identically for `R ≥ T` once `T² > C`, by the
  contraction `N_T ≤ (2C/3) T⁻² N_T` of `N_T = sup_{R ≥ T} (R ‖a‖ + R² ‖a'‖)`.
* **Killing algebra.** Backwards supremum contraction (`sup_contraction_eventually_zero`);
  a Lorentz-skew `4 × 4` matrix annihilating every spatial vector `(0, y)` vanishes
  (`lorentz_skew_eq_zero`); Lorentz-skew matrices fixing `e₀` are purely spatial rotations
  (`lorentz_skew_boost_free`); a bounded field `A (0, y) + O(‖y‖^{1-β})` has `A (0, y) = 0`
  (`linear_part_vanishes_of_bounded`, `lorentz_generator_eq_zero_of_bounded`); and a field
  `c₀ e₀ + (0, Ω y + c) + O(R^{1-β})` that is timelike for an `η + O(R^{-β})` metric on a full tail
  has no rotation part (`timelike_rotation_eq_zero`).
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set

/-! ### Escaping flows -/

section EscapingFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Orthogonal decomposition along a unit vector: `‖v‖² = ⟪u, v⟫² + ‖v - ⟪u, v⟫ u‖²`. -/
theorem norm_sq_eq_inner_sq_add {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ‖v - ⟪u, v⟫ • u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu,
    real_inner_comm]
  ring

theorem norm_sub_inner_smul_le {u : E} (hu : ‖u‖ = 1) (v : E) : ‖v - ⟪u, v⟫ • u‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_inner_sq_add hu v
  have h2 : ‖v - ⟪u, v⟫ • u‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ⟪u, v⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

variable {R₀ : ℝ} {c : E} {b : E → E} {γ : ℝ → E} {ε : ℝ}

/-- **The escape estimate.** As long as the trajectory of `ε b` (`ε = ±1`) stays outside `R₀` on
`[0, T)`, its `c`-height `ε ⟪u, γ⟫` (`u = c/‖c‖`) grows at rate `≥ ‖c‖/2`, its transverse part moves
at speed `≤ ‖c‖/2`, and if the initial height is nonnegative then `2 ‖γ T‖² ≥ ‖γ 0‖²`. -/
theorem escape_estimate (hc : c ≠ 0) (hb : ∀ y, R₀ ≤ ‖y‖ → ‖b y - c‖ ≤ ‖c‖ / 2)
    (hε : ε = 1 ∨ ε = -1) (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (ε • b (γ t)) t) {T : ℝ} (hT : 0 ≤ T)
    (hout : ∀ s ∈ Ico 0 T, R₀ ≤ ‖γ s‖) :
    ε * ⟪‖c‖⁻¹ • c, γ 0⟫ + ‖c‖ / 2 * T ≤ ε * ⟪‖c‖⁻¹ • c, γ T⟫ ∧
      (0 ≤ ε * ⟪‖c‖⁻¹ • c, γ 0⟫ → ‖γ 0‖ ^ 2 ≤ 2 * ‖γ T‖ ^ 2) := by
  set u : E := ‖c‖⁻¹ • c with hudef
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hu : ‖u‖ = 1 := by rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
  have huc : ⟪u, c⟫ = ‖c‖ := by
    rw [hudef, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  have hcu : c = ‖c‖ • u := by rw [hudef, smul_smul, mul_inv_cancel₀ hcn.ne', one_smul]
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the height
  set h : ℝ → ℝ := fun s => ε * ⟪u, γ s⟫ with hhdef
  have hin : ∀ s, 0 ≤ s → HasDerivAt (fun t => ⟪u, γ t⟫) (⟪u, ε • b (γ s)⟫) s := fun s hs => by
    simpa using (hasDerivAt_const s u).inner ℝ (hγ s hs)
  have hh : ∀ s, 0 ≤ s → HasDerivAt h (⟪u, b (γ s)⟫) s := fun s hs => by
    have h2 := (hin s hs).const_mul ε
    rw [real_inner_smul_right, ← mul_assoc, hεsq, one_mul] at h2
    exact h2
  have hb' : ∀ s ∈ Ico 0 T, ‖c‖ / 2 ≤ ⟪u, b (γ s)⟫ := fun s hs => by
    have h1 := hb _ (hout s hs)
    have h2 : |⟪u, b (γ s) - c⟫| ≤ ‖b (γ s) - c‖ := by
      have := abs_real_inner_le_norm u (b (γ s) - c)
      rwa [hu, one_mul] at this
    have h3 : ⟪u, b (γ s)⟫ = ‖c‖ + ⟪u, b (γ s) - c⟫ := by rw [inner_sub_right, huc]; ring
    rw [h3]
    linarith [neg_abs_le ⟪u, b (γ s) - c⟫]
  have hcont : ∀ s, 0 ≤ s → ContinuousAt γ s := fun s hs => (hγ s hs).continuousAt
  have hheight : h 0 + ‖c‖ / 2 * T ≤ h T := by
    have key := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun s => -h s) (f' := fun s => -⟪u, b (γ s)⟫)
      (B := fun s => -h 0 - ‖c‖ / 2 * s) (B' := fun _ => -(‖c‖ / 2))
      (fun s hs => ((hh s hs.1).neg).continuousAt.continuousWithinAt)
      (fun s hs => (hh s hs.1).neg.hasDerivWithinAt) (by simp)
      (fun s _ => by fun_prop)
      (fun s _ => by
        have := ((hasDerivAt_id s).const_mul (‖c‖ / 2)).const_sub (-h 0)
        simpa using this.hasDerivWithinAt)
      (fun s hs => by simpa using hb' s hs) (right_mem_Icc.mpr hT)
    linarith
  refine ⟨hheight, fun h0 => ?_⟩
  -- the transverse part
  set p : ℝ → E := fun s => γ s - ⟪u, γ s⟫ • u with hpdef
  have hp : ∀ s, 0 ≤ s → HasDerivAt p (ε • b (γ s) - ⟪u, ε • b (γ s)⟫ • u) s := fun s hs =>
    (hγ s hs).sub ((hin s hs).smul_const u)
  have hpb : ∀ s ∈ Ico 0 T, ‖ε • b (γ s) - ⟪u, ε • b (γ s)⟫ • u‖ ≤ ‖c‖ / 2 := fun s hs => by
    have e : ε • b (γ s) - ⟪u, ε • b (γ s)⟫ • u =
        ε • ((b (γ s) - c) - ⟪u, b (γ s) - c⟫ • u) := by
      have hbc : b (γ s) - c = b (γ s) - ‖c‖ • u := by rw [← hcu]
      rw [real_inner_smul_right, inner_sub_right, huc, hbc]
      module
    rw [e, norm_smul, Real.norm_eq_abs, hεabs, one_mul]
    exact (norm_sub_inner_smul_le hu _).trans (hb _ (hout s hs))
  have htrans := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T) (f := p)
    (fun s hs => (hp s hs.1).hasDerivWithinAt) hpb T (right_mem_Icc.mpr hT)
  rw [sub_zero] at htrans
  -- combine
  have hγ0 := norm_sq_eq_inner_sq_add hu (γ 0)
  have hγT := norm_sq_eq_inner_sq_add hu (γ T)
  have hsq0 : ⟪u, γ 0⟫ ^ 2 = h 0 ^ 2 := by
    simp only [hhdef, mul_pow, show ε ^ 2 = 1 by nlinarith, one_mul]
  have hsqT : ⟪u, γ T⟫ ^ 2 = h T ^ 2 := by
    simp only [hhdef, mul_pow, show ε ^ 2 = 1 by nlinarith, one_mul]
  have hpT : ‖p 0‖ - ‖c‖ / 2 * T ≤ ‖p T‖ := by
    have h1 := norm_sub_norm_le (p 0) (p T)
    have h2 : ‖p 0 - p T‖ = ‖p T - p 0‖ := norm_sub_rev _ _
    linarith
  have hsum : h 0 + ‖p 0‖ ≤ h T + ‖p T‖ := by linarith
  have hpos : 0 ≤ h 0 + ‖p 0‖ := by positivity
  rw [hγ0, hγT, hsq0, hsqT]
  have hpn : ‖γ 0 - ⟪u, γ 0⟫ • u‖ = ‖p 0‖ := rfl
  have hpn' : ‖γ T - ⟪u, γ T⟫ • u‖ = ‖p T‖ := rfl
  rw [hpn, hpn']
  nlinarith [sq_nonneg (h T - ‖p T‖), mul_nonneg h0 (norm_nonneg (p 0))]

/-- **The escaping-flow theorem** (`lem:Killing`). If `‖b - c‖ ≤ ‖c‖/2` outside the ball of
radius `R₀`, `c ≠ 0`, then every trajectory of `ε b` with `ε = 1` if `⟪γ 0, c⟫ ≥ 0` and `ε = -1`
otherwise, starting outside `6 R₀`, stays outside `2 R₀` for all `t ≥ 0` and escapes to infinity. -/
theorem escaping_flow (hR₀ : 0 < R₀) (hc : c ≠ 0) (hb : ∀ y, R₀ ≤ ‖y‖ → ‖b y - c‖ ≤ ‖c‖ / 2)
    (hγ0 : 6 * R₀ < ‖γ 0‖)
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ ((if 0 ≤ ⟪γ 0, c⟫ then (1 : ℝ) else -1) • b (γ t)) t) :
    (∀ t, 0 ≤ t → 2 * R₀ < ‖γ t‖) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop := by
  set ε : ℝ := if 0 ≤ ⟪γ 0, c⟫ then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by rw [hεdef]; split_ifs <;> simp
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hh0 : 0 ≤ ε * ⟪‖c‖⁻¹ • c, γ 0⟫ := by
    rw [real_inner_smul_left, real_inner_comm, hεdef]
    split_ifs with h
    · rw [one_mul]; positivity
    · push Not at h
      have : ‖c‖⁻¹ * ⟪γ 0, c⟫ < 0 := mul_neg_of_pos_of_neg (by positivity) h
      linarith
  have hcont : ContinuousOn γ (Ici 0) := fun s hs =>
    (hγ s hs).continuousAt.continuousWithinAt
  have hfar : ∀ t, 0 ≤ t → 2 * R₀ < ‖γ t‖ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨t₁, ht₁, ht₁'⟩ := hneg
    set A := Icc 0 t₁ ∩ (fun t => ‖γ t‖) ⁻¹' Iic (2 * R₀) with hAdef
    have hAc : IsClosed A := ContinuousOn.preimage_isClosed_of_isClosed
      ((continuous_norm.comp_continuousOn (hcont.mono Icc_subset_Ici_self))) isClosed_Icc
      isClosed_Iic
    have hAne : A.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, ht₁'⟩
    have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    have hmem := hAc.csInf_mem hAne hAbdd
    set T := sInf A
    have hT0 : 0 ≤ T := hmem.1.1
    have hout : ∀ s ∈ Ico 0 T, R₀ ≤ ‖γ s‖ := fun s hs => by
      by_contra hlt
      push Not at hlt
      have hsA : s ∈ A := ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, by
        show ‖γ s‖ ≤ 2 * R₀; linarith⟩
      exact absurd (csInf_le hAbdd hsA) (not_le.mpr hs.2)
    obtain ⟨-, hgrow⟩ := escape_estimate hc hb hε hγ hT0 hout
    have h1 := hgrow hh0
    have h2 : ‖γ T‖ ≤ 2 * R₀ := hmem.2
    nlinarith [norm_nonneg (γ T), norm_nonneg (γ 0)]
  refine ⟨hfar, ?_⟩
  have hlin : ∀ t, 0 ≤ t → ‖c‖ / 2 * t ≤ ‖γ t‖ := fun t ht => by
    obtain ⟨hheight, -⟩ := escape_estimate hc hb hε hγ ht
      (fun s hs => by linarith [hfar s hs.1])
    have hb1 : ε * ⟪‖c‖⁻¹ • c, γ t⟫ ≤ ‖γ t‖ := by
      have h1 := abs_real_inner_le_norm (‖c‖⁻¹ • c) (γ t)
      have h2 : ‖‖c‖⁻¹ • c‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
      rw [h2, one_mul] at h1
      rcases hε with h | h <;> rw [h]
      · linarith [le_abs_self ⟪‖c‖⁻¹ • c, γ t⟫]
      · linarith [neg_abs_le ⟪‖c‖⁻¹ • c, γ t⟫]
    linarith
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (by positivity :
    (0 : ℝ) < ‖c‖ / 2)))
  filter_upwards [eventually_ge_atTop 0] with t ht using hlin t ht

/-- **Invariants along escaping orbits equal their limits at infinity.** Any quantity preserved
along an escaping trajectory and tending to `Sinf` at spatial infinity takes the value `Sinf` at the
starting point; with the scalars `u`, `|Rm_q|_q`, `|dα|_q` this forces flatness. -/
theorem escaping_invariant {X : Type*} [TopologicalSpace X] [T2Space X] {S : E → X} {Sinf : X}
    (hR₀ : 0 < R₀) (hc : c ≠ 0) (hb : ∀ y, R₀ ≤ ‖y‖ → ‖b y - c‖ ≤ ‖c‖ / 2)
    (hγ0 : 6 * R₀ < ‖γ 0‖)
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ ((if 0 ≤ ⟪γ 0, c⟫ then (1 : ℝ) else -1) • b (γ t)) t)
    (hS : Tendsto S (comap (fun y => ‖y‖) atTop) (𝓝 Sinf))
    (hinv : ∀ t, 0 ≤ t → S (γ t) = S (γ 0)) : S (γ 0) = Sinf := by
  have hesc := (escaping_flow hR₀ hc hb hγ0 hγ).2
  have h1 : Tendsto (fun t => S (γ t)) atTop (𝓝 Sinf) :=
    hS.comp (tendsto_comap_iff.mpr hesc)
  have h2 : Tendsto (fun t => S (γ t)) atTop (𝓝 (S (γ 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (hinv t ht).symm
  exact tendsto_nhds_unique h2 h1

end EscapingFlow

/-! ### Integration from infinity and radial Gronwall uniqueness -/

section RadialGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_inv_pow_succ (p : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun y : ℝ => (y ^ (p + 1))⁻¹) (-(((p : ℝ) + 1) * u ^ p) / (u ^ (p + 1)) ^ 2) u := by
  have h := (hasDerivAt_pow (p + 1) u).inv (pow_ne_zero _ hu)
  convert h using 1
  push_cast
  simp

/-- **Integration from infinity.** If `‖f'(u)‖ ≤ K / u^{p+2}` and `‖f(u)‖ ≤ M / u^q` (`q ≥ 1`) for
`u ≥ R > 0`, then `‖f(R)‖ ≤ K / ((p+1) R^{p+1})`. -/
theorem norm_le_of_deriv_decay {f f' : ℝ → E} {R K M : ℝ} (p : ℕ) {q : ℕ} (hR : 0 < R)
    (hq : 0 < q) (hf : ∀ u, R ≤ u → HasDerivAt f (f' u) u)
    (hK : ∀ u, R ≤ u → ‖f' u‖ ≤ K / u ^ (p + 2)) (hM : ∀ u, R ≤ u → ‖f u‖ ≤ M / u ^ q) :
    ‖f R‖ ≤ K / ((p + 1) * R ^ (p + 1)) := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  set B : ℝ → ℝ := fun u => K / (p + 1) * ((R ^ (p + 1))⁻¹ - (u ^ (p + 1))⁻¹)
  have hbound : ∀ X, R ≤ X → ‖f X - f R‖ ≤ B X := fun X hX => by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := R) (b := X)
      (f := fun u => f u - f R) (f' := f')
      (B' := fun u => K / (p + 1) * (((p : ℝ) + 1) * u ^ p / (u ^ (p + 1)) ^ 2))
      (fun u hu => ((hf u hu.1).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun u hu => ((hf u hu.1).sub_const (f R)).hasDerivWithinAt) (by simp [B])
      (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (right_mem_Icc.mpr hX)
    · have hu0 : u ≠ 0 := (hR.trans_le hu.1).ne'
      exact ((continuousAt_const.sub ((continuous_pow (p + 1)).continuousAt.inv₀
        (pow_ne_zero _ hu0))).const_mul _).continuousWithinAt
    · have hu0 : u ≠ 0 := (hR.trans_le hu.1).ne'
      have := ((hasDerivAt_inv_pow_succ p hu0).const_sub (R ^ (p + 1))⁻¹).const_mul (K / (p + 1))
      convert this.hasDerivWithinAt using 1
      ring
    · have hu0 : 0 < u := hR.trans_le hu.1
      refine (hK u hu.1).trans (le_of_eq ?_)
      field_simp
      ring
  have hfin : ∀ X, R ≤ X → ‖f R‖ ≤ M / X ^ q + K / ((p + 1) * R ^ (p + 1)) := fun X hX => by
    have h1 := hbound X hX
    have h2 : B X ≤ K / ((p + 1) * R ^ (p + 1)) := by
      have hX0 : 0 < X := hR.trans_le hX
      have hK0 : 0 ≤ K := by
        have := (norm_nonneg (f' R)).trans (hK R le_rfl)
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (by
          push Not; positivity))
      have hc : 0 ≤ K / (p + 1) := div_nonneg hK0 hp1.le
      calc B X ≤ K / (p + 1) * (R ^ (p + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc
        _ = K / ((p + 1) * R ^ (p + 1)) := by field_simp
    have h3 : ‖f R‖ ≤ ‖f X‖ + ‖f X - f R‖ := by
      have := norm_sub_le (f X) (f X - f R)
      rwa [sub_sub_cancel] at this
    linarith [hM X hX]
  have hlim : Tendsto (fun X : ℝ => M / X ^ q + K / ((p + 1) * R ^ (p + 1))) atTop
      (𝓝 (0 + K / ((p + 1) * R ^ (p + 1)))) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hq.ne')).add tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨R, hfin⟩)

/-- **Zero-PDE radial Gronwall uniqueness** (companion note, lines 348–366). A `C²` ray difference
`a` on `[T₀, ∞)` with `‖a R‖ ≤ M/R`, `‖a' R‖ ≤ M/R²` and `‖a'' R‖ ≤ C (‖a R‖/R⁴ + ‖a' R‖/R³)`
vanishes identically for `R ≥ T` as soon as `C < T²`: integrating twice from infinity gives
`N_T ≤ (2C/3) T⁻² N_T` for `N_T = sup_{R ≥ T} (R ‖a R‖ + R² ‖a' R‖)`. -/
theorem radial_gronwall_uniqueness {a a' a'' : ℝ → E} {T₀ M C : ℝ} (hT₀ : 0 < T₀) (hC : 0 ≤ C)
    (ha : ∀ R, T₀ ≤ R → HasDerivAt a (a' R) R) (ha' : ∀ R, T₀ ≤ R → HasDerivAt a' (a'' R) R)
    (hM : ∀ R, T₀ ≤ R → ‖a R‖ ≤ M / R) (hM' : ∀ R, T₀ ≤ R → ‖a' R‖ ≤ M / R ^ 2)
    (hode : ∀ R, T₀ ≤ R → ‖a'' R‖ ≤ C * (‖a R‖ / R ^ 4 + ‖a' R‖ / R ^ 3))
    {T : ℝ} (hT : T₀ ≤ T) (hTC : C < T ^ 2) : ∀ R, T ≤ R → a R = 0 := by
  have hT0 : 0 < T := hT₀.trans_le hT
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM T₀ le_rfl)
    rwa [le_div_iff₀ hT₀, zero_mul] at this
  set q : ℝ := 2 * C / (3 * T ^ 2) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by positivity)]; nlinarith
  have key : ∀ k : ℕ, ∀ R, T ≤ R → R * ‖a R‖ + R ^ 2 * ‖a' R‖ ≤ 2 * M * q ^ k := by
    intro k
    induction k with
    | zero =>
      intro R hR
      have hR0 : 0 < R := hT0.trans_le hR
      have h1 := hM R (hT.trans hR)
      have h2 := hM' R (hT.trans hR)
      rw [le_div_iff₀ hR0] at h1
      rw [le_div_iff₀ (by positivity)] at h2
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      set N := 2 * M * q ^ k with hNdef
      have hN0 : 0 ≤ N := by positivity
      have hbnd : ∀ u, T ≤ u → ‖a u‖ ≤ N / u ∧ ‖a' u‖ ≤ N / u ^ 2 := fun u hu => by
        have hu0 : 0 < u := hT0.trans_le hu
        have h := ih u hu
        constructor
        · rw [le_div_iff₀ hu0]; nlinarith [norm_nonneg (a' u), sq_nonneg u]
        · rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (a u)]
      have ha'' : ∀ u, T ≤ u → ‖a'' u‖ ≤ 2 * C * N / u ^ (3 + 2) := fun u hu => by
        have hu0 : 0 < u := hT0.trans_le hu
        refine (hode u (hT.trans hu)).trans ?_
        obtain ⟨h1, h2⟩ := hbnd u hu
        have e1 : ‖a u‖ / u ^ 4 ≤ N / u ^ 5 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ u ^ 5)
          rw [div_mul_eq_mul_div, show u ^ 5 = u * u ^ 4 by ring, mul_div_assoc,
            mul_div_cancel_left₀ _ hu0.ne'] at this
          nlinarith [this]
        have e2 : ‖a' u‖ / u ^ 3 ≤ N / u ^ 5 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ u ^ 5)
          rw [div_mul_eq_mul_div, show u ^ 5 = u ^ 2 * u ^ 3 by ring, mul_div_assoc,
            mul_div_cancel_left₀ _ (by positivity)] at this
          nlinarith [this]
        calc C * (‖a u‖ / u ^ 4 + ‖a' u‖ / u ^ 3) ≤ C * (N / u ^ 5 + N / u ^ 5) := by gcongr
          _ = 2 * C * N / u ^ (3 + 2) := by ring
      intro R hR
      have hR0 : 0 < R := hT0.trans_le hR
      -- first integration: `‖a' R‖ ≤ C N / (2 R⁴)`
      have hd1 : ∀ u, R ≤ u → ‖a' u‖ ≤ 2 * C * N / ((3 + 1) * u ^ (3 + 1)) := fun u hu =>
        norm_le_of_deriv_decay 3 (hR0.trans_le hu) two_pos
          (fun v hv => ha' v (hT.trans (hR.trans (hu.trans hv))))
          (fun v hv => ha'' v (hR.trans (hu.trans hv)))
          (fun v hv => hM' v (hT.trans (hR.trans (hu.trans hv))))
      -- second integration: `‖a R‖ ≤ C N / (6 R³)`
      have hd0 : ‖a R‖ ≤ 2 * C * N / (3 + 1) / ((2 + 1) * R ^ (2 + 1)) :=
        norm_le_of_deriv_decay 2 hR0 one_pos
          (fun v hv => ha v (hT.trans (hR.trans hv)))
          (fun v hv => by
            refine (hd1 v hv).trans (le_of_eq ?_)
            push_cast; field_simp)
          (fun v hv => by simpa using hM v (hT.trans (hR.trans hv)))
      have hd1R := hd1 R le_rfl
      have e1 : R * ‖a R‖ ≤ C * N / (6 * R ^ 2) := by
        have := mul_le_mul_of_nonneg_left hd0 hR0.le
        refine this.trans (le_of_eq ?_)
        push_cast; field_simp; ring
      have e2 : R ^ 2 * ‖a' R‖ ≤ C * N / (2 * R ^ 2) := by
        have := mul_le_mul_of_nonneg_left hd1R (sq_nonneg R)
        refine this.trans (le_of_eq ?_)
        push_cast; field_simp; ring
      have e3 : C * N / (6 * R ^ 2) + C * N / (2 * R ^ 2) ≤ q * N := by
        have hTR : T ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hT0.le hR 2
        rw [hqdef, div_add_div _ _ (by positivity) (by positivity),
          div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hC hN0, mul_nonneg (mul_nonneg hC hN0) (sub_nonneg.mpr hTR)]
      calc R * ‖a R‖ + R ^ 2 * ‖a' R‖ ≤ q * N := by linarith
        _ = 2 * M * q ^ (k + 1) := by rw [hNdef, pow_succ]; ring
  intro R hR
  have hR0 : 0 < R := hT0.trans_le hR
  have hlim : Tendsto (fun k : ℕ => 2 * M * q ^ k) atTop (𝓝 (2 * M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
  rw [mul_zero] at hlim
  have hle : R * ‖a R‖ ≤ 0 := ge_of_tendsto' hlim fun k => by
    have := key k R hR
    nlinarith [norm_nonneg (a' R), sq_nonneg R]
  have : ‖a R‖ ≤ 0 := by nlinarith [norm_nonneg (a R)]
  exact norm_le_zero_iff.mp this

end RadialGronwall

/-! ### Killing algebra -/

section KillingAlgebra

open Matrix

/-- **Backwards supremum contraction**: `0 ≤ L R ≤ C R^{-β} L R` for all `R ≥ R₁`, `β > 0`, forces
`L R = 0` on a tail. -/
theorem sup_contraction_eventually_zero {L : ℝ → ℝ} {C β R₁ : ℝ} (hβ : 0 < β)
    (hL : ∀ R, R₁ ≤ R → 0 ≤ L R ∧ L R ≤ C * R ^ (-β) * L R) :
    ∃ R₂, ∀ R, R₂ ≤ R → L R = 0 := by
  have ht : Tendsto (fun R : ℝ => C * R ^ (-β)) atTop (𝓝 (C * 0)) :=
    (tendsto_rpow_neg_atTop hβ).const_mul C
  rw [mul_zero] at ht
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 one_pos)
  refine ⟨max R₁ R₂, fun R hR => ?_⟩
  obtain ⟨h0, h1⟩ := hL R (le_of_max_le_left hR)
  have h2 := hR₂ R (le_of_max_le_right hR)
  have : (1 - C * R ^ (-β)) * L R ≤ 0 := by nlinarith
  have h3 : L R ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.mpr h2) hpos
    linarith
  linarith

/-- The Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowski4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

/-- Spatial vectors `(0, y)`. -/
def spatial (y : Fin 3 → ℝ) : Fin 4 → ℝ := ![0, y 0, y 1, y 2]

/-- Infinitesimal Lorentz transformations: `Aᵀ η + η A = 0`. -/
def IsLorentzSkew (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Aᵀ * minkowski4 + minkowski4 * A = 0

theorem IsLorentzSkew.entry {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsLorentzSkew A) (i j : Fin 4) :
    A j i * ![(-1 : ℝ), 1, 1, 1] j + ![(-1 : ℝ), 1, 1, 1] i * A i j = 0 := by
  have := congrFun (congrFun hA i) j
  simpa [minkowski4, Matrix.mul_diagonal, Matrix.diagonal_mul] using this

theorem mulVec_spatial_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 3 → ℝ) (i : Fin 4) :
    (A *ᵥ spatial y) i = A i 1 * y 0 + A i 2 * y 1 + A i 3 * y 2 := by
  simp [spatial, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Lorentz-skew elimination**: a Lorentz-skew matrix annihilating every spatial vector `(0, y)`
vanishes. -/
theorem lorentz_skew_eq_zero {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsLorentzSkew A)
    (h : ∀ y : Fin 3 → ℝ, A *ᵥ spatial y = 0) : A = 0 := by
  have hcol : ∀ i : Fin 4, A i 1 = 0 ∧ A i 2 = 0 ∧ A i 3 = 0 := fun i => by
    have h1 := congrFun (h ![1, 0, 0]) i
    have h2 := congrFun (h ![0, 1, 0]) i
    have h3 := congrFun (h ![0, 0, 1]) i
    simp only [mulVec_spatial_apply, Pi.zero_apply] at h1 h2 h3
    simp at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hrow : ∀ k : Fin 4, A k 0 = 0 := fun k => by
    have hE := hA.entry k 0
    fin_cases k
    · simp at hE ⊢; linarith
    · have := (hcol 0).1; simp at hE ⊢; linarith
    · have := (hcol 0).2.1; simp at hE ⊢; linarith
    · have := (hcol 0).2.2; simp at hE ⊢; linarith
  ext i j
  fin_cases j
  · exact hrow i
  · exact (hcol i).1
  · exact (hcol i).2.1
  · exact (hcol i).2.2

/-- **Boost-freeness**: a Lorentz-skew matrix fixing `e₀` has zero boost row and column, i.e. it
is a purely spatial `so(3)` rotation generator. -/
theorem lorentz_skew_boost_free {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsLorentzSkew A)
    (h0 : A *ᵥ ![1, 0, 0, 0] = 0) : ∀ i : Fin 4, A i 0 = 0 ∧ A 0 i = 0 := by
  have hc : ∀ i : Fin 4, A i 0 = 0 := fun i => by
    have := congrFun h0 i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
  refine fun i => ⟨hc i, ?_⟩
  have hE := hA.entry 0 i
  rw [hc i] at hE
  fin_cases i <;> simp at hE ⊢ <;> linarith

/-- **Bounded fields have no linear part**: if `Y = A y + O(‖y‖^{1-β})` is bounded on an exterior
region, `β > 0`, then the linear part vanishes. -/
theorem linear_part_vanishes_of_bounded {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {Y Err : V → W} {β C K R₁ : ℝ}
    (hβ : 0 < β) (hY : ∀ y, R₁ ≤ ‖y‖ → Y y = A y + Err y)
    (hE : ∀ y, R₁ ≤ ‖y‖ → ‖Err y‖ ≤ C * ‖y‖ ^ (1 - β))
    (hK : ∀ y, R₁ ≤ ‖y‖ → ‖Y y‖ ≤ K) : A = 0 := by
  ext1 v
  rw [zero_apply]
  by_cases hv : v = 0
  · rw [hv, map_zero]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbound : ∀ t, 0 < t → R₁ ≤ ‖t • v‖ →
      ‖A v‖ ≤ K / t + C * ‖v‖ ^ (1 - β) * t ^ (-β) := fun t ht hR => by
    have h1 := hK _ hR
    rw [hY _ hR, map_smul] at h1
    have h2 := hE _ hR
    have h3 : t * ‖A v‖ ≤ K + C * ‖t • v‖ ^ (1 - β) := by
      have := norm_sub_le (t • A v + Err (t • v)) (Err (t • v))
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at this
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      Real.mul_rpow ht.le hv0.le, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one] at h3
    have e : K / t + C * ‖v‖ ^ (1 + -β) * t ^ (-β) =
        (K + C * (t * t ^ (-β) * ‖v‖ ^ (1 + -β))) / t := by
      field_simp
    rw [sub_eq_add_neg, e, le_div_iff₀ ht]
    linarith
  have hlim : Tendsto (fun t : ℝ => K / t + C * ‖v‖ ^ (1 - β) * t ^ (-β)) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      (by simpa using (tendsto_rpow_neg_atTop hβ).const_mul (C * ‖v‖ ^ (1 - β)))
  rw [add_zero] at hlim
  have hev : ∀ᶠ t in atTop, ‖A v‖ ≤ K / t + C * ‖v‖ ^ (1 - β) * t ^ (-β) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (R₁ / ‖v‖)] with t ht ht'
    refine hbound t ht ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rwa [div_le_iff₀ hv0] at ht'
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)

theorem spatial_add (y z : Fin 3 → ℝ) : spatial (y + z) = spatial y + spatial z := by
  ext i; fin_cases i <;> simp [spatial]

theorem spatial_smul (t : ℝ) (y : Fin 3 → ℝ) : spatial (t • y) = t • spatial y := by
  ext i; fin_cases i <;> simp [spatial]

/-- The spatial embedding `y ↦ (0, y)` as a linear map. -/
def spatialLin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := spatial
  map_add' := spatial_add
  map_smul' := spatial_smul

/-- **Killing generators of bounded fields vanish**: if a Killing field is bounded on an exterior
region and equals `A (0, y) + O(‖y‖^{1-β})` for a Lorentz-skew `A`, then `A = 0`. -/
theorem lorentz_generator_eq_zero_of_bounded {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsLorentzSkew A) {Y Err : (Fin 3 → ℝ) → (Fin 4 → ℝ)} {β C K R₁ : ℝ} (hβ : 0 < β)
    (hY : ∀ y, R₁ ≤ ‖y‖ → Y y = A *ᵥ spatial y + Err y)
    (hE : ∀ y, R₁ ≤ ‖y‖ → ‖Err y‖ ≤ C * ‖y‖ ^ (1 - β))
    (hK : ∀ y, R₁ ≤ ‖y‖ → ‖Y y‖ ≤ K) : A = 0 := by
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin A ∘ₗ spatialLin)
  have hL : L = 0 := linear_part_vanishes_of_bounded L hβ (fun y hy => hY y hy) hE hK
  refine lorentz_skew_eq_zero hA fun y => ?_
  have := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) => T y) hL
  simpa [L, spatialLin] using this

/-- **A Killing field timelike on a full tail has no rotation part.** If in a metric
`g = η + O(‖y‖^{-β})` a field `Y(y) = (c₀, Ω y + c) + O(‖y‖^{1-β})` is timelike throughout an
exterior region, then `Ω = 0`: along a ray with `Ω n ≠ 0` the rotation makes `Y` spacelike of
length `∝ R`. -/
theorem timelike_rotation_eq_zero {Ω : Matrix (Fin 3) (Fin 3) ℝ} {c₀ : ℝ} {c : Fin 3 → ℝ}
    {g : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {Y Err : (Fin 3 → ℝ) → (Fin 4 → ℝ)}
    {β C R₁ : ℝ} (hβ : 0 < β)
    (hg : ∀ y, R₁ ≤ ‖y‖ → ∀ i j, |g y i j - minkowski4 i j| ≤ C * ‖y‖ ^ (-β))
    (hY : ∀ y, R₁ ≤ ‖y‖ → Y y = Pi.single 0 c₀ + spatial (Ω *ᵥ y + c) + Err y)
    (hE : ∀ y, R₁ ≤ ‖y‖ → ‖Err y‖ ≤ C * ‖y‖ ^ (1 - β))
    (htime : ∀ y, R₁ ≤ ‖y‖ → Y y ⬝ᵥ (g y *ᵥ Y y) < 0) : Ω = 0 := by
  by_contra hΩ
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, Ω *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΩ
    ext i k
    have := congrFun (hall k) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  set n : Fin 3 → ℝ := Pi.single j 1
  have hn : ‖n‖ = 1 := by simp [n, Pi.norm_single]
  have hRn : ∀ R : ℝ, 0 < R → ‖R • n‖ = R := fun R hR => by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  set w : Fin 4 → ℝ := spatial (Ω *ᵥ n)
  -- the rescaled field converges to `w`
  have hv : Tendsto (fun R : ℝ => R⁻¹ • Y (R • n)) atTop (𝓝 w) := by
    have hrest : Tendsto (fun R : ℝ => R⁻¹ • (Pi.single 0 c₀ + spatial c) + R⁻¹ • Err (R • n))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => R⁻¹ • (Pi.single 0 c₀ + spatial c : Fin 4 → ℝ)) atTop
          (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).smul_const
          (Pi.single 0 c₀ + spatial c : Fin 4 → ℝ)
        simpa using h
      have h2 : Tendsto (fun R : ℝ => R⁻¹ • Err (R • n)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hβ).const_mul C)
        filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R₁] with R hR hR₁
        have hE' := hE (R • n) (by rw [hRn R hR]; exact hR₁)
        rw [hRn R hR] at hE'
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
        calc R⁻¹ * ‖Err (R • n)‖ ≤ R⁻¹ * (C * R ^ (1 - β)) :=
              mul_le_mul_of_nonneg_left hE' (by positivity)
          _ = C * R ^ (-β) := by
              rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]; field_simp
      simpa using h1.add h2
    have := hrest.const_add w
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R₁] with R hR hR₁
    rw [hY (R • n) (by rw [hRn R hR]; exact hR₁), Matrix.mulVec_smul, spatial_add, spatial_smul]
    simp only [w, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    abel
  -- the metric converges to `η`
  have hgt : Tendsto (fun R : ℝ => g (R • n)) atTop (𝓝 minkowski4) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    have h0 : Tendsto (fun R : ℝ => g (R • n) i k - minkowski4 i k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hβ).const_mul C)
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R₁] with R hR hR₁
      have := hg (R • n) (by rw [hRn R hR]; exact hR₁) i k
      rw [hRn R hR] at this
      exact (Real.norm_eq_abs _).trans_le this
    simpa using h0.add_const (minkowski4 i k)
  -- the quadratic form converges to `‖Ω n‖² > 0`
  have hcont : Continuous fun p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) =>
      p.2 ⬝ᵥ (p.1 *ᵥ p.2) :=
    Continuous.dotProduct continuous_snd (Continuous.matrix_mulVec continuous_fst continuous_snd)
  have hQ : Tendsto (fun R : ℝ => (R⁻¹ • Y (R • n)) ⬝ᵥ (g (R • n) *ᵥ (R⁻¹ • Y (R • n)))) atTop
      (𝓝 (w ⬝ᵥ (minkowski4 *ᵥ w))) :=
    (hcont.tendsto (minkowski4, w)).comp (hgt.prodMk_nhds hv)
  have hpos : 0 < w ⬝ᵥ (minkowski4 *ᵥ w) := by
    have hw : w ⬝ᵥ (minkowski4 *ᵥ w) = ∑ i, (Ω *ᵥ n) i ^ 2 := by
      simp [w, minkowski4, spatial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_three, sq]
    rw [hw]
    obtain ⟨i, hi⟩ : ∃ i, (Ω *ᵥ n) i ≠ 0 := by
      by_contra h; push Not at h; exact hj (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun k _ => sq_nonneg ((Ω *ᵥ n) k))
      (Finset.mem_univ i))
  obtain ⟨R, hR⟩ := ((hQ.eventually (lt_mem_nhds hpos)).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop R₁))).exists
  obtain ⟨hQR, hR0, hR₁⟩ := hR
  have hneg := htime (R • n) (by rw [hRn R hR0]; exact hR₁)
  have e : Y (R • n) ⬝ᵥ (g (R • n) *ᵥ Y (R • n)) =
      R ^ 2 * ((R⁻¹ • Y (R • n)) ⬝ᵥ (g (R • n) *ᵥ (R⁻¹ • Y (R • n)))) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc]
    field_simp
  rw [e] at hneg
  have : 0 < R ^ 2 * ((R⁻¹ • Y (R • n)) ⬝ᵥ (g (R • n) *ᵥ (R⁻¹ • Y (R • n)))) :=
    mul_pos (by positivity) hQR
  linarith

end KillingAlgebra

end StationaryEnds
