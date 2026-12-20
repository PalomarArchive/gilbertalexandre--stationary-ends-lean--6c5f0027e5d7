module

public import StationaryEnds.EikonalCurvedFix
public import StationaryEnds.FunctionSurface

/-!
# Analytic eikonal germs with arbitrary prescribed differential

An analytic scalar germ with its first `k` homogeneous terms zero admits a lift of
`ε⁻ᵈ f(εx)` to the weighted algebra `Xₚ` for `p ≤ 1`. When `d < k` the norm of this lift
tends to zero with `ε`. Applying the result componentwise produces the small data needed
for the curved eikonal contraction without any smallness hypothesis on the metric,
its Taylor coefficients or the prescribed covector.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

abbrev Point := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

section Lift

variable {n p : ℕ}

private def basis (i : Fin 3) : Point := Pi.single i 1

private theorem norm_basis (i : Fin 3) : ‖basis i‖ = 1 := by
  rw [basis, Pi.norm_single, norm_one]

private theorem basis_sum (x : Point) : ∑ i, x i • basis i = x := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]

private theorem coord_prod (hp : p ≤ 1) (σ : Fin n → Fin 3) (s : Finset (Fin n)) :
    ‖∏ i ∈ s, xcoord p (σ i)‖ ≤ 2 ^ s.card ∧ LowDeg s.card (∏ i ∈ s, xcoord p (σ i)) := by
  induction s using Finset.induction_on with
  | empty => simp [LowDeg]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm, pow_add, pow_one]
    constructor
    · have h : ‖xcoord p (σ i)‖ ≤ 2 := by
        rw [xcoord, norm_single, abs_one, one_mul, ← idxWeight_one_ue (σ i)]
        exact idxWeight_mono hp _
      exact (norm_mul_le _ _).trans
        (mul_le_mul h ih.1 (norm_nonneg _) (by norm_num))
    · refine LowDeg.mul ?_ ih.2
      rw [lowDeg_one_iff, xcoord, coeff_single]
      have h : (0 : QIdx) ≠ (ue (σ i), 0) := by
        intro he
        have hh := congrFun (congrArg Prod.fst he) (σ i)
        simp [ue] at hh
      simp [h]

/-- Ordered coordinate expansion of one continuous multilinear Taylor coefficient. -/
private def homogeneous (p : ℕ) (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℝ) :
    XSpace p :=
  ∑ σ : Fin n → Fin 3, A (fun i => basis (σ i)) • ∏ i, xcoord p (σ i)

private theorem homogeneous_bound (hp : p ≤ 1)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℝ) :
    ‖homogeneous p A‖ ≤ ‖A‖ * 6 ^ n ∧ LowDeg n (homogeneous p A) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Fin n → Fin 3, ‖A‖ * 2 ^ n := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [norm_smul]
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
            · simpa only [norm_basis, Finset.prod_const_one, mul_one] using
                A.le_opNorm (fun i => basis (σ i))
            · simpa using (coord_prod hp σ Finset.univ).1
         _ = ‖A‖ * 6 ^ n := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
  · refine lowDeg_sum _ fun σ _ => ?_
    simpa using (coord_prod hp σ Finset.univ).2.smul (A (fun i => basis (σ i)))

private theorem eval_homogeneous (p : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℝ) {x : Point} (hx : InBox x) :
    evalX (homogeneous p A) x = A (fun _ => x) := by
  have hc (a : Fin 3) : evalX (xcoord p a) x = x a := by
    rw [xcoord, evalX_single, one_mul, mono_ue]
  rw [homogeneous, evalX_sum _ _ hx]
  conv_rhs => rw [← basis_sum x]
  rw [A.map_sum (α := fun _ => Fin 3) (fun _ i => x i • basis i)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [A.map_smul_univ (fun i => x (σ i)) (fun i => basis (σ i)), evalX_smul _ _ hx,
      ← evalRingHom_apply hx, map_prod]
  simp only [evalRingHom_apply, hc, smul_eq_mul, mul_comm]

/-- A vanishing diagonal Taylor jet is sufficient. No uniqueness of a series lift to the
four-variable algebra is needed. -/
def Vanishes (k : ℕ) (f : Point → ℝ) : Prop :=
  ∀ n < k, ∀ x : Point, iteratedFDeriv ℝ n f 0 (fun _ => x) = 0

private theorem taylor_diagonal_zero {A : FormalMultilinearSeries ℝ Point ℝ}
    {r : ℝ≥0∞} {f : Point → ℝ} {k : ℕ} (ha : HasFPowerSeriesOnBall f A 0 r)
    (hf : Vanishes k f) (hn : n < k) (x : Point) : A n (fun _ => x) = 0 := by
  have h := hf n hn x
  rw [ha.iteratedFDeriv_eq_sum_of_completeSpace, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private def term (p k d : ℕ) (ε : ℝ) (A : FormalMultilinearSeries ℝ Point ℝ) (n : ℕ) : XSpace p :=
  if n < k then 0 else (ε ^ n / ε ^ d) • homogeneous p (A n)

private theorem term_bound {k d : ℕ} {ε r : ℝ} (hp : p ≤ 1) (hd : d < k) (he : 0 < ε)
    (hr : 6 * ε ≤ r) (A : FormalMultilinearSeries ℝ Point ℝ) (n : ℕ) :
    ‖term p k d ε A n‖ ≤ ε ^ (k - d) * (6 / r) ^ k * (‖A n‖ * r ^ n) ∧
      LowDeg k (term p k d ε A n) := by
  have hr0 : 0 < r := by linarith
  rw [term]
  split_ifs with hn
  · exact ⟨by rw [norm_zero]; positivity, lowDeg_zero k⟩
  · obtain ⟨hA, hD⟩ := homogeneous_bound hp (A n)
    refine ⟨?_, (hD.mono (le_of_not_gt hn)).smul _⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε ^ n / ε ^ d)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    calc _ ≤ ε ^ (k + j) / ε ^ d * (‖A (k + j)‖ * 6 ^ (k + j)) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
         _ = ε ^ (k - d) * 6 ^ k * ‖A (k + j)‖ * (6 * ε) ^ j := by
              rw [pow_sub₀ ε he.ne' hd.le, pow_add, pow_add, mul_pow]; ring
         _ ≤ ε ^ (k - d) * 6 ^ k * ‖A (k + j)‖ * r ^ j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
         _ = _ := by rw [div_pow, pow_add]; field_simp

/-- The analytic rescaling estimate used in Lemma 6. The lift is constructed by expanding the
multilinear Taylor maps in the three standard basis vectors, at a loss of at most `6ⁿ`
in rank `n`. The first `k` ranks vanish before taking the series norm. -/
theorem eventually_lift {k d : ℕ} {f : Point → ℝ} {δ : ℝ}
    (hp : p ≤ 1) (hd : d < k) (ha : AnalyticAt ℝ f 0) (hf : Vanishes k f) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : XSpace p, LowDeg k g ∧ ‖g‖ ≤ δ ∧
      ∀ x : Point, InBox x → evalX g x = f (ε • x) / ε ^ d := by
  obtain ⟨A, R, hA⟩ := ha
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hA.r_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs := A.summable_norm_mul_pow (hr'.trans_le hA.r_le)
  have hlim : Tendsto (fun ε : ℝ => ε ^ (k - d) * (6 / (r : ℝ)) ^ k *
      (∑' n, ‖A n‖ * (r : ℝ) ^ n)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_id (x := (0 : ℝ))).tendsto.pow (k - d)
    simp only [id_eq, zero_pow (by omega : k - d ≠ 0)] at h
    simpa using ((h.mul_const ((6 / (r : ℝ)) ^ k)).mul_const
      (∑' n, ‖A n‖ * (r : ℝ) ^ n)).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (r : ℝ) / 6),
    hlim.eventually (gt_mem_nhds hδ)] with ε hε hsmall
  have he : 0 < ε := hε.1
  have h6 : 6 * ε ≤ r := by linarith [hε.2]
  have ht := term_bound hp hd he h6 A
  have hs' := hs.mul_left (ε ^ (k - d) * (6 / (r : ℝ)) ^ k)
  have hsT : Summable (term p k d ε A) := Summable.of_norm_bounded hs' fun n => (ht n).1
  refine ⟨∑' n, term p k d ε A n, ?_, ?_, fun x hx => ?_⟩
  · exact (isClosed_lowDeg (p := p) k).mem_of_tendsto hsT.hasSum
      (Eventually.of_forall fun s => lowDeg_sum s fun n _ => (ht n).2)
  · refine (tsum_of_norm_bounded hs'.hasSum (fun n => (ht n).1)).trans ?_
    rw [tsum_mul_left]
    exact le_of_lt hsmall
  · have hm : ε • x ∈ Metric.eball (0 : Point) R := by
      have hxn : ‖x‖ ≤ 1 / 4 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        intro i; rw [Real.norm_eq_abs]; exact hx i
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      refine lt_of_le_of_lt ?_ hr'
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hr0.le, norm_smul,
        Real.norm_eq_abs, abs_of_pos he]
      nlinarith
    have hfx := hA.hasSum hm
    rw [zero_add] at hfx
    rw [← evalL_apply hx, (evalL p x hx).map_tsum hsT, ← hfx.tsum_eq, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp only [evalL_apply, term]
    split_ifs with hn
    · rw [evalX_zero_elem, taylor_diagonal_zero hA hf hn, zero_div]
    · rw [evalX_smul _ _ hx, eval_homogeneous p _ hx,
        (A n).map_smul_univ (fun _ => ε) (fun _ => x), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring

end Lift

/-! ### Dilation of the geometric data -/

/-- First Taylor conditions of Lemma 6, before dilation. The variables are genuine functions
on the chart. `Q` and `B` must agree near the origin with the geometric expressions. -/
structure NormalData (Ω Q : Point → ℝ) (B : Point → Point) (H : Point → Mat) : Prop where
  hΩ : AnalyticAt ℝ Ω 0
  hQ : AnalyticAt ℝ Q 0
  hB : ∀ a, AnalyticAt ℝ (fun x => B x a) 0
  hH : ∀ a b, AnalyticAt ℝ (fun x => H x a b) 0
  jetΩ : Vanishes 3 (fun x => Ω x - radS x)
  jetQ : Vanishes 2 (fun x => 1 - Q x)
  jetB : ∀ a, Vanishes 2 (fun x => B x a)
  H0 : H 0 = 1
  identities : ∀ᶠ x in 𝓝 (0 : Point),
    (4 * Ω x * Q x = ∑ a, ∑ b, H x a b * (pdiff Ω x a * pdiff Ω x b)) ∧
    (∀ a, 1 / 2 * ∑ b, H x a b * pdiff Ω x b = x a + B x a) ∧
    ∀ a b, H x a b = H x b a

variable {Ω Q : Point → ℝ} {B : Point → Point} {H : Point → Mat}

private theorem radS_scale (x : Point) (ε : ℝ) : radS (ε • x) = ε ^ 2 * radS x := by
  simp [radS_eq_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem deltaX_eval (x : Point) (a b : Fin 3) :
    evalX (deltaX a b) x = (1 : Mat) a b := by
  rw [deltaX, Matrix.one_apply]
  split_ifs <;> simp [evalX_one]

private theorem NormalData.small_lifts (N : NormalData Ω Q B H) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : CurvedEikonalData, ∀ x : Point, InBox x →
      evalX D.Ω x = Ω (ε • x) / ε ^ 2 ∧ evalX D.Q x = Q (ε • x) ∧
      (∀ a, evalX (D.B a) x = B (ε • x) a / ε) ∧
      ∀ a b, evalX (D.hI a b) x = H (ε • x) a b := by
  have hs : AnalyticAt ℝ radS 0 := by
    rw [← show evalX (sElem 1) = radS from funext evalX_sElem]
    exact analyticAt_evalX _ zero_mem_openCube
  have hΩ := eventually_lift (p := 1) (d := 2) le_rfl (by decide : 2 < 3)
    (N.hΩ.sub hs) N.jetΩ (by norm_num : (0 : ℝ) < 1 / 2)
  have hQ := eventually_lift (p := 0) (d := 0) (by decide) (by decide : 0 < 2)
    (analyticAt_const.sub N.hQ) N.jetQ (by norm_num : (0 : ℝ) < 1 / 10000)
  have hB := eventually_all.mpr fun a => eventually_lift (p := 0) (d := 1) (by decide)
    (by decide : 1 < 2) (N.hB a) (N.jetB a) (by norm_num : (0 : ℝ) < 1 / 10000)
  have hH := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_lift (p := 0) (d := 0) (by decide) (by decide : 0 < 1)
      ((N.hH a b).sub (analyticAt_const (v := (1 : Mat) a b))) (by
        intro n hn x
        have : n = 0 := by omega
        subst n
        simp [iteratedFDeriv_zero_apply, N.H0]) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [self_mem_nhdsWithin, hΩ, hQ, hB, hH] with ε hε hw hq hb hh
  obtain ⟨w, hw₀, hw₁, hw₂⟩ := hw
  obtain ⟨q, hq₀, hq₁, hq₂⟩ := hq
  choose b hb₀ hb₁ hb₂ using hb
  choose h hh₀ hh₁ hh₂ using fun a b => hh a b
  let D : CurvedEikonalData :=
    { Ω := sElem 1 + w, Q := 1 - q, B := b, hI := fun a c => deltaX a c + h a c
      lowΩ := flatEikonal_admissible.lowΩ.add (hw₀.mono (by decide))
      lowQ := by rw [sub_sub_cancel]; exact hq₀
      lowB := hb₀
      smallQ := by rw [sub_sub_cancel]; exact hq₁
      smallB := hb₁
      boundΩ := (norm_add_le _ _).trans (by rw [norm_sElem_one]; linarith)
      hI_close := fun a c => by rw [add_sub_cancel_left]; exact hh₁ a c
      hI_const := fun a c => by
        rw [coeff_add, (lowDeg_one_iff _).mp (hh₀ a c), add_zero, ← evalX_zero_point,
          deltaX_eval, Matrix.one_apply] }
  have he : 0 < ε := hε
  refine ⟨D, fun x hx => ⟨?_, ?_, fun a => ?_, fun a c => ?_⟩⟩
  · change evalX (sElem 1 + w) x = _
    rw [evalX_add _ _ hx, evalX_sElem, hw₂ x hx, Pi.sub_apply, radS_scale]
    field_simp
    ring
  · change evalX (1 - q) x = _
    rw [evalX_sub _ _ hx, evalX_one, hq₂ x hx, Pi.sub_apply, pow_zero, div_one, sub_sub_cancel]
  · simpa only [pow_one] using hb₂ a x hx
  · change evalX (deltaX a c + h a c) x = _
    rw [evalX_add _ _ hx, deltaX_eval, hh₂ a c x hx, Pi.sub_apply, pow_zero, div_one]
    ring

private theorem pdiff_dilate {f g : Point → ℝ} {x : Point} {ε : ℝ} (he : ε ≠ 0)
    (h : g =ᶠ[𝓝 x] fun y => f (ε • y) / ε ^ 2) (a : Fin 3) :
    pdiff g x a = pdiff f (ε • x) a / ε := by
  have hu : Tendsto (Function.update x a) (𝓝 (x a)) (𝓝 x) := by
    simpa only [Function.update_eq_self] using (hasDerivAt_update x a (x a)).continuousAt.tendsto
  have hv : ∀ t, ε • Function.update x a t = Function.update (ε • x) a (ε * t) := by
    intro t
    ext i
    by_cases hi : i = a <;> simp [hi]
  have heq : (fun t => g (Function.update x a t)) =ᶠ[𝓝 (x a)]
      fun t => f (Function.update (ε • x) a (ε * t)) / ε ^ 2 := by
    filter_upwards [hu.eventually h] with t ht
    exact ht.trans (by rw [hv])
  rw [pdiff, heq.deriv_eq, deriv_div_const, deriv_comp_mul_left ε
    (fun t => f (Function.update (ε • x) a t)), pdiff]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem geometric_dilate {D : CurvedEikonalData} {x : Point} {ε : ℝ} (he : ε ≠ 0)
    (hx : x ∈ openCube)
    (hD : ∀ y : Point, InBox y →
      evalX D.Ω y = Ω (ε • y) / ε ^ 2 ∧ evalX D.Q y = Q (ε • y) ∧
      (∀ a, evalX (D.B a) y = B (ε • y) a / ε) ∧
      ∀ a b, evalX (D.hI a b) y = H (ε • y) a b)
    (hi : (4 * Ω (ε • x) * Q (ε • x) = ∑ a, ∑ b, H (ε • x) a b *
        (pdiff Ω (ε • x) a * pdiff Ω (ε • x) b)) ∧
      (∀ a, 1 / 2 * ∑ b, H (ε • x) a b * pdiff Ω (ε • x) b = (ε • x) a + B (ε • x) a) ∧
      ∀ a b, H (ε • x) a b = H (ε • x) b a) : D.toEikonalData.GeometricAt x := by
  obtain ⟨hΩ, hQ, hB, hH⟩ := hD x (inBox_of_open hx)
  obtain ⟨h₁, h₂, h₃⟩ := hi
  have hd := pdiff_dilate (f := Ω) (g := evalX D.Ω) (x := x) he
    (by filter_upwards [openCube_mem_nhds hx] with y hy using (hD y (inBox_of_open hy)).1)
  refine ⟨?_, fun a => ?_, fun a b => by rw [hH, hH]; exact h₃ a b⟩
  · simp only [hΩ, hQ, hd, hH, div_mul_div_comm]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [← h₁]
    field_simp
  · simp only [hH, hB, hd, ← mul_div_assoc, ← Finset.sum_div]
    rw [h₂]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

private theorem undilate_eqn {D : CurvedEikonalData} {x : Point} {ε : ℝ} {v : Point}
    {κ : XSpace 1} (he : ε ≠ 0) (hx : x ∈ openCube)
    (hD : ∀ y : Point, InBox y →
      evalX D.Ω y = Ω (ε • y) / ε ^ 2 ∧ evalX D.Q y = Q (ε • y) ∧
      (∀ a, evalX (D.B a) y = B (ε • y) a / ε) ∧
      ∀ a b, evalX (D.hI a b) y = H (ε • y) a b)
    (hg : D.toEikonalData.GeometricAt x) (hκ : κ ∈ eikBall) (hf : D.eikMap v κ = κ) :
    EikonalAt Ω H (fun y => evalX κ (ε⁻¹ • y)) (ε • x) := by
  obtain ⟨hq, hb, hs⟩ := hg
  have hh := curved_eikonal_pde hκ hf hx hq hb hs
  obtain ⟨hΩ, -, -, hH⟩ := hD x (inBox_of_open hx)
  have hd := pdiff_dilate (f := fun y => Real.exp (evalX κ (ε⁻¹ • y)) * Ω y)
      (g := fun y => Real.exp (evalX κ y) * evalX D.Ω y) (x := x) he (by
    filter_upwards [openCube_mem_nhds hx] with y hy
    rw [(hD y (inBox_of_open hy)).1, inv_smul_smul₀ he, mul_div_assoc])
  simp only [hd, hΩ, hH, div_mul_div_comm] at hh
  simp only [← mul_div_assoc, ← Finset.sum_div] at hh
  rw [EikonalAt, inv_smul_smul₀ he]
  rw [← sq] at hh
  exact (div_left_inj₀ (pow_ne_zero 2 he)).mp hh

/-- **Analytic eikonal existence with arbitrary first jet.** For normal-coordinate analytic
data, every covector in the original coordinates is realized by an analytic germ solving
the undilated geometric eikonal equation. The size of its domain may depend on the covector. -/
theorem NormalData.exists_eikonal (N : NormalData Ω Q B H) (v : Point) :
    ∃ κ : Point → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
      (∀ y, fderiv ℝ κ 0 y = ∑ a, v a * y a) ∧
      ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℝ κ x ∧ AnalyticAt ℝ Ω x ∧ EikonalAt Ω H κ x := by
  have hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ a, |(ε • v) a| ≤ 1 / 8000 := by
    have ht : Continuous (fun ε : ℝ => ∑ a, |(ε • v) a|) := by fun_prop
    exact (ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (ge_mem_nhds (by simp))
  obtain ⟨ε, hε, ⟨D, hD⟩, hv'⟩ := (eventually_mem_nhdsWithin.and (N.small_lifts.and hv)).exists
  have he : ε ≠ 0 := ne_of_gt (show 0 < ε from hε)
  obtain ⟨κ, ⟨hκ, hf⟩, -⟩ := (curved_eikonal_contraction D hv').2
  let u : Point → ℝ := fun y => evalX κ (ε⁻¹ • y)
  have han (y : Point) (hy : ε⁻¹ • y ∈ openCube) : AnalyticAt ℝ u y :=
    (analyticAt_evalX κ hy).comp (by fun_prop : AnalyticAt ℝ (fun z : Point => ε⁻¹ • z) y)
  refine ⟨u, han 0 (by rw [smul_zero]; exact zero_mem_openCube), ?_, fun y => ?_, ?_⟩
  · rw [show u 0 = evalX κ (ε⁻¹ • (0 : Point)) from rfl, smul_zero]
    exact EikonalData.evalX_fixed_zero hκ
  · have hk : DifferentiableAt ℝ (evalX κ) (ε⁻¹ • (0 : Point)) := by
      rw [smul_zero]
      exact (analyticAt_evalX κ zero_mem_openCube).differentiableAt
    have hlin : HasFDerivAt (fun z : Point => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ Point) 0 :=
      (hasFDerivAt_id (0 : Point)).const_smul ε⁻¹
    have hd := hk.hasFDerivAt.comp (0 : Point) hlin
    change fderiv ℝ (evalX κ ∘ (fun z : Point => ε⁻¹ • z)) 0 y = _
    rw [hd.fderiv, smul_zero, ContinuousLinearMap.comp_apply, EikonalData.fderiv_fixed_zero hf]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  · have ht : Tendsto (fun z : Point => ε⁻¹ • z) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using (show Continuous (fun z : Point => ε⁻¹ • z) by fun_prop).tendsto 0
    filter_upwards [ht.eventually (openCube_mem_nhds zero_mem_openCube),
      N.identities, N.hΩ.eventually_analyticAt] with z hz hi hΩ
    refine ⟨han z hz, hΩ, ?_⟩
    have hg := geometric_dilate he hz hD (by rwa [smul_inv_smul₀ he])
    have eq := undilate_eqn he hz hD hg hκ hf
    rw [smul_inv_smul₀ he] at eq
    exact eq


theorem vanishes_zero (k : ℕ) : Vanishes k (fun _ => 0) := by
  intro n hn x
  cases n <;> simp

/-- The exact compact Schwarzschild metric realizes the pre-dilation hypotheses. -/
theorem schwarzschild_normal :
    NormalData radS (fun _ => 1) (fun _ => 0) (schwGinv (1 / 10)) where
  hΩ := by
    rw [← show evalX (sElem 1) = radS from funext evalX_sElem]
    exact analyticAt_evalX _ zero_mem_openCube
  hQ := analyticAt_const
  hB := fun _ => analyticAt_const
  hH := fun a b => by
    apply (analyticAt_evalX (curvedHI a b) zero_mem_openCube).congr
    filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
    exact evalX_curvedHI (inBox_of_open hx) a b
  jetΩ := by simpa using vanishes_zero 3
  jetQ := by simpa using vanishes_zero 2
  jetB := fun _ => vanishes_zero 2
  H0 := by simp [schwGinv, radS]
  identities := by
    filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
    have h := curvedEikonal_geometric hx
    simpa only [EikonalData.GeometricAt, curvedEikonal, evalX_curvedHI (inBox_of_open hx),
      evalX_sElem, show evalX (sElem 1) = radS from funext evalX_sElem,
      evalX_one, evalX_zero_elem, Pi.zero_apply] using h

/-- A curved solution for any prescribed differential, with no bound on its size. -/
theorem schwarzschild_eikonal (v : Point) :
    ∃ κ : Point → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
      (∀ y, fderiv ℝ κ 0 y = ∑ a, v a * y a) ∧
      ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℝ κ x ∧
        EikonalAt radS (schwGinv (1 / 10)) κ x := by
  obtain ⟨κ, h, h0, hd, hp⟩ := schwarzschild_normal.exists_eikonal v
  exact ⟨κ, h, h0, hd, hp.mono fun _ hx => ⟨hx.1, hx.2.2⟩⟩

end

end StationaryEnds.Eikonal
