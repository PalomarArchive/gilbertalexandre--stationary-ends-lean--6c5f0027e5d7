module

public import StationaryEnds.EikonalGerms
public import StationaryEnds.UnrestrictedUniqueness

/-!
# Uniqueness of the analytic radius germ

If two analytic solutions of the rescaled eikonal equation have the same value zero and
the same differential at the origin, their difference `w` starts in degree two. For `n ≥ 2`
the equation improves `w = O(rⁿ)` to `(E-1)w = O(rⁿ⁺¹)`. Inverting on the degree-`n` Taylor
term then shows that `w` vanishes to all orders. This proof takes place on actual functions
and allows arbitrary analytic competitors, independent of any choice of lift to `X₁`.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Unrestricted

noncomputable section

variable {Ω Q u w : Point → ℝ} {B : Point → Point} {H : Point → Mat}

theorem vanishes_iff_isO {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) {k : ℕ} :
    Vanishes k f ↔ IsO f k := by
  rw [isO_iff_jets hf]
  constructor
  · obtain ⟨P, r, hp⟩ := hf
    intro hv n hn
    apply (iteratedFDeriv_eq_zero_iff_diag hp n).mpr
    intro x
    have h := hv n hn x
    rw [← hp.factorial_smul, ← Nat.cast_smul_eq_nsmul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast n.factorial_ne_zero)
  · intro hz n hn x
    rw [hz n hn]
    rfl

theorem isO_two_of_zero_jet {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : ∀ i, pd i f 0 = 0) : IsO f 2 := by
  rw [isO_iff_jets hf]
  intro k hk
  ext m
  interval_cases k
  · rw [iteratedFDeriv_zero_apply, hz]; rfl
  · rw [iteratedFDeriv_one_apply, fderiv_eq_zero_of_pd hd]; rfl

theorem analyticAt_radS : AnalyticAt ℝ radS 0 := by
  rw [← show evalX (sElem 1) = radS from funext evalX_sElem]
  exact analyticAt_evalX _ zero_mem_openCube

theorem NormalData.Ω_order (N : NormalData Ω Q B H) : IsO Ω 2 := by
  have h := (vanishes_iff_isO (N.hΩ.sub analyticAt_radS)).mp N.jetΩ
  have hr : IsO radS 2 := isO_sqR.congr (Eventually.of_forall fun x => (radS_eq_sum x).symm)
  exact ((h.mono (by decide : 2 ≤ 3)).add hr).congr
    (Eventually.of_forall fun x => by simp)

/-- In the chart the nonlinear first-order terms are `B·∇u + Ω/4 |du|²`. -/
def lower (Ω : Point → ℝ) (B : Point → Point) (H : Point → Mat)
    (u : Point → ℝ) (x : Point) : ℝ :=
  (∑ a, B x a * pd a u x) +
    1 / 4 * (Ω x * ∑ a, ∑ b, H x a b * (pd a u x * pd b u x))

private theorem lower_diff (N : NormalData Ω Q B H)
    (hu : AnalyticAt ℝ u 0) (hw : AnalyticAt ℝ w 0)
    {n : ℕ} (hd : IsO (fun x => u x - w x) (n + 1)) :
    IsO (fun x => lower Ω B H u x - lower Ω B H w x) (n + 2) := by
  have hp := pair_pd hu hw hd
  have hB : ∀ a, PairO (fun x => B x a) (fun x => B x a) 2 (n + 2) :=
    fun a => PairO.same ((vanishes_iff_isO (N.hB a)).mp (N.jetB a)) _
  have hH : ∀ a b, PairO (fun x => H x a b) (fun x => H x a b) 0 n :=
    fun a b => PairO.same (isO_zero_of_continuousAt (N.hH a b).continuousAt) _
  apply PairO.diff (m := 2)
  apply PairO.add
  · apply PairO.sum
    intro a _
    exact (hB a).mul (hp a) (by omega) (by omega)
  · apply PairO.const_mul
    refine (PairO.same N.Ω_order (n + 2)).mul (m' := 0) (d' := n) ?_ (by omega) (by omega)
    apply PairO.sum
    intro a _
    apply PairO.sum
    intro b _
    exact (hH a b).mul ((hp a).mul (hp b) (e := n) (by omega) (by omega)) (by omega) (by omega)

private theorem exp_diff (hu : AnalyticAt ℝ u 0) (hw : AnalyticAt ℝ w 0)
    (hu0 : u 0 = 0) (hw0 : w 0 = 0)
    {n : ℕ} (hd : IsO (fun x => u x - w x) (n + 1)) :
    IsO (fun x => Real.exp (u x) - Real.exp (w x) - (u x - w x)) (n + 2) := by
  let f := fun x => u x - w x
  have he : IsO (fun x => Real.exp (w x) - 1) 1 :=
    isO_one_of_eq_zero (hw.rexp.sub analyticAt_const) (by simp [hw0])
  have hre : IsO (fun x => Real.exp (f x) - 1 - f x) (n + 2) := by
    have heq : (fun x => Real.exp (f x) - 1 - f x) =O[𝓝 (0 : Point)] (fun x => f x * f x) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hlim : Tendsto (fun x => ‖f x‖) (𝓝 0) (𝓝 0) := by
        simpa [f, hu0, hw0] using ((hu.sub hw).continuousAt.norm.tendsto)
      filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one)] with x hx
      rw [one_mul, norm_mul, ← sq]
      exact Real.norm_exp_sub_one_sub_id_le hx
    exact heq.trans ((hd.mul hd).mono (by omega : n + 2 ≤ n + 1 + (n + 1)))
  have hr := (isO_zero_of_continuousAt hw.rexp.continuousAt).mul hre
  refine ((hr.mono (by omega : n + 2 ≤ 0 + (n + 2))).add
    ((he.mul hd).mono (by omega))).congr ?_
  filter_upwards with x
  simp only [f, Real.exp_sub, Function.comp_apply]
  have hne := (Real.exp_pos (w x)).ne'
  field_simp
  ring


private theorem scaled_square (x a b : Point) (H : Mat) (W : ℝ) (B : Point)
    (hb : ∀ i, 1 / 2 * ∑ j, H i j * a j = x i + B i)
    (hs : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, H i j * ((b i * W + a i) * (b j * W + a j)) =
    (∑ i, ∑ j, H i j * (a i * a j)) +
    4 * W * ((∑ i, x i * b i) + (∑ i, B i * b i) +
      1 / 4 * (W * ∑ i, ∑ j, H i j * (b i * b j))) := by
  have hcross : ∑ i, ∑ j, H i j * (b i * a j) =
      2 * ((∑ i, x i * b i) + ∑ i, B i * b i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = b i * ∑ j, H i j * a j := by
           rw [Finset.mul_sum]
           exact Finset.sum_congr rfl fun j _ => by ring
         _ = _ := by linear_combination 2 * b i * hb i
  have hcross' : ∑ i, ∑ j, H i j * (a i * b j) =
      ∑ i, ∑ j, H i j * (b i * a j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i, mul_comm (a j)]
  calc _ = (∑ i, ∑ j, H i j * (a i * a j)) +
            W * (∑ i, ∑ j, H i j * (a i * b j)) +
            W * (∑ i, ∑ j, H i j * (b i * a j)) +
            W ^ 2 * (∑ i, ∑ j, H i j * (b i * b j)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
       _ = _ := by rw [hcross', hcross]; ring

private theorem NormalData.euler (N : NormalData Ω Q B H)
    (hu : AnalyticAt ℝ u 0) (hΩ : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x)
    (h : ∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H u x) (hu0 : u 0 = 0) :
    ∀ᶠ x in 𝓝 (0 : Point), eulerF u x = Real.exp (u x) - Q x - lower Ω B H u x := by
  have hz : Q 0 = 1 := by
    have hq := N.jetQ 0 (by decide) 0
    rw [iteratedFDeriv_zero_apply] at hq
    linarith
  have h0 : Ω 0 = 0 := by
    have ho := N.jetΩ 0 (by decide) 0
    simpa [radS] using ho
  have hB : ∀ a, B 0 a = 0 := fun a => by
    simpa using N.jetB a 0 (by decide) 0
  have hΩ' : ∀ᶠ x in 𝓝 (0 : Point), x ≠ 0 → 0 < Ω x :=
    eventually_nhdsWithin_iff.mp hΩ
  filter_upwards [N.identities, h, hu.eventually_analyticAt, N.hΩ.eventually_analyticAt, hΩ']
    with x hI hx hu' hw' hpos
  by_cases hzero : x = 0
  · subst x
    simp [eulerF, lower, hu0, h0, hB, hz]
  obtain ⟨hq, hb, hs⟩ := hI
  have hne := (hpos hzero).ne'
  have hd : ∀ i, pdiff (fun y => Real.exp (u y) * Ω y) x i =
      Real.exp (u x) * (pd i u x * Ω x + pd i Ω x) := by
    intro i
    have huD := hu'.differentiableAt
    have hwD := hw'.differentiableAt
    rw [pdiff_eq_pd_of_differentiableAt (show DifferentiableAt ℝ (fun y => Real.exp (u y) * Ω y) x from huD.exp.mul hwD),
      pd_mul huD.exp hwD, pd_of_hasFDerivAt huD.hasFDerivAt.exp]
    simp only [pd, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [pdiff_eq_pd_of_differentiableAt hw'.differentiableAt] at hq hb
  have hmul (i j : Fin 3) (a b : ℝ) :
      Real.exp (-(2 * u x)) * H x i j * (Real.exp (u x) * a * (Real.exp (u x) * b)) =
      H x i j * (a * b) := by
    rw [Real.exp_neg, two_mul, Real.exp_add]
    have hne' := (Real.exp_pos (u x)).ne'
    field_simp
  simp only [EikonalAt, hd, hmul] at hx
  rw [scaled_square x (fun i => pd i Ω x) (fun i => pd i u x) (H x) (Ω x) (B x) hb hs,
      ← hq] at hx
  rw [eulerF, lower]
  apply mul_left_cancel₀ (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) hne)
  linear_combination hx


/-- The prescribed differential fixes the analytic solution germ. -/
theorem NormalData.unique_eikonal (N : NormalData Ω Q B H)
    (hΩ : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x)
    (hu : AnalyticAt ℝ u 0) (hw : AnalyticAt ℝ w 0)
    (hu0 : u 0 = 0) (hw0 : w 0 = 0) (hd : fderiv ℝ u 0 = fderiv ℝ w 0)
    (hpu : ∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H u x)
    (hpw : ∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H w x) : u =ᶠ[𝓝 0] w := by
  have hf : AnalyticAt ℝ (fun x => u x - w x) 0 := hu.sub hw
  have hall (k : ℕ) : IsO (fun x => u x - w x) (k + 2) := by
    induction k with
    | zero =>
      refine isO_two_of_zero_jet hf (by simp [hu0, hw0]) ?_
      intro i
      rw [pd_sub hu.differentiableAt hw.differentiableAt]
      simp [pd, hd]
    | succ k ih =>
      have he : IsO (fun x => eulerF (fun y => u y - w y) x - (u x - w x)) (k + 3) := by
        refine ((exp_diff hu hw hu0 hw0 ih).sub (lower_diff N hu hw ih)).congr ?_
        filter_upwards [eulerF_sub_eventually hu hw, N.euler hu hΩ hpu hu0, N.euler hw hΩ hpw hw0]
          with x h h₁ h₂
        rw [h, h₁, h₂]
        ring
      refine isO_succ_of_euler hf (by omega : 2 ≤ k + 2) ih ?_
      exact (isO_eulerF ((analyticAt_eulerF hf).sub hf) he).congr
        (eulerF_sub_eventually (analyticAt_eulerF hf) hf)
  have hz := eventuallyEq_zero_of_isO_all hf (fun n => (hall n).mono (by omega))
  exact hz.mono fun _ hh => sub_eq_zero.mp hh

/-- Analytic existence and uniqueness up to germ equality, with no smallness condition on v. -/
theorem NormalData.eikonal_germ (N : NormalData Ω Q B H)
    (hΩ : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x) (v : Point) :
    ∃ κ : Point → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
    (∀ y, fderiv ℝ κ 0 y = ∑ a, v a * y a) ∧
    (∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H κ x) ∧
    ∀ w : Point → ℝ, AnalyticAt ℝ w 0 → w 0 = 0 →
      (∀ y, fderiv ℝ w 0 y = ∑ a, v a * y a) →
      (∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H w x) → w =ᶠ[𝓝 0] κ := by
  obtain ⟨κ, ha, hz, hd, hp⟩ := N.exists_eikonal v
  have h := hp.mono fun _ hi => hi.2.2
  refine ⟨κ, ha, hz, hd, h, fun w hw hw0 hw' he =>
    N.unique_eikonal hΩ hw ha hw0 hz ?_ he h⟩
  exact ContinuousLinearMap.ext fun y => (hw' y).trans (hd y).symm

theorem radS_pos {x : Point} (hx : x ≠ 0) : 0 < radS x := by
  refine (radS_nonneg x).lt_of_ne ?_
  intro h
  apply hx
  apply dotProduct_self_eq_zero.mp
  simpa [radS_eq_sum, sq, dotProduct] using h.symm

/-- Lemma 6 at the PDE level for compact Schwarzschild and an arbitrary initial covector. -/
theorem schwarzschild_eikonal_germ (v : Point) :
    ∃ κ : Point → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
    (∀ y, fderiv ℝ κ 0 y = ∑ a, v a * y a) ∧
    (∀ᶠ x in 𝓝 (0 : Point), EikonalAt radS (schwGinv (1 / 10)) κ x) ∧
    ∀ w : Point → ℝ, AnalyticAt ℝ w 0 → w 0 = 0 →
      (∀ y, fderiv ℝ w 0 y = ∑ a, v a * y a) →
      (∀ᶠ x in 𝓝 (0 : Point), EikonalAt radS (schwGinv (1 / 10)) w x) → w =ᶠ[𝓝 0] κ :=
  schwarzschild_normal.eikonal_germ
    (eventually_mem_nhdsWithin.mono fun _ h => radS_pos h) v

end

end StationaryEnds.Eikonal
