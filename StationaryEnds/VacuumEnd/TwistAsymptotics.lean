module

public import StationaryEnds.VacuumEnd.PhysicalTwist

/-!
# Asymptotics of the physical twist form

With `y = μ⁻¹ z`, `|z| = 1`, the twist form is `F(y) = μ² F̂₁(μ, z)` with `F̂₁` jointly smooth on
the compact set `[0, r₀/2] × S²`, and `F(y) = μ³ F̂₂(μ, z)` when `J₀ = 0`.

* `twistForm_decay_of_J0_zero`: `‖F(y)‖ ≤ K ‖y‖⁻³` when `u_J(0) = 0`;
* `scaledClosedForm_twist`: the twist form and its rescaling `twistScE3` form a
  `ScaledClosedForm` on `{‖y‖ > R}` (`J₀ = 0`);
* `twMatSc_zero`: at `μ = 0` the scaled form is the Dirac monopole `-2 u_J(0) ⟨z, u × v⟩`;
* `twistForm_monopole`: `|F(y)(u, v) + 2 u_J(0) ⟨y, u × v⟩ ‖y‖⁻³| ≤ K ‖y‖⁻³ ‖u‖ ‖v‖`, by the
  mean value inequality in `μ` on `[0, r₀/2] × S²`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

section Asymptotics

/-- The Euclidean unit sphere `|z| = 1` of `ℝ³`. -/
def unitSph : Set (Fin 3 → ℝ) := {z | eucR z = 1}

theorem isCompact_unitSph : IsCompact unitSph := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_eucR continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_eucR z).trans (le_of_eq hz)

variable {U : Pot2} {r₀ : ℝ}

/-- The compact parameter set `[0, r₀/2] × S²`. -/
noncomputable def paramSet (r₀ : ℝ) : Set (ℝ × (Fin 3 → ℝ)) := Icc (0 : ℝ) (r₀ / 2) ×ˢ unitSph

theorem isCompact_paramSet (r₀ : ℝ) : IsCompact (paramSet r₀) :=
  isCompact_Icc.prod isCompact_unitSph

theorem paramSet_subset (hr : 0 < r₀) : paramSet r₀ ⊆ scDom r₀ := fun q hq => by
  show |q.1| < r₀ * eucR q.2
  rw [hq.2, mul_one, abs_of_nonneg hq.1.1]; linarith [hq.1.2]

/-- The polar decomposition `y = μ⁻¹ z` with `μ = |y|⁻¹`, `|z| = 1`. -/
theorem polar_mem {y : Fin 3 → ℝ} (hr : 0 < r₀) (hy : 2 / r₀ < eucR y) :
    ((eucR y)⁻¹, (eucR y)⁻¹ • y) ∈ paramSet r₀ ∧ 0 < (eucR y)⁻¹ ∧
      ((eucR y)⁻¹)⁻¹ • ((eucR y)⁻¹ • y) = y := by
  have hy0 : 0 < eucR y := (div_pos two_pos hr).trans hy
  refine ⟨⟨⟨(inv_pos.2 hy0).le, ?_⟩, ?_⟩, inv_pos.2 hy0, ?_⟩
  · rw [inv_le_comm₀ hy0 (by positivity)]
    have : (r₀ / 2)⁻¹ = 2 / r₀ := by field_simp
    rw [this]; exact hy.le
  · show eucR ((eucR y)⁻¹ • y) = 1
    rw [eucR_smul, abs_inv, abs_of_pos hy0, inv_mul_cancel₀ hy0.ne']
  · rw [smul_smul, inv_inv, mul_inv_cancel₀ hy0.ne', one_smul]

theorem continuousOn_twMatSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {W : ℝ × (Fin 3 → ℝ) → ℝ}
    (hW : ∀ q ∈ scDom r₀, ContDiffAt ℝ ∞ W q) :
    ContDiffOn ℝ ∞ (fun q => matBil (twMatSc U W q)) (scDom r₀) := fun q hq =>
  (contDiffAt_twMatSc hD hq (hW q hq)).contDiffWithinAt

/-- **Decay of the twist form for `J₀ = 0`**: `‖F(y)‖ ≤ K ‖y‖⁻³` for `‖y‖ > 2/r₀`. -/
theorem twistForm_decay_of_J0_zero (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hJ0 : evalX U.2 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : E3, 2 / r₀ < ‖y‖ → ‖twistFormE3 U y‖ ≤ K / ‖y‖ ^ 3 := by
  have hc : ContinuousOn (fun q => matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2)) q))
      (paramSet r₀) :=
    ((continuousOn_twMatSc hD fun q hq => contDiffAt_w2Sc hD hq).continuousOn).mono
      (paramSet_subset hD.pos)
  obtain ⟨C, hC⟩ := (isCompact_paramSet r₀).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  rw [norm_eq_eucR_ofLp] at hy ⊢
  obtain ⟨hq, hμ, hyz⟩ := polar_mem hD.pos hy
  have hs := twistMat_scale_w2 hD hJ0 (paramSet_subset hD.pos hq) hμ
  simp only at hs
  rw [hyz] at hs
  have hy0 : 0 < eucR (WithLp.ofLp y) := (div_pos two_pos hD.pos).trans hy
  rw [twistFormE3, hs, matBil_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  calc (eucR (WithLp.ofLp y))⁻¹ * (eucR (WithLp.ofLp y))⁻¹ ^ 2 *
        ‖matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2))
          ((eucR (WithLp.ofLp y))⁻¹, (eucR (WithLp.ofLp y))⁻¹ • WithLp.ofLp y))‖
      ≤ (eucR (WithLp.ofLp y))⁻¹ * (eucR (WithLp.ofLp y))⁻¹ ^ 2 * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC _ hq).trans (le_max_left _ _)) (by positivity)
    _ = max C 0 / eucR (WithLp.ofLp y) ^ 3 := by field_simp

/-- **The twist form is a scaled closed form for `J₀ = 0`.** -/
theorem scaledClosedForm_twist (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hJ0 : evalX U.2 0 = 0) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 4)
    (hnear : ∀ x, eucR x < r₀ → ∀ i j, |gEv U x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6)
    {R K : ℝ} (hR4 : 4 ≤ R) (hRr : 2 / r₀ ≤ R) (hK : 0 ≤ K)
    (hdec : ∀ y : E3, 2 / r₀ < ‖y‖ → ‖twistFormE3 U y‖ ≤ K / ‖y‖ ^ 3) :
    ScaledClosedForm (twistFormE3 U) (twistScE3 U) R K := by
  have hD := compactData_U hU hr0 hr1 hnear
  have hinv : r₀⁻¹ < 2 / r₀ := by
    rw [div_eq_mul_inv]; linarith [inv_pos.2 hr0]
  have hext : ∀ y : E3, y ∈ exterior R → 2 / r₀ < ‖y‖ ∧ r₀⁻¹ < ‖y‖ ∧ 4 < ‖y‖ := fun y hy =>
    ⟨hRr.trans_lt hy, hinv.trans (hRr.trans_lt hy), hR4.trans_lt hy⟩
  refine ⟨by linarith, hK, ?_, twistFormE3_anti U, ?_, fun y hy => hdec y (hext y hy).1, ?_, ?_⟩
  · intro y hy
    exact ((contDiffAt_twistFormE3 hD (hext y hy).2.1).of_le (by simp)).contDiffWithinAt
  · intro y hy u v w
    obtain ⟨-, h1, h4⟩ := hext y hy
    rw [norm_eq_eucR_ofLp] at h1 h4
    have hM : ∀ i j, DifferentiableAt ℝ (fun x => twistMat U x i j) (WithLp.ofLp y) :=
      fun i j => (contDiffAt_twistMat hD h1 i j).differentiableAt (by simp)
    have hpos := kelvinMetric_posDef_of hU hr0 hnear h1
    have hcurl := exterior_twistForm_closed hU hlap h4 hpos
    have hcurl' : pd 0 (fun x => twistMat U x 1 2) (WithLp.ofLp y) +
        pd 1 (fun x => twistMat U x 2 0) (WithLp.ofLp y) +
        pd 2 (fun x => twistMat U x 0 1) (WithLp.ofLp y) = 0 := by
      simpa [twistCurl, twistMat] using hcurl
    have h := matBil_cyclic hM (twistMat_anti U) hcurl' u v w
    rwa [WithLp.toLp_ofLp] at h
  · intro p hp
    have hq : (p.2, WithLp.ofLp p.1) ∈ scDom r₀ := by
      show |p.2| < r₀ * eucR (WithLp.ofLp p.1)
      have h1 := (hext p.1 hp.1).1
      rw [norm_eq_eucR_ofLp, div_lt_iff₀ hr0] at h1
      have : |p.2| ≤ 1 := abs_le.2 ⟨by linarith [hp.2.1], hp.2.2⟩
      linarith
    have h := (contDiffAt_twMatSc hD hq (contDiffAt_w2Sc hD hq)).comp p
      (contDiffAt_snd.prodMk (ofLpL.contDiff.contDiffAt.comp p contDiffAt_fst))
    exact (h.of_le (by simp)).contDiffWithinAt
  · intro y hy s hs
    have hq : (s, WithLp.ofLp y) ∈ scDom r₀ := by
      show |s| < r₀ * eucR (WithLp.ofLp y)
      have h1 := (hext y hy).1
      rw [norm_eq_eucR_ofLp, div_lt_iff₀ hr0] at h1
      rw [abs_of_pos hs.1]; linarith [hs.2]
    have hsc := twistMat_scale_w2 hD hJ0 hq hs.1
    simp only at hsc
    have hs0 : s ≠ 0 := hs.1.ne'
    rw [twistFormE3, WithLp.ofLp_smul, hsc, matBil_smul, smul_smul, twistScE3]
    rw [show (s ^ 3)⁻¹ * (s * s ^ 2) = 1 by field_simp, one_smul]

/-! ### The monopole asymptotics for `J₀ ≠ 0` -/

theorem kq_zero (z : Fin 3 → ℝ) : kq (0, z) = 0 := by simp [kq]

theorem vSc_zero (uM uJ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : vSc uM uJ (0, z) = 1 := by
  simp [vSc, zSc, ernstV_zero]

theorem gamSc_zero {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hg : g 0 = 1) {z : Fin 3 → ℝ}
    (hz : z ≠ 0) : gamSc g (0, z) = 1 := by
  rw [gamSc, kq_zero, hg, Matrix.mul_one, reflMat_mul_self (radS_ne_zero_of_ne hz)]

theorem w1Sc_zero_fun (uM uJ : (Fin 3 → ℝ) → ℝ) :
    (fun z' => w1Sc uM uJ (0, z')) = fun z' => 2 * uJ 0 * (eucR z')⁻¹ := by
  funext z'
  rw [w1Sc, vSc_zero, sqrt_sqR_kelvin, kq_zero]
  ring

theorem eucR_eq_sqrt : eucR = fun y => √(sqR y) := funext fun y => by rw [eucR, radS_eq_sqR]

theorem pd_inv_eucR {z : Fin 3 → ℝ} (hz : z ≠ 0) (l : Fin 3) :
    pd l (fun z' => (eucR z')⁻¹) z = -(z l / eucR z ^ 3) := by
  have hd : DifferentiableAt ℝ eucR z := by
    rw [eucR_eq_sqrt]; exact (contDiffAt_rad hz (k := 1)).differentiableAt (by simp)
  have hne : eucR z ≠ 0 := (eucR_pos_iff.2 hz).ne'
  have h2 : pd l eucR z = z l / eucR z := by rw [eucR_eq_sqrt, pd_rad hz l]
  rw [pd_inv_fun hd hne, h2]
  field_simp

/-- **The scaled twist form at `μ = 0` is the Dirac monopole** `-2 u_J(0) ⟨z, u × v⟩` on the unit
sphere. -/
theorem matBil_twMatSc_zero (U : Pot2) {z : Fin 3 → ℝ} (hz : z ∈ unitSph) (u v : E3) :
    matBil (twMatSc U (w1Sc (evalX U.1) (evalX U.2)) (0, z)) u v =
      -2 * evalX U.2 0 * triple (WithLp.toLp 2 z) u v := by
  have hz1 : eucR z = 1 := hz
  have hz0 : z ≠ 0 := eucR_pos_iff.1 (by rw [hz1]; exact one_pos)
  have hpd : ∀ l, pd l (fun z' => w1Sc (evalX U.1) (evalX U.2) (0, z')) z =
      -2 * evalX U.2 0 * z l := fun l => by
    have hdi : DifferentiableAt ℝ (fun z' => (eucR z')⁻¹) z := by
      have hd : DifferentiableAt ℝ eucR z := by
        rw [eucR_eq_sqrt]; exact (contDiffAt_rad hz0 (k := 1)).differentiableAt (by simp)
      exact hd.inv (eucR_pos_iff.2 hz0).ne'
    rw [w1Sc_zero_fun, pd_const_mul hdi, pd_inv_eucR hz0, hz1]
    ring
  have hg := gamSc_zero (gEv_zero (U := U)) hz0
  have hgi := gamSc_zero (g := fun x => (gEv U x)⁻¹) (by simp [gEv_zero (U := U)]) hz0
  simp only [matBil_apply, twMatSc, Matrix.of_apply, twSc, hg, hgi, hpd, vSc_zero,
    Matrix.det_one, Real.sqrt_one, one_pow, inv_one, one_mul, Matrix.one_apply, levi_eq,
    Fin.sum_univ_three, triple]
  simp
  ring

theorem triple_smul (c : ℝ) (y u v : E3) : triple (c • y) u v = c * triple y u v := by
  simp only [triple, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Monopole asymptotics of the twist form**: with `c = -2 u_J(0)`,
`|F(y)(u, v) - c ⟨y, u × v⟩ ‖y‖⁻³| ≤ K ‖y‖⁻³ ‖u‖ ‖v‖` for `‖y‖ > 2/r₀`. -/
theorem twistForm_monopole (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : E3, 2 / r₀ < ‖y‖ → ∀ u v : E3,
      |twistFormE3 U y u v - (-2 * evalX U.2 0) / ‖y‖ ^ 3 * triple y u v| ≤
        K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by
  set Φ := fun q => matBil (twMatSc U (w1Sc (evalX U.1) (evalX U.2)) q) with hΦ
  have hsm : ContDiffOn ℝ ∞ Φ (scDom r₀) :=
    continuousOn_twMatSc hD fun q hq => contDiffAt_w1Sc_U hD hq
  have hfc : ContinuousOn (fderiv ℝ Φ) (scDom r₀) :=
    hsm.continuousOn_fderiv_of_isOpen (isOpen_scDom r₀) (by simp)
  obtain ⟨L, hL⟩ := (isCompact_paramSet r₀).exists_bound_of_continuousOn
    (hfc.mono (paramSet_subset hD.pos))
  have hlip : ∀ q ∈ paramSet r₀, ‖Φ q - Φ (0, q.2)‖ ≤ max L 0 * q.1 := by
    intro q hq
    have hseg : ∀ t ∈ Icc (0 : ℝ) (r₀ / 2), (t, q.2) ∈ paramSet r₀ := fun t ht => ⟨ht, hq.2⟩
    have hderiv : ∀ t ∈ Icc (0 : ℝ) (r₀ / 2), HasDerivWithinAt (fun t => Φ (t, q.2))
        (fderiv ℝ Φ (t, q.2) ((1 : ℝ), (0 : Fin 3 → ℝ))) (Icc 0 (r₀ / 2)) t := fun t ht => by
      have hd : DifferentiableAt ℝ Φ (t, q.2) :=
        (hsm.contDiffAt ((isOpen_scDom r₀).mem_nhds
          (paramSet_subset hD.pos (hseg t ht)))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : Fin 3 → ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t q.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt t h1).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico (0 : ℝ) (r₀ / 2),
        ‖fderiv ℝ Φ (t, q.2) ((1 : ℝ), (0 : Fin 3 → ℝ))‖ ≤ max L 0 := fun t ht => by
      have h := hL _ (hseg t (Ico_subset_Icc_self ht))
      have hn : ‖((1 : ℝ), (0 : Fin 3 → ℝ))‖ = 1 := by simp [Prod.norm_def]
      calc ‖fderiv ℝ Φ (t, q.2) ((1 : ℝ), (0 : Fin 3 → ℝ))‖
          ≤ ‖fderiv ℝ Φ (t, q.2)‖ * ‖((1 : ℝ), (0 : Fin 3 → ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max L 0 := by rw [hn, mul_one]; exact h.trans (le_max_left _ _)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound q.1 hq.1
    simpa using h
  refine ⟨max L 0, le_max_right _ _, fun y hy u v => ?_⟩
  rw [norm_eq_eucR_ofLp] at hy ⊢
  obtain ⟨hq, hμ, hyz⟩ := polar_mem hD.pos hy
  have hy0 : 0 < eucR (WithLp.ofLp y) := (div_pos two_pos hD.pos).trans hy
  set μ := (eucR (WithLp.ofLp y))⁻¹ with hμdef
  set z := μ • WithLp.ofLp y with hzdef
  have hs := twistMat_scale_w1 hD (paramSet_subset hD.pos hq) hμ
  simp only at hs
  rw [hyz] at hs
  have hF : twistFormE3 U y = (μ * μ) • Φ (μ, z) := by rw [twistFormE3, hs, matBil_smul]
  have hT0 := matBil_twMatSc_zero U hq.2 u v
  have hzy : WithLp.toLp 2 z = μ • y := by rw [hzdef, WithLp.toLp_smul, WithLp.toLp_ofLp]
  have hmono : (-2 * evalX U.2 0) / eucR (WithLp.ofLp y) ^ 3 * triple y u v =
      (μ * μ) * Φ (0, z) u v := by
    simp only [hΦ]
    rw [hT0, hzy, triple_smul, hμdef]
    field_simp
  have hdiff : |Φ (μ, z) u v - Φ (0, z) u v| ≤ max L 0 * μ * (‖u‖ * ‖v‖) := by
    have h1 := ContinuousLinearMap.le_opNorm₂ (Φ (μ, z) - Φ (0, z)) u v
    rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs] at h1
    calc |Φ (μ, z) u v - Φ (0, z) u v| ≤ ‖Φ (μ, z) - Φ (0, z)‖ * ‖u‖ * ‖v‖ := h1
      _ ≤ max L 0 * μ * ‖u‖ * ‖v‖ := by
          gcongr; exact hlip (μ, z) hq
      _ = max L 0 * μ * (‖u‖ * ‖v‖) := by ring
  rw [hF, hmono, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (by positivity)]
  calc μ * μ * |Φ (μ, z) u v - Φ (0, z) u v| ≤ μ * μ * (max L 0 * μ * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = max L 0 / eucR (WithLp.ofLp y) ^ 3 * (‖u‖ * ‖v‖) := by rw [hμdef]; field_simp

end Asymptotics

end StationaryEnds
