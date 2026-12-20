module

public import StationaryEnds.VacuumEnd.RadialShiftDecay

/-!
# The geometry of a stationary time section

The induced metric is the spatial block of the spacetime metric. In particular
it differs from the observer rest metric by `-V α ⊗ α`. With future unit normal
covector `-dt / √(-g⁰⁰)` and sign convention `Kᵢⱼ = g(n, ∇ᵢ ∂ⱼ)`, the second
fundamental form is `-Γ⁰ᵢⱼ / √(-g⁰⁰)`. All inverses are literal matrix inverses.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Matrix Filter Topology Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

abbrev SpaceTime := (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ

/-- The inclusion of a constant-time hypersurface. -/
noncomputable def event (t : ℝ) (y : E3) : Fin 4 → ℝ := Fin.cons t (WithLp.ofLp y)

/-- The metric induced by `g` on `t = const`. -/
noncomputable def slice (g : SpaceTime) (t : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (g (event t y)).submatrix Fin.succ Fin.succ

/-- The second fundamental form with the future normal and negative Lie derivative sign. -/
noncomputable def second (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  -christoffel g (fun p => (g p)⁻¹) 0 i.succ j.succ (event t y) /
    √(-(g (event t y))⁻¹ 0 0)

/-- The ADM momentum integrand before contraction with the Euclidean normal. -/
noncomputable def traceReversed (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  second g t i j y - (∑ a, ∑ b, (slice g t y)⁻¹ a b * second g t a b y) * slice g t y i j

theorem spat_event (t : ℝ) (y : E3) : spat (event t y) = WithLp.ofLp y := by
  funext i
  simp [spat, event]

theorem slice_apply (g : SpaceTime) (t : ℝ) (y : E3) (i j : Fin 3) :
    slice g t y i j = g (event t y) i.succ j.succ := rfl

theorem slice_undil (ρ : ℝ) (U : Pot2) (α : E3 → E3 →L[ℝ] ℝ) (t : ℝ)
    (i j : Fin 3) (y : E3) :
    slice (undilMetric4 ρ U α) t y i j = restMetric ρ U i j y -
      undilV ρ U (WithLp.ofLp y) * α y (EuclideanSpace.single i 1) *
        α y (EuclideanSpace.single j 1) := by
  simp only [slice_apply, undilMetric4, stat4, spat_event, stationaryMetric4D_succ_succ,
    restMetric, shiftComp, WithLp.toLp_ofLp]

/-- A stationary field with a signed mass term on the given time section and a
quadratically decaying mixed block. These rates are derived below for the vacuum lift. -/
structure StationaryFalloff (m : ℝ) (g : SpaceTime) (t : ℝ) : Prop where
  stationary : ∀ p, g p = g (event t (toLpL (spat p)))
  symmetric : ∀ᶠ y in infinity, (g (event t y))ᵀ = g (event t y)
  time : Scaled 2 (fun y => g (event t y) 0 0 + (1 - 2 * m / ‖y‖))
  mixed : ∀ j : Fin 3, Scaled 2 (fun y => g (event t y) 0 j.succ)
  space : ∀ i j : Fin 3, Scaled 2 (fun y => slice g t y i j -
    (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)

/-! ### Smooth profiles for inverse metrics -/

namespace Scaled

theorem congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}
    {f g : E3 → F} (hf : Scaled p f) (h : f =ᶠ[infinity] g) : Scaled p g := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  obtain ⟨R, hR, hfg⟩ := eventually_iff.mp h
  have hsub : scDom (min r R⁻¹) ⊆ scDom r := fun _ hq =>
    lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right (min_le_left _ _) (eucR_nonneg _))
  refine ⟨min r R⁻¹, H, lt_min hr (by positivity), hH.mono hsub, fun μ hμ z hz => ?_⟩
  rw [← he μ hμ z (hsub hz), hfg]
  have hμz : |μ| < R⁻¹ * eucR z :=
    lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right (min_le_right _ _) (eucR_nonneg _))
  rw [abs_of_pos hμ, lt_inv_mul_iff₀ hR, mul_comm] at hμz
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ), toLpL_apply,
    norm_toLp_eq_eucR, lt_inv_mul_iff₀ hμ]

theorem sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {p : ℕ} {f : ι → E3 → F}
    (hf : ∀ i, Scaled p (f i)) : Scaled p (fun y => ∑ i, f i y) := by
  have hz : Scaled p (0 : E3 → F) :=
    ⟨1, fun _ => 0, one_pos, contDiffOn_const, fun _ _ _ _ => by simp⟩
  have hs := Finset.sum_induction (s := Finset.univ) f (Scaled p)
    (fun _ _ ha hb => ha.add hb) hz (fun i _ => hf i)
  simpa only [← Finset.sum_apply] using hs

theorem prod {ι : Type*} [Fintype ι] {f : ι → E3 → ℝ}
    (hf : ∀ i, Scaled 0 (f i)) : Scaled 0 (fun y => ∏ i, f i y) := by
  have hp := Finset.prod_induction (s := Finset.univ) f (Scaled 0)
    (fun _ _ ha hb => ha.mul hb) (Scaled.const 1) (fun i _ => hf i)
  simpa only [← Finset.prod_apply] using hp

/-- Compose with a smooth function near a positive limit. A cutoff keeps the
auxiliary profile positive even on the negative inverse-radius branch. -/
theorem comp_pos {φ : ℝ → ℝ} {u : E3 → ℝ} {c : ℝ} (hu : Scaled 0 u)
    (ht : Tendsto u infinity (𝓝 c)) (hc : 0 < c)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) : Scaled 0 (fun y => φ (u y)) := by
  let b : ContDiffBump c := ⟨c / 2, c, half_pos hc, half_lt_self hc⟩
  let θ := fun x => c + b x * (x - c)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hpos (x : ℝ) : 0 < θ x := by
    by_cases hx : b x = 0
    · simpa only [θ, hx, zero_mul, add_zero] using hc
    have hd : dist x c < c := Metric.mem_ball.mp (b.support_eq ▸ hx)
    rw [Real.dist_eq, abs_lt] at hd
    change 0 < c + b x * (x - c)
    nlinarith [mul_pos (lt_of_le_of_ne b.nonneg (Ne.symm hx))
      (show 0 < x by linarith), mul_le_mul_of_nonneg_right (b.le_one (x := x)) hc.le]
  have hcomp : ContDiff ℝ ∞ (fun x => φ (θ x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hφ.contDiffAt (isOpen_Ioi.mem_nhds (hpos x))).comp x hθ.contDiffAt
  have hs : Scaled 0 (fun y => φ (θ (u y))) := by
    obtain ⟨r, H, hr, hH, he⟩ := hu
    refine ⟨r, fun q => φ (θ (H q)), hr, hcomp.comp_contDiffOn hH, fun μ hμ z hz => ?_⟩
    simp only [he μ hμ z hz, pow_zero, one_smul]
  apply hs.congr
  filter_upwards [ht (Metric.closedBall_mem_nhds _ b.rIn_pos)] with y hy
  simp [θ, b.one_of_mem_closedBall hy]

theorem inv {u : E3 → ℝ} {c : ℝ} (hu : Scaled 0 u)
    (ht : Tendsto u infinity (𝓝 c)) (hc : c ≠ 0) : Scaled 0 (fun y => (u y)⁻¹) := by
  have hi : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun x hx => (show (0 : ℝ) < x from hx).ne')
  rcases hc.lt_or_gt with h | h
  · simpa using (hu.neg.comp_pos ht.neg (neg_pos.mpr h) hi).neg
  · exact hu.comp_pos ht h hi

theorem det {n : ℕ} {A : E3 → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Scaled 0 (fun y => A y i j)) :
    Scaled 0 (fun y => (A y).det) := by
  simp_rw [Matrix.det_apply']
  apply Scaled.sum
  intro σ
  apply Scaled.mul (m := 0) (Scaled.const _)
  exact Scaled.prod (f := fun i y => A y (σ i) i) (fun i => h (σ i) i)

theorem matrix_inv {n : ℕ} {A : E3 → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Scaled 0 (fun y => A y i j)) (ht : Tendsto A infinity (𝓝 B))
    (hB : IsUnit B.det) (i j : Fin n) :
    Scaled 0 (fun y => (A y)⁻¹ i j) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  have hinv := (Scaled.det h).inv ((continuous_id.matrix_det.tendsto B).comp ht) hB.ne_zero
  apply hinv.mul (m := 0)
  apply Scaled.det
  intro k l
  by_cases hk : k = j
  · simp only [hk, Matrix.updateRow_self]; exact Scaled.const _
  · simp only [Matrix.updateRow_ne hk]; exact h k l

end Scaled

namespace StationaryFalloff

variable {m t : ℝ} {g : SpaceTime} (h : StationaryFalloff m g t)

include h

theorem time_limit : Tendsto (fun y => g (event t y) 0 0) infinity (𝓝 (-1)) := by
  have hc := (scaled_coulomb (2 * m)).decays.tendsToZero one_pos
  have hs := h.time.decays.tendsToZero (by decide)
  simpa using hs.sub (hc.const_sub 1)

theorem slice_limit : Tendsto (slice g t) infinity (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hc := (scaled_coulomb (2 * m)).decays.tendsToZero one_pos
  have hs := (h.space i j).decays.tendsToZero (by decide)
  simpa using hs.add ((hc.const_add 1).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))

theorem metric_limit : Tendsto (fun y => g (event t y)) infinity (𝓝 eta4) := by
  refine tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun ν => ?_
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact h.time_limit
  · rw [eta4, blk4_zero_succ]
    exact (h.mixed j).decays.tendsToZero (by decide)
  · rw [eta4, blk4_succ_zero]
    refine ((h.mixed i).decays.tendsToZero (by decide)).congr' ?_
    filter_upwards [h.symmetric] with y hy
    exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i.succ 0) hy
  · rw [eta4, blk4_succ_succ]
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.slice_limit i) j

omit h in
private theorem eta_eq : eta4 = timeRev := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta4, blk4, timeRev]

omit h in
private theorem inverse_cont {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) :
    ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  obtain ⟨u, hu⟩ := hA
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

theorem inverse_limit : Tendsto (fun y => (g (event t y))⁻¹) infinity (𝓝 eta4) := by
  have ht := h.metric_limit
  rw [eta_eq] at ht ⊢
  have hi := (inverse_cont isUnit_det_timeRev).tendsto.comp ht
  simpa only [Function.comp_def, timeRev_inv] using hi

theorem inverse_slice_limit : Tendsto (fun y => (slice g t y)⁻¹) infinity (𝓝 1) := by
  have hi := (inverse_cont (A := (1 : Matrix (Fin 3) (Fin 3) ℝ)) (by simp)).tendsto.comp
    h.slice_limit
  simpa only [Function.comp_def, inv_one] using hi

theorem spacelike : ∀ᶠ y in infinity, (slice g t y).PosDef := by
  have hclose : ∀ᶠ y in infinity, ∀ i j : Fin 3,
      |slice g t y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.slice_limit i) j
    filter_upwards [Metric.tendsto_nhds.mp ht (1 / 6) (by norm_num)] with y hy
    exact (Real.dist_eq _ _ ▸ hy.le)
  filter_upwards [h.symmetric, hclose] with y hy hclose'
  refine posDef_of_near_one ?_ hclose'
  ext i j
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i.succ j.succ) hy

theorem nondegenerate : ∀ᶠ y in infinity, IsUnit (g (event t y)).det := by
  have hn : eta4.det ≠ 0 := by rw [eta_eq]; exact isUnit_det_timeRev.ne_zero
  have ht := (continuous_id.matrix_det.tendsto eta4).comp h.metric_limit
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hn)] with y hy
  exact isUnit_iff_ne_zero.mpr hy

theorem timelike : ∀ᶠ y in infinity, (g (event t y))⁻¹ 0 0 < 0 := by
  have ht : Tendsto (fun y => (g (event t y))⁻¹ 0 0) infinity (𝓝 (-1)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.inverse_limit 0) 0
  exact ht.eventually (gt_mem_nhds (by norm_num))

/-- The mass term and every derivative of the induced metric remainder. -/
theorem slice_decay (i j : Fin 3) (n : ℕ) :
    Decays (2 + n) (iteratedFDeriv ℝ n (fun y => slice g t y i j -
      (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) :=
  (h.space i j).all_orders n

theorem slice_scaled (i j : Fin 3) : Scaled 0 (fun y => slice g t y i j) := by
  have hc := ((Scaled.const (1 : ℝ)).add ((scaled_coulomb (2 * m)).weaken (Nat.zero_le _))).mul
    (Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
  simpa using ((h.space i j).weaken (Nat.zero_le _)).add hc

/-- Signed ADM mass through the actual slice. -/
theorem energy : Tendsto (admFlux (fun i j y => slice g t y i j)) atTop (𝓝 m) := by
  let d := fun (i j : Fin 3) (y : E3) => slice g t y i j -
    (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  have hdec : ∀ i j, Decays 3 (fderiv ℝ (d i j)) := fun i j => (h.space i j).derivative.decays
  unfold Decays at hdec
  choose C hC hC' using hdec
  have h₁ : ∀ᶠ y in infinity, ∀ i j, ‖fderiv ℝ (d i j) y‖ ≤ C i j / ‖y‖ ^ 3 :=
    eventually_all.mpr fun i => eventually_all.mpr (hC' i)
  have h₂ : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (d i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.space i j).smooth
  obtain ⟨R, hR, htail⟩ := eventually_iff.mp (h₁.and h₂)
  refine adm_flux_limit (R₀ := R) (h := d) (C := ∑ i, ∑ j, C i j) hR.le
    (fun i j y _ => ?_) (fun i j y hy => ?_) (fun i j y hy => ?_)
  · simp only [d, Matrix.one_apply]; ring
  · exact (((htail y hy).2 i j).of_le (by simp)).contDiffWithinAt
  · have hbd : C i j ≤ ∑ i, ∑ j, C i j :=
      (Finset.single_le_sum (f := C i) (fun k _ => hC i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l => ∑ k, C l k)
          (fun l _ => Finset.sum_nonneg fun k _ => hC l k) (Finset.mem_univ i))
    exact ((htail y hy).1 i j).trans (div_le_div_of_nonneg_right hbd (by positivity))

omit h in
private theorem inverse_mixed_eq {y : E3} (hg : IsUnit (g (event t y)).det)
    (hk : IsUnit (slice g t y).det) (j : Fin 3) :
    (g (event t y))⁻¹ 0 j.succ = ∑ a : Fin 3,
      (-(g (event t y))⁻¹ 0 0 * g (event t y) 0 a.succ) * (slice g t y)⁻¹ a j := by
  let w : Fin 3 → ℝ := fun i => (g (event t y))⁻¹ 0 i.succ
  let u : Fin 3 → ℝ := fun i => -(g (event t y))⁻¹ 0 0 * g (event t y) 0 i.succ
  have hw : w ᵥ* (slice g t y) = u := by
    funext i
    have H := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 i.succ)
      (Matrix.nonsing_inv_mul _ hg)
    simp only [Matrix.mul_apply, Matrix.one_apply, ite_eq_right (Ne.symm (Fin.succ_ne_zero i))] at H
    rw [Fin.sum_univ_succ] at H
    change ∑ a : Fin 3, w a * slice g t y a i = u i
    simp only [w, u, slice_apply]
    linarith
  have hw' : w = u ᵥ* (slice g t y)⁻¹ := by
    rw [← hw, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hk, Matrix.vecMul_one]
  exact congrFun hw' j

theorem metric_scaled (μ ν : Fin 4) : Scaled 0 (fun y => g (event t y) μ ν) := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · have hc := (Scaled.const (1 : ℝ)).sub ((scaled_coulomb (2 * m)).weaken (Nat.zero_le _))
    simpa using (h.time.weaken (Nat.zero_le _)).sub hc
  · exact (h.mixed j).weaken (Nat.zero_le _)
  · apply ((h.mixed i).weaken (Nat.zero_le _)).congr
    filter_upwards [h.symmetric] with y hy
    exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i.succ 0) hy
  · exact h.slice_scaled i j

theorem inverse_scaled (μ ν : Fin 4) : Scaled 0 (fun y => (g (event t y))⁻¹ μ ν) :=
  Scaled.matrix_inv h.metric_scaled h.metric_limit (by rw [eta_eq]; exact isUnit_det_timeRev) μ ν

theorem inverse_slice_scaled (i j : Fin 3) : Scaled 0 (fun y => (slice g t y)⁻¹ i j) :=
  Scaled.matrix_inv h.slice_scaled h.slice_limit (by simp) i j

theorem inverse_mixed (j : Fin 3) : Scaled 2 (fun y => (g (event t y))⁻¹ 0 j.succ) := by
  have hsum : Scaled 2 (fun y => ∑ a : Fin 3,
      (-(g (event t y))⁻¹ 0 0 * g (event t y) 0 a.succ) * (slice g t y)⁻¹ a j) :=
    Scaled.sum (f := fun a y =>
      (-(g (event t y))⁻¹ 0 0 * g (event t y) 0 a.succ) * (slice g t y)⁻¹ a j) fun a =>
      ((h.inverse_scaled 0 0).neg.mul (h.mixed a)).mul (h.inverse_slice_scaled a j)
  apply hsum.congr
  filter_upwards [h.nondegenerate, h.spacelike] with y hg hk
  exact (inverse_mixed_eq hg (isUnit_iff_ne_zero.mpr hk.det_pos.ne') j).symm

theorem lapse_scaled : Scaled 0 (fun y => (√(-(g (event t y))⁻¹ 0 0))⁻¹) := by
  have ht : Tendsto (fun y => (g (event t y))⁻¹ 0 0) infinity (𝓝 (-1)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.inverse_limit 0) 0
  refine (h.inverse_scaled 0 0).neg.comp_pos (φ := fun x => (√x)⁻¹) ht.neg (by norm_num) ?_
  exact (contDiffOn_id.sqrt (fun x hx => (show (0 : ℝ) < x from hx).ne')).inv
    (fun _ hx => (Real.sqrt_pos.mpr hx).ne')

end StationaryFalloff

/-! ### Decay from the exact monopole and the radial shift -/

section Lift

open XSpace

variable {U : Pot2} {ρ m r₀ : ℝ} {α : E3 → E3 →L[ℝ] ℝ}

theorem scaled_V (hV : Scaled 2 (fun y => undilV ρ U (WithLp.ofLp y) - (1 - 2 * m / ‖y‖))) :
    Scaled 0 (fun y => undilV ρ U (WithLp.ofLp y)) := by
  have hc := (Scaled.const (1 : ℝ)).sub ((scaled_coulomb (2 * m)).weaken (Nat.zero_le _))
  simpa using (hV.weaken (Nat.zero_le _)).add hc

/-- The difference from the observer metric is fourth order, with fifth-order derivative. -/
theorem slice_sub_rest (hV : Scaled 0 (fun y => undilV ρ U (WithLp.ofLp y)))
    (hα : Scaled 2 α) (t : ℝ) (i j : Fin 3) :
    Scaled 4 (fun y => slice (undilMetric4 ρ U α) t y i j - restMetric ρ U i j y) := by
  have ha (k : Fin 3) : Scaled 2 (fun y => α y (EuclideanSpace.single k 1)) :=
    hα.map (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))
  simpa only [slice_undil, sub_sub_cancel_left] using ((hV.mul (ha i)).mul (ha j)).neg

theorem lift_falloff (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4)
    (hρ : 0 < ρ) (hm : evalX U.1 0 = ρ * m) (hα : Scaled 2 α)
    (hsym : ∀ᶠ y in infinity, (undilGamma ρ U (WithLp.ofLp y))ᵀ =
      undilGamma ρ U (WithLp.ofLp y)) (t : ℝ) :
    StationaryFalloff m (undilMetric4 ρ U α) t := by
  have hV := scaled_norm_remainder hD hr hρ hm
  have hV₀ := scaled_V hV
  refine ⟨fun p => ?_, ?_, ?_, fun j => ?_, fun i j => ?_⟩
  · simp only [undilMetric4, stat4, spat_event, toLpL_apply]
  · filter_upwards [hsym] with y hy
    simp only [undilMetric4, stat4, spat_event]
    exact stationaryMetric4D_transpose hy
  · simp only [undilMetric4, stat4, spat_event, stationaryMetric4D_zero_zero]
    simpa only [neg_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using hV.neg
  · simp only [undilMetric4, stat4, spat_event, stationaryMetric4D_zero_succ, shiftComp,
      WithLp.toLp_ofLp]
    exact hV₀.neg.mul (hα.map (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)))
  · have hdiff := (slice_sub_rest hV₀ hα t i j).weaken (show 2 ≤ 4 by decide)
    simpa only [sub_add_sub_cancel] using
      hdiff.add (scaled_rest_remainder hD hr hρ hm i j)

end Lift

end StationaryEnds.ADM
