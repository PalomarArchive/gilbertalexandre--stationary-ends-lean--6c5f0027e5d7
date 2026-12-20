module

public import StationaryEnds.MarkedOrbit

/-!
# Recovering moments from the spacetime metric in a common radial marking

The time-time and mixed coefficients recover the lapse and the shift up
to the exact change of time section. Equality of their exterior derivatives
then recovers dω by the invertible Hodge operator. Normalization at infinity
removes the remaining integration constant along each ray. We invert the
Hansen map to recover both compact germs and hence every moment.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix CoordinateHansen SectionChange XSpace
open scoped ContDiff

noncomputable section

abbrev infinity := comap eucR (atTop : Filter ℝ)

theorem eventually_iff {P : Space → Prop} :
    (∀ᶠ y in infinity, P y) ↔ ∃ R > 0, ∀ y, R < eucR y → P y := by
  constructor
  · intro h
    obtain ⟨R, hr⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _),
      fun y hy => hr _ ((le_max_left _ _).trans hy.le) y rfl⟩
  · rintro ⟨R, _, hr⟩
    exact (tendsto_comap.eventually (eventually_gt_atTop R)).mono hr

theorem eventually_radius (R : ℝ) : ∀ᶠ y in infinity, R < eucR y :=
  tendsto_comap.eventually (eventually_gt_atTop R)

namespace Orbit

theorem V_limit (P : Orbit) : Tendsto P.V infinity (𝓝 1) := by
  have h := (continuous_ernstV.tendsto (0, 0)).comp
    ((tendsto_kelvinPot P.analytic_mass.continuousAt).prodMk_nhds
      (tendsto_kelvinPot P.analytic_current.continuousAt))
  rw [ernstV_zero] at h
  exact h.congr fun y => (P.V_eq y).symm

theorem W_limit (P : Orbit) : Tendsto P.W infinity (𝓝 0) := by
  have ht := (P.V_limit.const_mul 2).mul (tendsto_kelvinPot P.analytic_current.continuousAt)
  rw [mul_zero] at ht
  refine ht.congr fun y => ?_
  rw [P.V_eq, P.W_eq]
  rfl

theorem W_diff (P : Orbit) : ∀ᶠ x in infinity, DifferentiableAt ℝ P.W x := by
  filter_upwards [eventually_radius 0, tendsto_kelvin.eventually (Metric.ball_mem_nhds 0 P.hr)]
    with x hx hm
  have hd := contDiffAt_ernstY (kelvin_ne_zero (eucR_pos_iff.mp hx))
    (P.sol.analytic_uM _ hm).contDiffAt (P.sol.analytic_uJ _ hm).contDiffAt
  have hy : ContDiffAt ℝ 2 (kelvinErnstY P.M P.J) x :=
    hd.comp x (contDiffAt_kelvin (radS_ne_zero_of_eucR_pos hx))
  exact (contDiffAt_ernstVf hy).2.differentiableAt (by norm_num)

theorem regular (P : Orbit) : ∀ᶠ y in infinity,
    P.γi y * P.γ y = 1 ∧ 0 < (P.γ y).det := by
  have hd := (Theorem1.analyticAt_det3 (P.sol.analyticAt_g P.hr)).continuousAt
  have hpos : 0 < (P.g 0).det := by rw [P.sol.g_zero, det_one]; norm_num
  filter_upwards [eventually_radius 0, tendsto_kelvin.eventually (hd.eventually (lt_mem_nhds hpos))]
    with y hy hm
  change 0 < (P.g (kelvin y)).det at hm
  have hs := radS_ne_zero_of_eucR_pos hy
  have hj := congrArg Matrix.det (reflMat_mul_self hs)
  rw [det_mul, det_one] at hj
  refine ⟨kelvinInv_mul_kelvinMetric hs (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.ne')),
    ?_⟩
  rw [γ, kelvinMetric, det_mul, det_mul, mul_right_comm, hj, one_mul]
  exact hm

theorem Hodge_injective {P Q : Orbit} {x : Space}
    (hinv : P.γi x * P.γ x = 1) (hinv' : Q.γi x * Q.γ x = 1)
    (hpos : 0 < (P.γ x).det) (hv : P.V x = Q.V x) (hg : P.γ x = Q.γ x)
    (ht : ∀ u v, P.twist (WithLp.toLp 2 x) u v = Q.twist (WithLp.toLp 2 x) u v) :
    ∀ i, pd i P.W x = pd i Q.W x := by
  have hi : P.γi x = Q.γi x := by
    rw [← hg] at hinv'
    calc _ = P.γi x * (P.γ x * Q.γi x) := by rw [mul_eq_one_comm.mp hinv', Matrix.mul_one]
         _ = _ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hc : √(P.γ x).det * (P.V x ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' (inv_ne_zero (pow_ne_zero _ (P.V_pos x).ne'))
  have he (i j : Fin 3) :
      ∑ k, ∑ l, levi i j k * P.γi x k l * pd l P.W x =
      ∑ k, ∑ l, levi i j k * P.γi x k l * pd l Q.W x := by
    have h := ht (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [twist, paperTwist, matBil_single, paperTwistMat, Matrix.of_apply, ← hg, ← hi,
      ← hv, neg_inj] at h
    exact mul_left_cancel₀ hc h
  have h : P.γi x *ᵥ (fun i => pd i P.W x) = P.γi x *ᵥ (fun i => pd i Q.W x) := by
    funext i
    fin_cases i
    · have e := he 1 2
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
    · have e := he 2 0
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
    · have e := he 0 1
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
  have hm := congrArg (fun v => P.γ x *ᵥ v) h
  simp only [mulVec_mulVec, mul_eq_one_comm.mp hinv, one_mulVec] at hm
  exact congrFun hm

end Orbit

/-- Equal gradients on a tail and a common limit at infinity determine the germ.
No decay rate of the gradients is needed. -/
theorem equal_of_gradient {f g : Space → ℝ} (hf : Tendsto f infinity (𝓝 0))
    (hg : Tendsto g infinity (𝓝 0)) (hd : ∀ᶠ x in infinity,
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧ fderiv ℝ f x = fderiv ℝ g x) :
    f =ᶠ[infinity] g := by
  obtain ⟨R, hR, he⟩ := eventually_iff.mp hd
  filter_upwards [eventually_radius R] with y hy
  let r := R / eucR y
  have hp := hR.trans hy
  have hr : r < 1 := (div_lt_one hp).mpr hy
  have hpos : 0 < r := div_pos hR hp
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hL (t) : L t = t • y := rfl
  have ht : Tendsto L atTop infinity := by
    refine tendsto_comap_iff.mpr ((tendsto_id.atTop_mul_const hp).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [Function.comp_apply, hL, eucR_smul, abs_of_pos ht]
  have hm (t) (ht : t ∈ Ioi r) : R < eucR (L t) := by
    rw [hL, eucR_smul, abs_of_pos (hpos.trans ht)]
    exact (div_lt_iff₀ hp).mp ht
  have hc (t) (ht : t ∈ Ioi r) :
      HasFDerivAt (f ∘ L) ((fderiv ℝ f (L t)).comp L) t ∧
      HasFDerivAt (g ∘ L) ((fderiv ℝ f (L t)).comp L) t := by
    obtain ⟨h₁, h₂, h₃⟩ := he _ (hm t ht)
    exact ⟨h₁.hasFDerivAt.comp _ L.hasFDerivAt,
      h₃.symm ▸ h₂.hasFDerivAt.comp _ L.hasFDerivAt⟩
  obtain ⟨c, hc'⟩ := isOpen_Ioi.exists_eq_add_of_fderiv_eq (convex_Ioi r).isPreconnected
    (fun t ht => (hc t ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hc t ht).2.differentiableAt.differentiableWithinAt)
    (fun t ht => (hc t ht).1.fderiv.trans (hc t ht).2.fderiv.symm)
  have hc0 : (0 : ℝ) = 0 + c := tendsto_nhds_unique_of_eventuallyEq (hf.comp ht)
    ((hg.comp ht).add_const c) ((eventually_gt_atTop r).mono hc')
  have hcz : c = 0 := by linarith
  simpa [hL, hcz] using hc' (show (1 : ℝ) ∈ Ioi r from hr)

/-- Read back a compact potential from its Kelvin field on a physical tail. -/
theorem kelvin_injective {u v : Space → ℝ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (he : kelvinPot u =ᶠ[infinity] kelvinPot v) : u =ᶠ[𝓝 0] v := by
  obtain ⟨R, hR, hh⟩ := eventually_iff.mp he
  have hsmall : ∀ᶠ x in 𝓝 (0 : Space), eucR x < R⁻¹ :=
    continuous_eucR.continuousAt.eventually (gt_mem_nhds (by simp [eucR, radS, hR]))
  have hpunct : u =ᶠ[𝓝[≠] 0] v := by
    filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with x hx hn
    have hp := eucR_pos_iff.mpr (show x ≠ 0 from hn)
    have hy : R < eucR (kelvin x) := by
      rw [eucR_kelvin]
      exact (lt_inv_comm₀ hR hp).mpr hx
    have hk : kelvin (kelvin x) = x := by
      rw [kelvin, radS_kelvin, inv_inv, kelvin, smul_smul,
        mul_inv_cancel₀ (radS_ne_zero_of_eucR_pos hp), one_smul]
    have h := hh (kelvin x) hy
    rw [kelvinPot, kelvinPot, hk] at h
    exact mul_left_cancel₀ (inv_ne_zero (hR.trans hy).ne') h
  have h0 := tendsto_nhds_unique_of_eventuallyEq hu.continuousWithinAt.tendsto
    hv.continuousWithinAt.tendsto hpunct
  filter_upwards [eventually_nhdsWithin_iff.mp hpunct] with x hx
  by_cases hn : x = 0
  · rwa [hn]
  · exact hx hn

namespace Representative

theorem recover_quotient {A B : Representative} (h : Equivalent A B) :
    ∀ᶠ x in infinity, A.orbit.V x = B.orbit.V x ∧ A.orbit.γ x = B.orbit.γ x ∧
      ∀ u v, A.orbit.twist (WithLp.toLp 2 x) u v = B.orbit.twist (WithLp.toLp 2 x) u v := by
  obtain ⟨s, hs, f, hf, hi⟩ := h
  let R := max s (max A.R B.R)
  have h₁ : A.R ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : B.R ≤ R := le_max_of_le_right (le_max_right _ _)
  have h₀ : s ≤ R := le_max_left _ _
  have hc := hf.mono (show exterior R ⊆ exterior (E := E3) s from fun _ hy => h₀.trans_lt hy)
  have hp (x) (hx : R < eucR x) := recover (V₁ := A.orbit.V) (V₂ := B.orbit.V)
    (α₁ := A.α) (α₂ := B.α) (γ₁ := A.orbit.γ) (γ₂ := B.orbit.γ)
    hi hf (h₀.trans_lt hx) (A.orbit.V_pos x).ne'
  have hd (y : E3) (hy : y ∈ exterior R) : fderiv ℝ f y = A.α y - B.α y := by
    have hxy : R < eucR (WithLp.ofLp y) := by
      rw [← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
      exact hy
    exact (hp (WithLp.ofLp y) hxy).2.2
  filter_upwards [eventually_radius R] with x hx
  refine ⟨(hp x hx).1, (hp x hx).2.1, ?_⟩
  intro u v
  rw [← A.primitive _ (toLp_mem_exterior (h₁.trans_lt hx)),
    ← B.primitive _ (toLp_mem_exterior (h₂.trans_lt hx))]
  exact curl_eq hc ((A.smooth_mono h₁).differentiableOn (by simp))
    ((B.smooth_mono h₂).differentiableOn (by simp)) hd _ (toLp_mem_exterior hx) u v

theorem recover_twist {A B : Representative} (h : Equivalent A B) :
    A.orbit.W =ᶠ[infinity] B.orbit.W := by
  apply equal_of_gradient A.orbit.W_limit B.orbit.W_limit
  filter_upwards [recover_quotient h, A.orbit.regular, B.orbit.regular, A.orbit.W_diff,
    B.orbit.W_diff] with x he hr hr' hd hd'
  refine ⟨hd, hd', ?_⟩
  have hj := Orbit.Hodge_injective hr.1 hr'.1 hr.2 he.1 he.2.1 he.2.2
  have hz : fderiv ℝ (fun y => A.orbit.W y - B.orbit.W y) x = 0 := by
    apply Unrestricted.fderiv_eq_zero_of_pd
    intro i
    rw [pd_sub hd hd', hj, sub_self]
  rw [fderiv_fun_sub hd hd'] at hz
  exact sub_eq_zero.mp hz

theorem moments_of_equivalent {A B : Representative} (h : Equivalent A B) :
    A.moments = B.moments := by
  have hk : ∀ᶠ x in infinity,
      kelvinPot A.orbit.M x = kelvinPot B.orbit.M x ∧
      kelvinPot A.orbit.J x = kelvinPot B.orbit.J x := by
    filter_upwards [recover_quotient h, recover_twist h] with x he hw
    have hv := he.1
    rw [Orbit.V_eq, Orbit.V_eq] at hv
    rw [Orbit.W_eq, Orbit.W_eq] at hw
    constructor
    · rw [← ernst_ZM_recover (kelvinPot A.orbit.M x) (kelvinPot A.orbit.J x), hv, hw,
        ernst_ZM_recover]
    · rw [← ernst_ZJ_recover (kelvinPot A.orbit.M x) (kelvinPot A.orbit.J x), hv, hw,
        ernst_ZJ_recover]
  have hm := kelvin_injective A.orbit.analytic_mass.continuousAt B.orbit.analytic_mass.continuousAt
    (hk.mono fun _ hx => hx.1)
  have hj := kelvin_injective A.orbit.analytic_current.continuousAt
    B.orbit.analytic_current.continuousAt (hk.mono fun _ hx => hx.2)
  obtain ⟨h₁, h₂⟩ := Orbit.moments_of_germs (P := A.orbit) (Q := B.orbit) hm hj
  exact Prod.ext h₁ h₂

/-- With a common radial frame and origin, moment lists coincide exactly when the
metrics are related on a full tail by a smooth change of time section. -/
theorem equivalent_iff {A B : Representative} : Equivalent A B ↔ A.moments = B.moments :=
  ⟨moments_of_equivalent, of_moments⟩

def sameGerm : Setoid Representative where
  r := Equivalent
  iseqv := ⟨fun _ => of_moments rfl, fun h => of_moments (moments_of_equivalent h).symm,
    fun h₁ h₂ => of_moments ((moments_of_equivalent h₁).trans (moments_of_equivalent h₂))⟩

end Representative

abbrev Germ := Quotient Representative.sameGerm

def moments : Germ → Moments × Moments :=
  Quotient.lift Representative.moments fun _ _ => Representative.moments_of_equivalent

theorem injective_moments : Function.Injective moments := by
  intro A B
  refine Quotient.inductionOn₂ A B ?_
  intro a b h
  exact Quotient.sound (Representative.of_moments (A := a) (B := b) h)

end

end StationaryEnds.Marked
