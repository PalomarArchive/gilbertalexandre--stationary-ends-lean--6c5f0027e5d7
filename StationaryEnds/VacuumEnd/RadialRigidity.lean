module

public import StationaryEnds.VacuumEnd.ConstructedChart

/-!
# Exact rigidity on radial tails with the same origin

Differentiating the radial gauge twice in the metric compatibility identity
eliminates the source terms in the radial geodesic equation. For the target
metric the radial cancellation holds in the direction of the image point.
The discrepancy from this direction is controlled by the displacement and
velocity errors. This proves the Grönwall estimate needed for equality on a
full tail, with an inner radius independent of the ray.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Matrix Filter Topology Set RiemannianAppendix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The radial gauge in Cartesian components. -/
def Radial (q : Coefficients) : Prop :=
  ∀ᶠ x in infinity, q (WithLp.ofLp x) *ᵥ WithLp.ofLp x = WithLp.ofLp x

theorem radial_form {q : Coefficients} (h : Radial q)
    (hs : ∀ᶠ x in infinity, (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x)) :
    ∀ᶠ x in infinity, ∀ᶠ y in 𝓝 x, ∀ v, form q y y v = matBil 1 y v := by
  apply eventually_local
  filter_upwards [h, hs] with y hy hsy
  have ho : operator q y y = y := by
    apply WithLp.ofLp_injective
    exact hy
  intro v
  rw [form_symm hsy, ← inner_operator, ho, form_identity, real_inner_comm]

section RadialDerivative

variable {q : Coefficients} {x : E3}

/-- Differentiated radial gauge, tested against a fixed vector. -/
theorem radial_derivative
    (hr : ∀ᶠ y in 𝓝 x, ∀ v, form q y y v = matBil 1 y v)
    (hd : DifferentiableAt ℝ (form q) x) (a b : E3) :
    fderiv ℝ (form q) x a x b = matBil 1 a b - form q x a b := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) (x := x)
  have hb := hasFDerivAt_const (𝕜 := ℝ) b x
  have h₁ := (hd.hasFDerivAt.clm_apply hi).clm_apply hb
  have h₂ := ((hasFDerivAt_const (𝕜 := ℝ) (matBil 1) x).clm_apply hi).clm_apply hb
  have he := h₁.unique (h₂.congr_of_eventuallyEq (hr.mono fun y hy => hy b))
  have he' := DFunLike.congr_fun he a
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.id_apply, id_eq] at he'
  linarith

theorem radial_vanish
    (hr : ∀ᶠ y in 𝓝 x, ∀ v, form q y y v = matBil 1 y v)
    (hd : DifferentiableAt ℝ (form q) x) (hs : ∀ v w, form q x v w = form q x w v)
    (t : ℝ) (w : E3) :
    fderiv ℝ (form q) x (t • x) (t • x) w = 0 ∧
    fderiv ℝ (form q) x w (t • x) (t • x) = 0 := by
  have h₁ := radial_derivative hr hd x w
  have h₂ := radial_derivative hr hd w x
  rw [hr.self_of_nhds w, sub_self] at h₁
  rw [hs w x, hr.self_of_nhds w, form_identity, form_identity, real_inner_comm, sub_self] at h₂
  simp only [map_smul, _root_.smul_apply, h₁, h₂, smul_zero, and_self]

end RadialDerivative

section Trilinear

private theorem abs_apply_le (D : E3 →L[ℝ] Bil3) (u v w : E3) :
    |D u v w| ≤ ‖D‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact ((D u).le_opNorm₂ v w).trans (by gcongr; exact D.le_opNorm u)

private theorem trilinear_radial_error (D : E3 →L[ℝ] Bil3) (u v w : E3)
    (h₁ : D v v w = 0) (h₂ : D w v v = 0) :
    |D u u w| ≤ ‖D‖ * (‖u‖ + ‖v‖) * ‖u - v‖ * ‖w‖ ∧
    |D w u u| ≤ ‖D‖ * (‖u‖ + ‖v‖) * ‖u - v‖ * ‖w‖ := by
  constructor
  · have he : D u u w = D (u - v) u w + D v (u - v) w := by
      rw [map_sub, _root_.sub_apply, _root_.sub_apply, map_sub, _root_.sub_apply, h₁]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (abs_apply_le D (u - v) u w)
      (abs_apply_le D v (u - v) w)).trans (by ring_nf; exact le_rfl))
  · have he : D w u u = D w (u - v) u + D w v (u - v) := by
      rw [map_sub, _root_.sub_apply, map_sub, h₂]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (abs_apply_le D w (u - v) u)
      (abs_apply_le D w v (u - v))).trans (by ring_nf; exact le_rfl))

end Trilinear

section Acceleration

variable {q q' : Coefficients} {F : E3 → E3} {x : E3}

/-- Radial geodesic comparison for an actual change of coordinates.
The target radial direction is `t • F x`. -/
theorem radial_acceleration
    (hr : ∀ᶠ y in 𝓝 x, ∀ v, form q y y v = matBil 1 y v)
    (hr' : ∀ᶠ y in 𝓝 (F x), ∀ v, form q' y y v = matBil 1 y v)
    (hg : RiemannianAppendix.MetricNear (form q) (1 / 4) x)
    (hh : RiemannianAppendix.MetricNear (form q') (1 / 4) (F x))
    (he : MetricIdentity (form q) (form q' ∘ F) F x) (hF : ContDiffAt ℝ 2 F x)
    (t : ℝ) :
    ‖fderiv ℝ (fderiv ℝ F) x (t • x) (t • x)‖ ≤
      3 * ‖fderiv ℝ (form q') (F x)‖ * (‖fderiv ℝ F x (t • x)‖ + ‖t • F x‖) *
        ‖fderiv ℝ F x (t • x) - t • F x‖ := by
  have hd := hF.differentiableAt (by norm_num)
  have hnorm := he.opNorm_of_quad hg.toQuadNear hh.toQuadNear
  have hh' : RiemannianAppendix.MetricNear (form q' ∘ F) (1 / 2) x := by
    refine ⟨⟨by norm_num, le_rfl, hh.symm, fun v => ?_⟩, hh.diff.comp x hd, ?_⟩
    · exact (hh.quad v).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    · rw [fderiv_comp x hh.diff hd]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hh.deriv hnorm (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hi : Function.Injective (fderiv ℝ F x) := by
    intro a b hab
    have h := (he.first hg hh' (a - b)).2
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hsur := LinearMap.surjective_of_injective (f := (fderiv ℝ F x).toLinearMap) hi
  let n := t • x
  let w := fderiv ℝ (fderiv ℝ F) x n n
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  obtain ⟨c, hc⟩ := hsur w
  change fderiv ℝ F x c = w at hc
  have hk := he.koszul hg hh' hF n n c
  unfold MetricIdentity.metricChange at hk
  rw [hc, fderiv_comp x hh.diff hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hc] at hk
  have hsrc := radial_vanish hr hg.diff hg.symm t c
  have htgt := radial_vanish hr' hh.diff hh.symm t w
  have ht := trilinear_radial_error (fderiv ℝ (form q') (F x))
    (fderiv ℝ F x n) (t • F x) w htgt.1 htgt.2
  have hl := (hh.toQuadNear.coercive w).1
  change 2 * form q' (F x) w w = _ at hk
  rw [show fderiv ℝ (form q) x n n c = 0 from hsrc.1,
    show fderiv ℝ (form q) x c n n = 0 from hsrc.2] at hk
  change ‖w‖ * ‖w‖ ≤ 3 * ‖fderiv ℝ (form q') (F x)‖ * (‖fderiv ℝ F x n‖ + ‖t • F x‖) *
    ‖fderiv ℝ F x n - t • F x‖ * ‖w‖
  linarith [(abs_le.mp ht.1).1, (abs_le.mp ht.2).2]

end Acceleration

namespace ExteriorIsometry

variable {q q' : Coefficients} {F G : E3 → E3} (h : ExteriorIsometry q q' F G)
  (ha : MetricFalloff 2 q) (hb : MetricFalloff 2 q')
  (hqa : ∀ᶠ x in infinity, (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x))
  (hqb : ∀ᶠ x in infinity, (q' (WithLp.ofLp x))ᵀ = q' (WithLp.ofLp x))
  (hra : Radial q) (hrb : Radial q')

include h ha hb hqa hqb hra hrb

/-- The radial Grönwall inequality for the deviation from a fixed linear map. -/
theorem radial_ode (O : E3 →L[ℝ] E3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in infinity, ∀ n : E3, ‖n‖ = 1 → ‖x‖⁻¹ • x = n →
      ‖fderiv ℝ (fderiv ℝ F) x n n‖ ≤ C *
        (‖F x - O x‖ / ‖x‖ ^ 4 + ‖fderiv ℝ F x n - O n‖ / ‖x‖ ^ 3) := by
  have hfirst : ∀ᶠ x in infinity, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ 2 := by
    filter_upwards [h.smooth, h.local_identity, ha.near hqa, h.sends.eventually
      (hb.near hqb)] with x hd hi hg hh
    exact ⟨hd.differentiableAt (by norm_num), hi.opNorm_of_quad hg.toQuadNear hh.toQuadNear⟩
  obtain ⟨D, hD, hd⟩ := hb.form_deriv.decays
  refine ⟨405 * D, by positivity, ?_⟩
  filter_upwards [h.local_identity, h.smooth, ha.near hqa, h.sends.eventually (hb.near hqb),
    h.sends.eventually hd, h.grows ha hb hqa hqb, eventually_gt 0, growth_of_derivative hfirst,
    radial_form hra hqa, h.sends.eventually (radial_form hrb hqb),
    hfirst] with x he hF hg hh ht hgrow hx hl hr hr' hdF
  intro n hn hnx
  have ha' := radial_acceleration hr hr' hg hh he hF ‖x‖⁻¹
  rw [hnx] at ha'
  have htg : ‖fderiv ℝ (form q') (F x)‖ ≤ D * 27 / ‖x‖ ^ 3 := by
    calc
      _ ≤ D / ‖F x‖ ^ 3 := ht
      _ ≤ D / ((1 / 3) * ‖x‖) ^ 3 := by gcongr
      _ = _ := by ring
  have hn' : ‖fderiv ℝ F x n‖ ≤ 2 := by
    simpa [hn] using ((fderiv ℝ F x).le_opNorm n).trans
      (mul_le_mul_of_nonneg_right hdF.2 (norm_nonneg _))
  have hf' : ‖‖x‖⁻¹ • F x‖ ≤ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_le_iff₀ hx, mul_comm]
    exact hl
  have herr : ‖fderiv ℝ F x n - ‖x‖⁻¹ • F x‖ ≤
      ‖fderiv ℝ F x n - O n‖ + ‖F x - O x‖ / ‖x‖ := by
    have heq : fderiv ℝ F x n - ‖x‖⁻¹ • F x =
        (fderiv ℝ F x n - O n) - ‖x‖⁻¹ • (F x - O x) := by
      rw [smul_sub, ← map_smul, hnx]
      abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_eq_div]
  refine ha'.trans ?_
  calc
    _ ≤ 3 * (D * 27 / ‖x‖ ^ 3) * (2 + 3) *
        (‖fderiv ℝ F x n - O n‖ + ‖F x - O x‖ / ‖x‖) := by gcongr
    _ = _ := by field_simp; ring


/-- If there is no asymptotic translation, the isometry equals its linear part on a tail. -/
theorem exact_of_decay {O : E3 →L[ℝ] E3}
    (hd : Decays 2 (fun x => fderiv ℝ F x - O))
    (hv : Decays 1 (fun x => F x - O x)) : F =ᶠ[infinity] O := by
  obtain ⟨C, hC, hode⟩ := h.radial_ode ha hb hqa hqb hra hrb O
  obtain ⟨A, _, hd'⟩ := hd
  obtain ⟨B, _, hv'⟩ := hv
  obtain ⟨r, hr, ht⟩ := eventually_iff.mp (h.smooth.and (hd'.and (hv'.and hode)))
  let T₀ := r + 1
  have hrT : r < T₀ := lt_add_one _
  have hT₀ := hr.trans hrT
  let T := T₀ + C + 1
  have hT : T₀ ≤ T := by unfold T; linarith
  have hTC : C < T ^ 2 := by unfold T; nlinarith [sq_nonneg (T₀ + C)]
  filter_upwards [eventually_gt T] with x hx
  have hx0 : 0 < ‖x‖ := hT₀.trans (hT.trans_lt hx)
  let n := ‖x‖⁻¹ • x
  have hn : ‖n‖ = 1 := by
    rw [show n = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hR (R : ℝ) (hR : T₀ ≤ R) : ‖R • n‖ = R := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (hT₀.trans_le hR)]
  have hfar (R : ℝ) (h : T₀ ≤ R) := ht (R • n) (by rw [hR R h]; exact hrT.trans_le h)
  let a := fun R : ℝ => F (R • n) - O (R • n)
  let a' := fun R : ℝ => fderiv ℝ F (R • n) n - O n
  let a'' := fun R : ℝ => fderiv ℝ (fderiv ℝ F) (R • n) n n
  have hline (R : ℝ) : HasDerivAt (fun s : ℝ => s • n) n R := by
    simpa using (hasDerivAt_id R).smul_const n
  have ha₁ (R : ℝ) (h : T₀ ≤ R) : HasDerivAt a (a' R) R :=
    (((hfar R h).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt R (hline R)).sub
      (O.hasFDerivAt.comp_hasDerivAt R (hline R))
  have ha₂ (R : ℝ) (h : T₀ ≤ R) : HasDerivAt a' (a'' R) R := by
    have hdf := ((hfar R h).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h₁ := hdf.hasFDerivAt.comp_hasDerivAt R (hline R)
    simpa [a', a''] using (h₁.clm_apply (hasDerivAt_const R n)).sub_const (O n)
  have hA (R : ℝ) (h : T₀ ≤ R) : ‖a R‖ ≤ max A B / R := by
    have hz := (hfar R h).2.2.1
    rw [hR R h, pow_one] at hz
    exact hz.trans (div_le_div_of_nonneg_right (le_max_right _ _) (hT₀.trans_le h).le)
  have hB (R : ℝ) (h : T₀ ≤ R) : ‖a' R‖ ≤ max A B / R ^ 2 := by
    have hz := (hfar R h).2.1
    rw [hR R h] at hz
    have h₁ := (fderiv ℝ F (R • n) - O).le_opNorm n
    rw [hn, mul_one] at h₁
    exact h₁.trans (hz.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have hode' (R : ℝ) (h : T₀ ≤ R) :
      ‖a'' R‖ ≤ C * (‖a R‖ / R ^ 4 + ‖a' R‖ / R ^ 3) := by
    have hz := (hfar R h).2.2.2 n hn (by rw [hR R h, inv_smul_smul₀ (hT₀.trans_le h).ne'])
    rwa [hR R h] at hz
  have hz := radial_gronwall_uniqueness hT₀ hC ha₁ ha₂ hA hB hode' hT hTC ‖x‖ hx.le
  simpa [a, n, smul_inv_smul₀ hx0.ne'] using sub_eq_zero.mp hz

end ExteriorIsometry

/-- A consequence of the orthogonal linear part of the chart transition. -/
theorem norm_of_orthogonal {O : E3 →L[ℝ] E3} (ho : O.adjoint ∘L O = 1) (v : E3) :
    ‖O v‖ = ‖v‖ := by
  have he : O.adjoint (O v) = v := DFunLike.congr_fun ho v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, he,
    real_inner_self_eq_norm_sq]

/-- An origin-preserving transition has no translation term. Testing a ray
in the direction of the putative translation suffices. -/
theorem translation_zero {F : E3 → E3} {O : E3 →L[ℝ] E3} {c : E3}
    (ho : O.adjoint ∘L O = 1) (hv : Decays 1 (fun x => F x - (O x + c)))
    (hm : Tendsto (fun x => ‖F x‖ - ‖x‖) infinity (𝓝 0)) : c = 0 := by
  by_contra hc
  have hc₀ := norm_pos_iff.mpr hc
  have hi : Function.Injective O := by
    intro x y he
    have h := norm_of_orthogonal ho (x - y)
    rw [map_sub, he, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)
  obtain ⟨v, hv'⟩ := LinearMap.surjective_of_injective (f := O.toLinearMap) hi c
  change O v = c at hv'
  have he : ‖v‖ = ‖c‖ := by rw [← norm_of_orthogonal ho v, hv']
  have h₁ := Metric.tendsto_nhds.mp (hv.tendsToZero one_pos) (‖c‖ / 3) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp hm (‖c‖ / 3) (by positivity)
  obtain ⟨R, hR, hh⟩ := eventually_iff.mp (h₁.and h₂)
  let t := R / ‖c‖ + 1
  have ht : 0 < t := by unfold t; positivity
  have htv : ‖t • v‖ = t * ‖c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, he]
  have htc : ‖O (t • v) + c‖ = (t + 1) * ‖c‖ := by
    rw [map_smul, hv', show t • c + c = (t + 1) • c by rw [add_smul t (1 : ℝ) c, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hfar : R < ‖t • v‖ := by
    rw [htv, show t = _ from rfl, add_mul, div_mul_cancel₀ _ hc₀.ne', one_mul]
    linarith
  obtain ⟨ha, hb⟩ := hh _ hfar
  rw [dist_zero_right, norm_sub_rev] at ha
  rw [dist_zero_right, Real.norm_eq_abs] at hb
  linarith [(norm_sub_norm_le (O (t • v) + c) (F (t • v))).trans_lt ha, (abs_lt.mp hb).2]

/-- Exact rotation or reflection on equally centered radial ends. -/
theorem ExteriorIsometry.marked_rigid {q q' : Coefficients} {F G : E3 → E3}
    (h : ExteriorIsometry q q' F G) (ha : MetricFalloff 2 q) (hb : MetricFalloff 2 q')
    (hqa : ∀ᶠ x in infinity, (q (WithLp.ofLp x))ᵀ = q (WithLp.ofLp x))
    (hqb : ∀ᶠ x in infinity, (q' (WithLp.ofLp x))ᵀ = q' (WithLp.ofLp x))
    (hra : Radial q) (hrb : Radial q')
    (hm : Tendsto (fun x => ‖F x‖ - ‖x‖) infinity (𝓝 0)) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ F =ᶠ[infinity] O := by
  obtain ⟨O, ho, c, hd, hv⟩ := h.rigid ha hb hqa hqb
  rw [translation_zero ho hv hm] at hv
  exact ⟨O, ho, h.exact_of_decay ha hb hqa hqb hra hrb hd (by simpa only [add_zero] using hv)⟩

/-- The ordinary marked-origin condition on the defining factors implies zero
radial shift at infinity. In Kelvin coordinates, `Ω = 1/R²`. -/
theorem marked_radius {F : E3 → E3} {κ : Coord → ℝ}
    (h₀ : κ 0 = 0) (hκ : HasFDerivAt (𝕜 := ℝ) κ 0 0)
    (he : ∀ᶠ x in infinity, (‖F x‖ ^ 2)⁻¹ =
      Real.exp (κ (kelvin (WithLp.ofLp x))) * (‖x‖ ^ 2)⁻¹) :
    Tendsto (fun x => ‖F x‖ - ‖x‖) infinity (𝓝 0) := by
  let f := fun z => Real.exp ((-1 / 2) * κ z)
  have hf : HasFDerivAt (𝕜 := ℝ) f 0 0 := by
    simpa [f] using (hκ.const_mul (-1 / 2)).exp
  have hK : Tendsto (fun y : E3 => kelvin (WithLp.ofLp y)) infinity (𝓝 0) :=
    tendsto_kelvin.comp (show Tendsto ofLpL infinity (comap eucR atTop) by
      rw [tendsto_comap_iff]
      simpa only [infinity, Function.comp_def, ofLpL_apply, ← norm_eq_eucR_ofLp] using
        (tendsto_comap : Tendsto (fun y : E3 => ‖y‖) infinity atTop))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he, eventually_gt 0, hK.eventually (hf.isLittleO.def (half_pos hε))]
    with x hx hx0 hsmall
  let z := kelvin (WithLp.ofLp x)
  have heq : ‖F x‖ = f z * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
    have hinv := congrArg (fun t : ℝ => t⁻¹) hx
    simp only [inv_inv, mul_inv, ← Real.exp_neg] at hinv
    rw [hinv, mul_pow, show f z ^ 2 = Real.exp (-κ z) by
      dsimp only [f]
      rw [sq, ← Real.exp_add]
      congr 1
      ring]
  have hbound : ‖f z - 1‖ ≤ ε / 2 * ‖x‖⁻¹ := by
    have hsmall' : ‖f z - 1‖ ≤ ε / 2 * ‖z‖ := by simpa [f, z, h₀] using hsmall
    exact hsmall'.trans (mul_le_mul_of_nonneg_left
      (by rw [norm_eq_eucR_ofLp]; exact norm_kelvin_le _) (half_pos hε).le)
  rw [dist_zero_right, heq, ← sub_one_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ε / 2 * ‖x‖⁻¹ * ‖x‖ := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The transition between orbit charts of two constructed ends with the same
origin agrees with a single orthogonal map throughout a smaller full tail. -/
theorem marked_constructed_transition {ρ σ m m' : ℝ} {U W : Pot2} {A B : Tensor 1}
    {F G : E3 → E3} {κ : Coord → ℝ}
    (hU : ‖U‖ ≤ delta0) (hW : ‖W‖ ≤ delta0) (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : RadialAsymptotics ρ U m A) (h' : RadialAsymptotics σ W m' B)
    (he : ExteriorIsometry (undilGamma ρ U) (undilGamma σ W) F G)
    (h₀ : κ 0 = 0) (hκ : HasFDerivAt (𝕜 := ℝ) κ 0 0)
    (hk : ∀ᶠ x in infinity, (‖F x‖ ^ 2)⁻¹ =
      Real.exp (κ (kelvin (WithLp.ofLp x))) * (‖x‖ ^ 2)⁻¹) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ F =ᶠ[infinity] O := by
  refine he.marked_rigid h.orbit h'.orbit
    (Eventually.of_forall fun y => undilGamma_symmetric hU ρ (WithLp.ofLp y))
    (Eventually.of_forall fun y => undilGamma_symmetric hW σ (WithLp.ofLp y))
    ?_ ?_ (marked_radius h₀ hκ hk)
  · exact (eventually_gt _).mono fun x hx => orbit_radial hU hρ (by rwa [← norm_eq_eucR_ofLp])
  · exact (eventually_gt _).mono fun x hx => orbit_radial hW hσ (by rwa [← norm_eq_eucR_ofLp])

end StationaryEnds.ADM
