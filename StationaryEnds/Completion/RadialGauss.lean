module

public import StationaryEnds.Completion.StraightenedMetric

/-!
# Gauss lemma for the straightened exterior metric

In the new chart the radial Koszul equation first makes the speed of each
affine ray constant. Differentiating the resulting scalar identity shows
that the full radial pairing is constant along that ray. Both constants
are fixed by the asymptotic bounds.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {g : E3 → SpatialForm}

theorem radial_escape {x : E3} (hx : 0 < ‖x‖) :
    Tendsto (fun t : ℝ => t • x) atTop infinity := by
  rw [infinity, tendsto_comap_iff, Filter.tendsto_atTop]
  intro r
  filter_upwards [eventually_ge_atTop (r / ‖x‖), eventually_ge_atTop 0] with t ht ht'
  rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg ht']
  exact (div_le_iff₀ hx).mp ht

theorem radial_tail {P : E3 → Prop} (h : ∀ᶠ x in infinity, P x) :
    ∀ᶠ x in infinity, 0 < ‖x‖ ∧ ∀ s : ℝ, 1 / 2 < s → P (s • x) := by
  obtain ⟨r, hr, hP⟩ := ADM.eventually_iff.mp h
  filter_upwards [ADM.eventually_gt (2 * r)] with x hx
  refine ⟨by linarith, fun s hs => hP _ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  exact lt_of_lt_of_le (show r < 1 / 2 * ‖x‖ by linarith)
    (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))

theorem RadialKoszul.subtract_flat (h : RadialKoszul g) :
    RadialKoszul (fun x => g x - flatForm) := by
  filter_upwards [h] with x hx
  have hd := hx.1.hasFDerivAt.sub (hasFDerivAt_const (𝕜 := ℝ) flatForm x)
  refine ⟨hd.differentiableAt, fun u v => ?_, fun v => ?_⟩
  · simp only [sub_apply, hx.2.1 u v]
    exact congrArg (fun t => g x v u - t) (real_inner_comm v u)
  · have he : fderiv ℝ (fun x => g x - flatForm) x = fderiv ℝ g x - 0 := hd.fderiv
    rw [he, sub_zero]
    exact hx.2.2 v

/-- The speed defect on each ray vanishes. -/
theorem RadialKoszul.speed (h : RadialKoszul g) (ht : Tendsto g infinity (𝓝 0)) :
    ∀ᶠ x in infinity, g x x x = 0 := by
  filter_upwards [radial_tail h] with x hx
  let φ (s : ℝ) := g (s • x) x x
  have hl : Tendsto φ atTop (𝓝 0) := by
    have he : Continuous (fun D : SpatialForm => D x x) := by fun_prop
    exact (he.tendsto 0).comp (ht.comp (radial_escape hx.1))
  have hd (s : ℝ) (hs : 1 / 2 < s) : HasDerivAt φ 0 s := by
    have h₀ : s ≠ 0 := by linarith
    have h₁ : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have hy := hx.2 s hs
    have hg := hy.1.hasFDerivAt.comp_hasDerivAt (l := g) s h₁
    have h₂ := (hg.clm_apply (hasDerivAt_const s x)).clm_apply (hasDerivAt_const s x)
    have he := hy.2.2 x
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at he
    have hz : fderiv ℝ g (s • x) x x x = 0 := by
      apply mul_left_cancel₀ h₀
      apply mul_left_cancel₀ h₀
      linarith
    simp only [Function.comp_apply, map_zero, add_zero, hz] at h₂
    exact h₂
  simpa [φ] using eq_of_hasDerivAt_zero_of_tendsto hd hl 1 (by norm_num)

/-- A covector-valued function with vanishing radial derivative and limit
zero must vanish on a whole exterior. -/
theorem radial_covector_zero {b : E3 → E3 →L[ℝ] ℝ}
    (h : ∀ᶠ x in infinity, DifferentiableAt ℝ b x ∧ fderiv ℝ b x x = 0)
    (ht : Tendsto b infinity (𝓝 0)) : ∀ᶠ x in infinity, b x = 0 := by
  filter_upwards [radial_tail h] with x hx
  ext v
  let φ (s : ℝ) := b (s • x) v
  have hl : Tendsto φ atTop (𝓝 0) := by
    have he : Continuous (fun D : E3 →L[ℝ] ℝ => D v) := by fun_prop
    exact (he.tendsto 0).comp (ht.comp (radial_escape hx.1))
  have hd (s : ℝ) (hs : 1 / 2 < s) : HasDerivAt φ 0 s := by
    have h₀ : s ≠ 0 := by linarith
    have h₁ : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have hy := hx.2 s hs
    have hg := hy.1.hasFDerivAt.comp_hasDerivAt (l := b) s h₁
    have he := hy.2
    rw [map_smul] at he
    have hz := (smul_eq_zero.mp he).resolve_left h₀
    have h₂ := hg.clm_apply (hasDerivAt_const s v)
    simp only [hz, map_zero, zero_apply, add_zero] at h₂
    exact h₂
  simpa [φ] using eq_of_hasDerivAt_zero_of_tendsto hd hl 1 (by norm_num)

theorem RadialKoszul.gauss (h : RadialKoszul g)
    (ht : Tendsto g infinity (𝓝 0)) (ht' : Tendsto (fun x => g x x) infinity (𝓝 0)) :
    ∀ᶠ x in infinity, g x x = 0 := by
  apply radial_covector_zero _ ht'
  filter_upwards [h, eventually_local (h.speed ht)] with x hx he
  have hb := hx.1.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have hd := hb.clm_apply (hasFDerivAt_id x)
  have hz : HasFDerivAt (fun y => g y y y) (0 : E3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq he
  have he' : fderiv ℝ (fun y => g y y) x = _ := hb.fderiv
  refine ⟨hb.differentiableAt, ?_⟩
  rw [he']
  ext v
  have hv := DFunLike.congr_fun (hd.unique hz) v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, id_eq, zero_apply, hx.2.1 v x] at hv ⊢
  linarith [hx.2.2 v]

theorem radial_gauge_of_koszul {n : ℕ} (h : RadialKoszul g)
    (hb : Estimate cartesian n (-(3 / 2)) (fun x => g x - flatForm)) :
    ∀ᶠ x in infinity, ∀ v, g x x v = ⟪x, v⟫ := by
  have ht := hb.tendsToZero (by norm_num)
  have ht' := (hb.clm_apply (Estimate.cartesian_id n)).tendsToZero (by norm_num)
  filter_upwards [h.subtract_flat.gauss ht ht'] with x hx
  intro v
  exact sub_eq_zero.mp (DFunLike.congr_fun hx v)

/-- The transformed metric has the original decay and satisfies radial gauge. -/
theorem Straightens.transformed_geometry {γ : E3 → SpatialForm} {Γ : E3 → Acceleration}
    {n : ℕ} {w : E3 → E3} (h : Straightens (n + 2) Γ w)
    (hg : Estimate cartesian (n + 1) (-(3 / 2)) (fun x => γ x - flatForm))
    (hc : TailConnection γ Γ) :
    Estimate cartesian (n + 1) (-(3 / 2)) (fun x => pullForm γ (displaced w) x - flatForm) ∧
      ∀ᶠ x in infinity, ∀ v, pullForm γ (displaced w) x x v = ⟪x, v⟫ :=
  ⟨h.metric hg, radial_gauge_of_koszul (h.radial_koszul hg hc) (h.metric hg)⟩

end StationaryEnds.Completion
