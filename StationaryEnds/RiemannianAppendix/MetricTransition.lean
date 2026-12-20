module

public import StationaryEnds.RiemannianAppendix.AnnularPropagation

/-!
# First and second derivatives of an annular transition

Both coordinate metrics are pulled back from the same physical tensor.
The identity between the metrics controls the linear part. Differentiating
that identity and taking the three cyclic combinations controls the entire
second derivative, without estimating derivatives of the distance function.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


/-- A continuous bilinear form on model `ℝ³`. -/
abbrev Bil3 := E3 →L[ℝ] E3 →L[ℝ] ℝ

/-- Quadratic closeness at a point. -/
structure QuadNear (g : Bil3) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε ≤ 1 / 2
  symm : ∀ v w, g v w = g w v
  quad : ∀ v, |g v v - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2

namespace QuadNear

variable {g h : Bil3} {ε δ : ℝ}

theorem coercive (hg : QuadNear g ε) (v : E3) :
    ‖v‖ ^ 2 / 2 ≤ g v v ∧ g v v ≤ 3 / 2 * ‖v‖ ^ 2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (hg.quad v)
  have h3 := mul_le_mul_of_nonneg_right hg.small (sq_nonneg ‖v‖)
  constructor <;> linarith

theorem linear_bounds (hg : QuadNear g ε) (hh : QuadNear h δ) {L : E3 →L[ℝ] E3}
    (e : ∀ v, g v v = h (L v) (L v)) (v : E3) :
    ‖L v‖ ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * ‖L v‖ := by
  obtain ⟨h1,h2⟩ := hg.coercive v
  obtain ⟨h3,h4⟩ := hh.coercive (L v)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith [e v, sq_nonneg ‖v‖]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith [e v, sq_nonneg ‖L v‖]

theorem linear_error (hg : QuadNear g ε) (hh : QuadNear h δ) {L : E3 →L[ℝ] E3}
    (e : ∀ v, g v v = h (L v) (L v)) (v : E3) :
    |‖L v‖ ^ 2 - ‖v‖ ^ 2| ≤ (ε + 4 * δ) * ‖v‖ ^ 2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp (hg.quad v)
  obtain ⟨h3,h4⟩ := abs_le.mp (hh.quad (L v))
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hg.linear_bounds hh e v).1 2) hh.nonneg
  rw [abs_le]
  constructor <;> linarith [e v]

end QuadNear

/-- The scaled metric is `C¹`-close to Euclidean coordinates at this point. -/
structure MetricNear (g : E3 → Bil3) (ε : ℝ) (x : E3) : Prop extends QuadNear (g x) ε where
  diff : DifferentiableAt ℝ g x
  deriv : ‖fderiv ℝ g x‖ ≤ ε

/-- Precomposition by a map of bounded derivative preserves the zero-order
bound and changes the derivative estimate by its Lipschitz factor. -/
theorem MetricNear.comp {g : E3 → Bil3} {u : E3 → E3} {x : E3} {ε : ℝ}
    (hg : MetricNear g ε (u x)) (hu : DifferentiableAt ℝ u x)
    (hdu : ‖fderiv ℝ u x‖ ≤ 1) : MetricNear (g ∘ u) ε x := by
  refine ⟨hg.toQuadNear, hg.diff.comp x hu, ?_⟩
  rw [fderiv_comp x hg.diff hu]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hdu).trans hg.deriv


/-- The target metric `h` is evaluated along the transition, so `g` and
`h` are fields over the same open set. -/
def MetricIdentity (g h : E3 → Bil3) (T : E3 → E3) (x : E3) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = h y (fderiv ℝ T y v) (fderiv ℝ T y w)

namespace MetricIdentity

variable {g h : E3 → Bil3} {T : E3 → E3} {x : E3} {ε δ : ℝ}
variable (e : MetricIdentity g h T x) (hg : MetricNear g ε x) (hh : MetricNear h δ x)

include e

theorem opNorm_of_quad (hg' : QuadNear (g x) ε) (hh' : QuadNear (h x) δ) :
    ‖fderiv ℝ T x‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact fun v => (hg'.linear_bounds hh' (fun w => e.self_of_nhds w w) v).1

include hg hh

theorem linear (v : E3) :
    |‖fderiv ℝ T x v‖ ^ 2 - ‖v‖ ^ 2| ≤ (ε + 4 * δ) * ‖v‖ ^ 2 :=
  hg.toQuadNear.linear_error hh.toQuadNear (fun v => e.self_of_nhds v v) v

theorem first (v : E3) :
    ‖fderiv ℝ T x v‖ ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * ‖fderiv ℝ T x v‖ :=
  hg.toQuadNear.linear_bounds hh.toQuadNear (fun v => e.self_of_nhds v v) v

theorem differentiated (hT : ContDiffAt ℝ 2 T x) (a b c : E3) :
    fderiv ℝ g x a b c =
      fderiv ℝ h x a (fderiv ℝ T x b) (fderiv ℝ T x c) +
      h x (fderiv ℝ (fderiv ℝ T) x a b) (fderiv ℝ T x c) +
      h x (fderiv ℝ T x b) (fderiv ℝ (fderiv ℝ T) x a c) := by
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hb := hasFDerivAt_const (𝕜 := ℝ) b x
  have hc := hasFDerivAt_const (𝕜 := ℝ) c x
  have hd := (hg.diff.hasFDerivAt.clm_apply hb).clm_apply hc
  have hd' := (hh.diff.hasFDerivAt.clm_apply (hDT.hasFDerivAt.clm_apply hb)).clm_apply
    (hDT.hasFDerivAt.clm_apply hc)
  have he := hd.unique (hd'.congr_of_eventuallyEq (e.mono (fun y hy => hy b c)))
  have ha := DFunLike.congr_fun he a
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at ha
  linarith

/-- The change in the differentiated metric terms. -/
def metricChange (g h : E3 → Bil3) (T : E3 → E3) (x a b c : E3) : ℝ :=
  fderiv ℝ g x a b c - fderiv ℝ h x a (fderiv ℝ T x b) (fderiv ℝ T x c)

theorem metricChange_le (a b c : E3) :
    |metricChange g h T x a b c| ≤ (‖fderiv ℝ g x‖ + 4 * ‖fderiv ℝ h x‖) * ‖a‖ * ‖b‖ * ‖c‖ := by
  have hb := (e.first hg hh b).1
  have hc := (e.first hg hh c).1
  have h₁ : |fderiv ℝ g x a b c| ≤ ‖fderiv ℝ g x‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g x a).le_opNorm₂ b c).trans (by
      gcongr
      exact (fderiv ℝ g x).le_opNorm a)
  have h₂ : |fderiv ℝ h x a (fderiv ℝ T x b) (fderiv ℝ T x c)| ≤
      ‖fderiv ℝ h x‖ * ‖a‖ * (2 * ‖b‖) * (2 * ‖c‖) := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ h x a).le_opNorm₂ _ _).trans (by
      gcongr
      exact (fderiv ℝ h x).le_opNorm a)
  unfold metricChange
  exact (abs_sub _ _).trans (by linarith)

/-- The cyclic combination that isolates the second derivative. -/
theorem koszul (hT : ContDiffAt ℝ 2 T x) (a b c : E3) :
    2 * h x (fderiv ℝ (fderiv ℝ T) x a b) (fderiv ℝ T x c) =
      metricChange g h T x a b c + metricChange g h T x b a c -
        metricChange g h T x c a b := by
  have hs := hT.isSymmSndFDerivAt (by simp)
  have h₁ := e.differentiated hg hh hT a b c
  have h₂ := e.differentiated hg hh hT b a c
  have h₃ := e.differentiated hg hh hT c a b
  rw [hs.eq b a] at h₂
  rw [hs.eq c a, hs.eq c b, hh.symm (fderiv ℝ (fderiv ℝ T) x a c)] at h₃
  unfold metricChange
  linarith

/-- Control the second derivative at the derivative scale, which may be
strictly smaller than the error of the metric itself. -/
theorem second_exact (hT : ContDiffAt ℝ 2 T x) :
    ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ 6 * (‖fderiv ℝ g x‖ + 4 * ‖fderiv ℝ h x‖) := by
  have hi : Function.Injective (fderiv ℝ T x) := by
    intro a b hab
    have h := (e.first hg hh (a-b)).2
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hsur := LinearMap.surjective_of_injective (f := (fderiv ℝ T x).toLinearMap) hi
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro a b
  let u := fderiv ℝ (fderiv ℝ T) x a b
  obtain ⟨c,hc⟩ := hsur u
  change fderiv ℝ T x c = u at hc
  have hcn := (e.first hg hh c).2
  rw [hc] at hcn
  have hk := e.koszul hg hh hT a b c
  rw [hc] at hk
  have hlow := (hh.toQuadNear.coercive u).1
  have h₁ := (abs_le.mp (e.metricChange_le hg hh a b c)).2
  have h₂ := (abs_le.mp (e.metricChange_le hg hh b a c)).2
  have h₃ := (abs_le.mp (e.metricChange_le hg hh c a b)).1
  have hcu := mul_le_mul_of_nonneg_left hcn (by positivity :
    0 ≤ (‖fderiv ℝ g x‖ + 4 * ‖fderiv ℝ h x‖) * ‖a‖ * ‖b‖)
  change ‖u‖ ≤ _
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  change 2 * h x u u = _ at hk
  linarith

theorem second (hT : ContDiffAt ℝ 2 T x) :
    ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ 6 * (ε + 4 * δ) := by
  refine (e.second_exact hg hh hT).trans ?_
  linarith [hg.deriv, hh.deriv]

end MetricIdentity

end StationaryEnds.RiemannianAppendix
