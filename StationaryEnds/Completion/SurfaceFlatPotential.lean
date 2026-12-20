module

public import StationaryEnds.Completion.SurfaceMetricPoisson

/-!
# The conformal potential from zero total intrinsic curvature

Local tangent frames give a regular representative of the curvature.
Retracting to the level extends that representative across a tube.
The intrinsic Poisson solver applies without a global tangent frame.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g} {σ : Measure S}
  {f ρ : E3 → ℝ} {x : E3}

theorem determinant_smooth {G : E3 → Bil3} {u v : E3 → E3}
    (h : ContDiffAt ℝ 1 G x) (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => determinant2 (G y) (u y) (v y)) x :=
  (((h.clm_apply hu).clm_apply hu).mul ((h.clm_apply hv).clm_apply hv)).sub
    (((h.clm_apply hu).clm_apply hv).pow 2)

theorem curvature_smooth (C : MetricConnection g) {u v : E3 → E3}
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun y => C.curvature y (u y) (v y) (v y)) x := by
  have hΓ : ContDiffAt ℝ 1 C.Γ x := C.smoothΓ.contDiffAt.of_le (by simp)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ C.Γ) x :=
    C.smoothΓ.contDiffAt.fderiv_right (by simp)
  have h₁ := ((hd.clm_apply hu).clm_apply hv).clm_apply hv
  have h₂ := ((hd.clm_apply hv).clm_apply hu).clm_apply hv
  have h₃ := (hΓ.clm_apply hu).clm_apply ((hΓ.clm_apply hv).clm_apply hv)
  have h₄ := (hΓ.clm_apply hv).clm_apply ((hΓ.clm_apply hu).clm_apply hv)
  exact (((h₁.sub h₂).add h₃).sub h₄)

theorem MetricLevel.gauss_local (M : MetricLevel C f S) (hx : x ∈ S) :
    ∃ F : E3 → ℝ, ContDiffAt ℝ 1 F x ∧ ∀ᶠ y in 𝓝 x, y ∈ S → metricGauss C f y = F y := by
  let u := C.tangent f (fun _ => C.axis f x 0)
  let v := C.tangent f (fun _ => C.axis f x 1)
  have hs := M.smoothLevel x hx
  have hp := M.positive x hx
  have hu : ContDiffAt ℝ 1 u x :=
    (C.tangent_smooth hs hp contDiffAt_const).of_le (by simp)
  have hv : ContDiffAt ℝ 1 v x :=
    (C.tangent_smooth hs hp contDiffAt_const).of_le (by simp)
  have hu₀ : u x = C.axis f x 0 := C.project_eq (C.axis_tangent _ _ (by decide))
  have hv₀ : v x = C.axis f x 1 := C.project_eq (C.axis_tangent _ _ (by decide))
  let d := fun y => determinant2 (g y) (u y) (v y)
  have hg : ContDiffAt ℝ 1 g x := C.smooth.contDiffAt.of_le (by simp)
  have hd : ContDiffAt ℝ 1 d x := determinant_smooth hg hu hv
  have h₀ : d x ≠ 0 := by
    unfold d
    rw [hu₀,hv₀,C.determinant_axes]
    exact one_ne_zero
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (C.gradient f)) x :=
    (C.gradient_smooth hs).fderiv_right (by simp)
  have h₂ := C.smoothΓ.contDiffAt.clm_apply (C.gradient_smooth hs)
  have hh : ContDiffAt ℝ 1 (C.HessianForm f) x :=
    hg.clm_comp (h₁.add (h₂.of_le (by simp)))
  have hD := determinant_smooth hh hu hv
  have hk := (hg.clm_apply (curvature_smooth C hu hv)).clm_apply hu
  have hq : ContDiffAt ℝ 1 (C.gradientSq f) x :=
    (C.gradientSq_smooth hs).of_le (by simp)
  refine ⟨_,(hk.add (hD.div hq hp.ne')).div hd h₀,?_⟩
  filter_upwards [hd.continuousAt.eventually_ne h₀] with y hdy hy
  have hpy := M.positive y hy
  rw [metricGauss,C.intrinsic_level (M.smoothLevel y hy) hpy]
  exact (eq_div_iff hdy).mpr (C.level_formula (M.smoothLevel y hy) hpy
    (C.projected_tangent hpy (C.axis f x 0)) (C.projected_tangent hpy (C.axis f x 1)))

/-- The scalar equation for the conformal change to the flat metric. -/
structure FlatPotential (C : MetricConnection g) (f : E3 → ℝ) (S : Set E3)
    (u : E3 → ℝ) : Prop extends MetricLevel C f S where
  smooth : ∀ x ∈ S, ContDiffAt ℝ 2 u x
  equation : ∀ x ∈ S, metricLaplace C f u x = metricGauss C f x

theorem MetricLevel.curvature_potential (M : MetricLevel C f S) (W : MetricBalance C f S σ ρ)
    (hz : (∫ x : S, ρ x * metricGauss C f x ∂σ) = 0) :
    ∃ u : E3 → ℝ, FlatPotential C f S u := by
  obtain ⟨T⟩ := M.tube
  let F := metricGauss C f ∘ T.R
  have hs (x) (hx : x ∈ S) : ContDiffAt ℝ 1 F x := by
    obtain ⟨h,hh,he⟩ := M.gauss_local hx
    have hr := Tube.regular (T.mem M.toEmbedded hx)
    have hr' : ContDiffAt ℝ 1 T.R x := hr.of_le (by norm_num)
    have hd : ContDiffAt ℝ 1 h (T.R x) := by rwa [T.retract x hx]
    apply (hd.comp x hr').congr_of_eventuallyEq
    have ht := hr.continuousAt
    rw [ContinuousAt,T.retract x hx] at ht
    filter_upwards [T.near x hx,ht.eventually he] with y hy hy'
    exact hy' hy
  have he (x : S) : F x = metricGauss C f x := by
    rw [show F x = metricGauss C f (T.R x) from rfl,T.retract x x.property]
  have h₀ : (∫ x : S, ρ x * F x ∂σ) = 0 := by simp_rw [he]; exact hz
  obtain ⟨u,hu⟩ := W.poisson M hs h₀
  exact ⟨u,M,fun x hx => (hu x hx).1,fun x hx => (hu x hx).2.trans (he ⟨x,hx⟩)⟩

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
