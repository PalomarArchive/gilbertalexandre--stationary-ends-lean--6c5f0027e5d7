module

public import StationaryEnds.RiemannianAppendix.BlowdownCylinder

/-!
# Local polar volume by the exact change of variables

On a normal coordinate neighborhood, convergence of the metric
coefficients controls the Riemannian volume uniformly. The determinant
at the central point determines the leading coefficient on shrinking
polar boxes. No convergence of measures is required separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {S : ℕ → ℝ} {F : ℕ → E3 → E3}
  {H : E3 → Bil3}

theorem Physical.local_volume (h : Physical μ Φ g) {s : ℝ} (hs : 0 < s)
    {f : E3 → E3} {K : Set E3} (hc : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hi : InjOn f K) :
    μ.real ((Φ ∘ f) '' K) / s^3 = ∫ u in K, density (scaledPullback g s f u) := by
  have hcont : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  rw [Set.image_comp,h.vol _ (hc.image_of_continuousOn hcont),
    integral_image_eq_integral_abs_det_fderiv_smul volume hc.measurableSet
      (f' := fderiv ℝ f)
      (fun x hx => ((hf x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hi,
    div_eq_iff (pow_ne_zero 3 hs.ne'), mul_comm _ (s^3), ← integral_const_mul]
  simp_rw [smul_eq_mul,scaledPullback,density_pull _ hs]

/-- A local parametrization in the prelimit with converging metric.
No inverse or estimate on the limiting curvature appears here. -/
structure Parametrization (g : E3 → Bil3) (S : ℕ → ℝ) (F : ℕ → E3 → E3)
    (H : E3 → Bil3) where
  K : Set E3
  center : K ∈ 𝓝 (0:E3)
  inj : ∀ᶠ n in atTop, InjOn (F n) K
  maps : ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (F n) x
  metric : TendstoUniformlyOn (fun n => scaledPullback g (S n) (F n)) H atTop K

namespace Parametrization

variable (A : Parametrization g S F H)

include A in
lemma cont (hg : ContDiff ℝ ∞ g) : ContinuousAt H 0 := by
  apply ContinuousOn.continuousAt _ A.center
  exact A.metric.continuousOn (A.maps.frequently.mono fun _ hn x hx =>
    (smooth_pullback hg (hn x hx)).continuousAt.continuousWithinAt)

include A in
lemma uniform_density (hg : ContDiff ℝ ∞ g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in mesh, ∀ x ∈ slab p.1,
      |density (scaledPullback g (S p.2) (F p.2) x) - density (H 0)| < ε := by
  have hc₀ {E : Type} [NormedAddCommGroup E] {f : E → ℝ} (hf : Continuous f) (x : E) :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) ε he
  obtain ⟨δ,hδ,hd⟩ := hc₀ density_continuous (H 0)
  have hK := slab_subset (inter_mem A.center
    ((A.cont hg).preimage_mem_nhds (ball_mem_nhds (H 0) (half_pos hδ))))
  have hdist {E : Type} [NormedAddCommGroup E] {f : ℕ → E3 → E} {h : E3 → E}
      (hf : TendstoUniformlyOn f h atTop A.K) :=
    Metric.tendstoUniformlyOn_iff.mp hf _ (half_pos hδ)
  have hc := mesh_snd.eventually (hdist (E := Bil3) A.metric)
  filter_upwards [hK,hc] with p hp hn
  intro x hx
  obtain ⟨h₁,h₂⟩ := hp hx
  rw [← Real.dist_eq]
  apply hd
  refine (dist_triangle _ (H x) _).trans_lt ?_
  rw [dist_comm _ (H x)]
  exact (add_lt_add (hn x h₁) (mem_ball.mp h₂)).trans_eq (add_halves _)

include A in
theorem local_growth (h : Physical μ Φ g) (hS : Tendsto S atTop atTop) :
    Growth μ S (fun p => (Φ ∘ F p.2) '' slab p.1) (2 * π * density (H 0)) := by
  rw [Growth,Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (4 * π)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [mesh_pos,slab_subset A.center,A.uniform_density h.smooth hd,
    mesh_snd.eventually A.maps,mesh_snd.eventually A.inj,
    (hS.comp mesh_snd).eventually (eventually_gt_atTop 0)] with p hp hs ha hf hi ht
  change 0 < S p.2 at ht
  let f (x : E3) := density (scaledPullback g (S p.2) (F p.2) x)
  have hfc : ContinuousOn f (slab p.1) := density_continuous.comp_continuousOn
    (fun x hx => (smooth_pullback h.smooth (hf x (hs hx))).continuousAt.continuousWithinAt)
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun x => f x - density (H 0)) (μ := volume) (C := δ)
    (compact_slab p.1).measure_lt_top (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (ha x hx).le)
  rw [integral_sub (hfc.integrableOn_compact (compact_slab _))
    (continuousOn_const.integrableOn_compact (compact_slab _)),
    setIntegral_const,smul_eq_mul,Real.norm_eq_abs,volume_slab hp] at hb
  rw [mass,h.local_volume ht (compact_slab _) (fun x hx => hf x (hs hx)) (hi.mono hs),
    Real.dist_eq,div_sub' (pow_ne_zero 3 hp.ne'),abs_div,
    abs_of_pos (pow_pos hp 3),div_lt_iff₀ (pow_pos hp 3)]
  have he' : δ * (2 * π * p.1^3) < ε * p.1^3 := by
    unfold δ
    field_simp
    linarith
  convert hb.trans_lt he' using 3
  ring

end Parametrization

variable {Y : Type*} [MetricSpace Y] {U : ℕ → ℝ × Y → E3}
  {y : Y} {t : ℝ} {D : RadialJacobi}

/-- Metric compatibility in a normal coordinate disk of the unit link.
The area variable is expressed in the same coordinates as the metric. -/
structure LocalPolar (g : E3 → Bil3) (S : ℕ → ℝ) (U : ℕ → ℝ × Y → E3)
    (D : RadialJacobi) (t : ℝ) (y : Y) where
  e : Plane → Y
  origin : e 0 = y
  normal : ∀ᶠ d in 𝓝[>] (0:ℝ), e '' closedBall 0 d = closedBall y d
  H : E3 → Bil3
  param : Parametrization g S (fun n => U n ∘ normalMap t e) H
  area : density (H 0) = t * D.J t / D.J 1

theorem LocalPolar.growth (A : LocalPolar g S U D t y) (ht : 0 < t) (h : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) :
    Growth μ S (box (fun n => Φ ∘ U n) t y) (polarDensity D t) := by
  have hg := A.param.local_growth h hS
  rw [A.area] at hg
  apply (show Tendsto _ _ _ from hg).congr'
  have he : ∀ᶠ p in mesh, A.e '' closedBall 0 p.1 = closedBall y p.1 :=
    eventually_curry_iff.mpr (A.normal.mono fun _ hh => Eventually.of_forall fun _ => hh)
  filter_upwards [he] with p hp
  simp only [mass,box,Set.image_comp,normalMap_image ht hp]

end StationaryEnds.RiemannianAppendix.Blowdown
