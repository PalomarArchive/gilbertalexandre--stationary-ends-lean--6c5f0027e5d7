module

public import StationaryEnds.RiemannianAppendix.AnnularAssembly

/-!
# The physical length and volume estimates for a rescaled chart

The metric and measure are tied to the original coordinates once,
independently of any annular charts. We use the change-of-variables
theorem and the determinant of the scaled pullback to compute each
chart's Jacobian in those coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def axes := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def gram (g : Bil3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g (axes i) (axes j)

def density (g : Bil3) := √((gram g).det)

lemma density_continuous : Continuous density := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  exact continuous_matrix fun i j =>
    (continuous_id.clm_apply (continuous_const (y := axes i))).clm_apply
      (continuous_const (y := axes j))

lemma gram_flat : gram flatMetric = 1 := by
  ext i j
  change ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, (EuclideanSpace.basisFun (Fin 3) ℝ) j⟫ =
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  rw [OrthonormalBasis.inner_eq_ite,Matrix.one_apply]

lemma density_flat : density flatMetric = 1 := by simp [density,gram_flat]

lemma scalar_near {V : Type*} [NormedAddCommGroup V] {f : V → ℝ} (h : Continuous f)
    {x : V} (hx : f x = 1) :
    ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ → 9 / 10 ≤ f y := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (h.continuousAt (x := x)) (1/10) (by norm_num)
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hh := h (show dist y x < δ by rwa [dist_eq_norm])
  rw [hx,Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).1]

lemma density_near :
    ∃ δ > (0 : ℝ), ∀ g : Bil3, ‖g - flatMetric‖ < δ → 9 / 10 ≤ density g :=
  scalar_near density_continuous density_flat

lemma gram_pull (g : Bil3) (c : ℝ) (L : E3 →L[ℝ] E3) :
    let A := LinearMap.toMatrix axes axes L.toLinearMap
    gram (c • g.bilinearComp L L) = c • (A.transpose * gram g * A) := by
  dsimp only
  ext i j
  simp only [gram,Matrix.of_apply, Matrix.smul_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply,Matrix.mul_apply,Matrix.transpose_apply,
    LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  congr 1
  conv_lhs =>
    rw [← axes.sum_repr (L (axes i)), ← axes.sum_repr (L (axes j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma det_pull (g : Bil3) (c : ℝ) (L : E3 →L[ℝ] E3) :
    (gram (c • g.bilinearComp L L)).det = c^3 * L.det^2 * (gram g).det := by
  rw [gram_pull,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,Fintype.card_fin]
  change c ^ 3 * (L.det * (gram g).det * L.det) = _
  ring

lemma density_pull (g : Bil3) {S : ℝ} (hS : 0 < S) (L : E3 →L[ℝ] E3) :
    S ^ 3 * density ((S ^ 2)⁻¹ • g.bilinearComp L L) = |L.det| * density g := by
  rw [density,density,det_pull,show ((S ^ 2)⁻¹)^3 * L.det ^ 2 = (L.det / S^3)^2 by
    field_simp]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,abs_div,abs_of_pos (pow_pos hS 3)]
  field_simp

/-- The intrinsic metric bounds the displacement of every smooth curve
by its length, and volume in the original coordinates uses the metric
density. Neither assertion mentions an asymptotic annulus. -/
structure Physical {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (Φ : E3 ≃ₜ X) (g : E3 → Bil3) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm : ∀ x v w, g x v w = g x w v
  pos : ∀ x v, v ≠ 0 → 0 < g x v v
  length : ∀ γ : ℝ → E3, (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 γ t) →
    dist (Φ (γ 1)) (Φ (γ 0)) ≤ ∫ t in (0 : ℝ)..1, √(g (γ t) (deriv γ t) (deriv γ t))
  vol : ∀ K : Set E3, IsCompact K →
    μ.real (Φ '' K) = ∫ x in K, density (g x)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

/-- Exact change of variables, including all powers of the scale. -/
theorem Physical.volume_pull (h : Physical μ Φ g) {S : ℝ} (hS : 0 < S)
    (e : OpenPartialHomeomorph E3 E3) (hs : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x)
    {K : Set E3} (hK : K ⊆ e.source) (hc : IsCompact K) :
    μ.real ((Φ ∘ e) '' K) = ∫ u in K, S^3 * density (scaledPullback g S e u) := by
  rw [Set.image_comp, h.vol _ (hc.image_of_continuousOn (e.continuousOn.mono hK)),
    integral_image_eq_integral_abs_det_fderiv_smul volume hc.measurableSet
      (f' := fderiv ℝ e)
      (fun x hx => ((hs x (hK hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono hK)]
  simp_rw [smul_eq_mul,scaledPullback,density_pull _ hS]

end StationaryEnds.RiemannianAppendix.Blowdown
