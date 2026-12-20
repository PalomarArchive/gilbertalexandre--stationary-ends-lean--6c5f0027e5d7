module

public import StationaryEnds.RiemannianAppendix.CompactBarrier
public import StationaryEnds.RiemannianAppendix.CompactDual
public import StationaryEnds.RiemannianAppendix.SurfaceCost
public import StationaryEnds.RiemannianAppendix.CutRejoining

/-!
# The compact-side obstruction

Average the curvature cost of regular levels of the harmonic circle map
over one period. A single boundary component suffices even when a level
also has closed components. The volume, Kato, and dual area estimates are
then applied to the same volume form, boundary measure and curve.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {P X T : Type*} [MeasurableSpace P] [MetricSpace X] [MeasurableSpace X]
variable [MetricSpace T] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T} {M C : ℝ} {x : P → X} {o : X}

/-- Coarea for the two interior curvature weights and for the boundary.
The regular levels are required only almost everywhere on the circle.
Here `W` is the sum of the inverse-square radial and second fundamental
form weights in the Gauss equation. -/
structure CircleLevels (N : NeumannForm μ ν M C) (x : P → X) (o : X) where
  a : ℝ → ℝ
  ℓ : ℝ → ℝ
  hi : IntegrableOn a (Icc 0 1)
  hb : IntegrableOn ℓ (Icc 0 1)
  hiT : Integrable N.qT ν
  coarea : (∫ t in Icc (0:ℝ) 1, a t) =
    (∫ p, N.q p * (1 / dist (x p) o ^ 2) ∂μ) + ∫ p, singularDensity N.J N.q p ∂μ
  edge : (∫ t in Icc (0:ℝ) 1, ℓ t) = ∫ s, N.qT s ∂ν
  regular : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), ∃ (F : Surface) (W : F.S → ℝ),
    F.circles = 1 ∧ Integrable W F.area ∧
    (∀ z, |F.K z| ≤ C * W z) ∧ (∀ s, |F.k s| ≤ C) ∧
    (∫ z, W z ∂F.area) = a t ∧ F.length.real univ = ℓ t

namespace CircleLevels

variable {N : NeumannForm μ ν M C} (L : CircleLevels N x o)
include L

omit [MeasurableSpace X] [MetricSpace T] in
theorem integrated_cost :
    2 * π ≤ C * ((∫ t in Icc (0:ℝ) 1, L.a t) + ∫ t in Icc (0:ℝ) 1, L.ℓ t) := by
  let σ := volume.restrict (Icc (0:ℝ) 1)
  have hb : ∀ᵐ t ∂σ, 2 * π ≤ C * (L.a t + L.ℓ t) := by
    filter_upwards [L.regular] with t ht
    obtain ⟨F,W,hn,hi,hK,hk,ha,he⟩ := ht
    rw [← ha,← he]
    exact F.weighted_cost (by rw [hn]; exact odd_one) hi hK hk
  have hconst : Integrable (fun _ : ℝ => 2 * π) σ :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hi : Integrable (fun t => L.a t + L.ℓ t) σ := L.hi.add L.hb
  have hh := integral_mono_ae hconst (hi.const_mul C) hb
  rw [integral_const_mul C,integral_add L.hi L.hb] at hh
  have hc : (∫ _t : ℝ, 2 * π ∂σ) = 2 * π := by
    unfold σ
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    norm_num
  rwa [hc] at hh

variable [BorelSpace X] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MetricSpace T] in
theorem estimate (H : BarrierTest μ x o (ν.real univ) C) (hC : 0 ≤ C) :
    2 * π ≤ C * (M * (∫ p, 1 / dist (x p) o ^ 2 ∂μ) +
      (∫ p, singularDensity N.J N.q p ∂μ) + M * ν.real univ) := by
  have hh := L.integrated_cost
  rw [L.coarea,L.edge] at hh
  have hT := integral_mono L.hiT (integrable_const M) (fun t => (N.boundary t).2)
  rw [integral_const,smul_eq_mul,mul_comm] at hT
  have hq := H.radial_integrable.bdd_mul N.mq.aestronglyMeasurable
    (c := M) (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (N.bound p).1]
      exact (N.bound p).2)
  have hq' := integral_mono hq (H.radial_integrable.const_mul M)
    (fun p => mul_le_mul_of_nonneg_right (N.bound p).2 (by positivity))
  rw [integral_const_mul] at hq'
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hq' _) hT) hC)

end CircleLevels

/-- The lower length threshold in common cut units. -/
def lengthThreshold (C : ℝ) : ℝ := 2 * π / (8 * C * (51 * C + 3 * C + 1))

theorem lengthThreshold_pos (hC : 0 < C) : 0 < lengthThreshold C := by
  unfold lengthThreshold
  positivity

variable [BorelSpace X] [IsFiniteMeasure μ] [IsFiniteMeasure ν] [CompactSpace T]

/-- **Step 2.** Obtain a uniform lower bound independent of the maximum
radius of the compact side, using only the displayed geometric identities and collar controls. -/
theorem compact_length_bound {N : NeumannForm μ ν M C} (H : HarmonicTrace N)
    (hM : 0 < M) (hC : 0 ≤ C) (hsmall : C * Metric.diam (univ : Set T) ≤ 1/2)
    (V : BarrierTest μ x o (ν.real univ) C) (L : CircleLevels N x o)
    {γ : RectLoop T} (hdual : H.Dual γ) :
    lengthThreshold C ≤ γ.length := by
  have hGB := L.estimate V hC
  have hV := V.volume_bound
  have hK := (N.singular_estimate hC hM.le).2
  have hA := H.area_bound hM hC hsmall hdual
  exact short_loop_length_ge hC (by positivity) (by positivity) hM.le hGB hV hK hA

/-- The geometric inputs on one compact side. Here `m` is the inclusion
in boundary coordinates. The duality assertion applies to nonzero closed
curves in its kernel, and the circle-level assertion applies when the
boundary restriction has no critical point. -/
structure CompactSide (A : Torus) (m : Slope →ₗ[ℚ] ℚ) (C : ℝ) where
  space : Type
  [metric : MetricSpace space]
  [spaceMeas : MeasurableSpace space]
  [borel : BorelSpace space]
  side : Type
  [sideMeas : MeasurableSpace side]
  [torusMeas : MeasurableSpace A.T]
  μ : Measure side
  ν : Measure A.T
  [finite : IsFiniteMeasure μ]
  [area : IsFiniteMeasure ν]
  coord : side → space
  center : space
  V : BarrierTest μ coord center (ν.real univ) C
  M : ℝ
  M_pos : 0 < M
  N : NeumannForm μ ν M C
  H : HarmonicTrace N
  levels : (∀ t, 0 < N.qT t) → CircleLevels N coord center
  dual : ∀ γ : RectLoop A.T, A.cls γ ≠ 0 → m (A.cls γ) = 0 → H.Dual γ

theorem CompactSide.no_short_null {A : Torus} {m : Slope →ₗ[ℚ] ℚ} (P : CompactSide A m C)
    (hC : 0 < C) {c : ℝ} (hsmall : 4 * c * C ≤ 1 / 2) (hc : c < lengthThreshold C)
    {v : Slope} (hv : v ≠ 0) (hs : A.Short c v) (hm : m v = 0) : 4 * c < A.diam := by
  let _ := P.metric
  let _ := P.spaceMeas
  let _ := P.borel
  let _ := P.sideMeas
  let _ := P.torusMeas
  let _ := P.finite
  let _ := P.area
  by_contra! h
  have hdiam : C * Metric.diam (univ : Set A.T) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left h hC.le).trans (by rwa [mul_comm])
  have hreg : ∀ t, 0 < P.N.qT t := fun t =>
    (half_pos P.M_pos).trans_le (P.H.positive_trace P.M_pos.le hC.le hdiam t)
  obtain ⟨γ,a,ha,hγ,hc'⟩ := hs
  have he : m (A.cls γ) = 0 := by rw [hγ,map_smul,hm,smul_zero]
  have hn : A.cls γ ≠ 0 := by rw [hγ]; exact smul_ne_zero ha hv
  have hb := compact_length_bound P.H P.M_pos hC.le hdiam P.V (P.levels hreg) (P.dual γ hn he)
  exact hc.not_ge (hb.trans hc')

theorem Branches.ShortEdges.obstruction {ι : Type*} {B : Branches ι} (E : B.ShortEdges)
    (hC : 0 < C) (hsmall : ∀ b, 4 * E.c b * C ≤ 1/2)
    (hc : ∀ b, E.c b < lengthThreshold C)
    (H : ∀ b, CompactSide (E.torus b)
      ((B.side b).comp (B.basis b).symm.toLinearMap) C) :
    ∀ b, B.side b horizontal = 0 → 4 * E.c b < (E.torus b).diam := by
  intro b hb
  have hn : B.basis b horizontal ≠ 0 := fun he =>
    horizontal_ne ((B.basis b).injective (he.trans (map_zero _).symm))
  refine (H b).no_short_null hC (hsmall b) (hc b) hn (E.parent b) ?_
  change B.side b ((B.basis b).symm (B.basis b horizontal)) = 0
  rwa [LinearEquiv.symm_apply_apply]


end Cut

end StationaryEnds.RiemannianAppendix
