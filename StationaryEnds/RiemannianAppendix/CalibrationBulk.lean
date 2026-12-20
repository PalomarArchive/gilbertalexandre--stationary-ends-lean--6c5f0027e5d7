module

public import StationaryEnds.RiemannianAppendix.CalibrationKato
public import StationaryEnds.RiemannianAppendix.CalibrationFatou
public import StationaryEnds.RiemannianAppendix.BlowdownDivergence

/-!
# Intrinsic curvature cost on a compact region

The speed regularization gives an explicit integrable majorant after
passing to its lower limit. The argument requires neither a positive
injectivity radius nor a lower gradient bound in the interior.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection MetricConnection.Horizontal

namespace Derivatives

variable {g : E3 → Bil3} (C : MetricConnection g) {u : E3 → ℝ} {x v : E3}
    {z : State} {i j k : Index}


open Evolutions

variable {d : Stokes.Form E3} {M K δ : ℝ} {r : E3 → ℝ}

def regSize (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem regSize_pos (n : ℕ) : 0 < regSize n := by unfold regSize; positivity

theorem speed_limit (h : Spin.Representative d x u) :
    Tendsto (fun n => speed C d (regSize n) x) atTop (𝓝 (Real.sqrt (C.gradientSq u x))) := by
  have h₀ : Tendsto regSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha := (tendsto_const_nhds (x := speedSq C d x)).add (h₀.pow 2)
  simpa only [speed,← (speedSq_eq C h).eq_of_nhds,zero_pow (show 2 ≠ 0 by decide),add_zero]
    using ha.sqrt

theorem speed_laplace_smooth (h : Spin.Representative d x u) (hδ : 0 < δ) :
    ContDiffAt ℝ ∞ (C.laplace (speed C d δ)) x := by
  have he := C.gradient_smooth (speed_smooth C h hδ)
  have hd : ContDiffAt ℝ ∞ (C.covD (C.gradient (speed C d δ))) x :=
    (he.fderiv_right (by simp)).add (C.smoothΓ.contDiffAt.clm_apply he)
  let tr : (E3 →L[ℝ] E3) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E3).comp (ContinuousLinearMap.coeLM _)
  exact tr.toContinuousLinearMap.contDiff.contDiffAt.comp x hd

def approximant (d : Stokes.Form E3) (r : E3 → ℝ) (M K : ℝ) (n : ℕ) (x : E3) :=
  density (g x) * (C.laplace (speed C d (regSize n)) x + 3*M/(r x)^2 + K*M/(r x)^2)

variable {C}

theorem approximant_nonneg (h : Spin.Representative d x u) (H : Bounds C u x M (r x))
    (hM : 0 ≤ M) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ approximant C d r M K n x :=
  mul_nonneg (FullFlow.density_pos C x).le
    (add_nonneg (H.speed_nonneg h (regSize_pos n)) (by positivity))

theorem approximant_upper (h : Spin.Representative d x u) (h₀ : 0 < C.gradientSq u x)
    (M K : ℝ) (r : E3 → ℝ) :
    ∃ B, ∀ n, approximant C d r M K n x ≤ B := by
  exact ⟨_,fun n => mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add_left (upper_laplace h (regSize_pos n) h₀) _) _)
      (FullFlow.density_pos C x).le⟩

theorem gradient_positive (C : MetricConnection g)
    (h : Spin.Representative d x u) (h₀ : d x ≠ 0) : 0 < C.gradientSq u x := by
  refine C.pos x _ ?_
  intro he
  apply h₀
  ext v
  rw [←h.2.eq_of_nhds,←C.gradient_pair,he,map_zero,zero_apply]

theorem bulk_domination (h : Spin.Representative d x u) (H : Bounds C u x M (r x))
    (hc : Curved C x K (r x)) (h₀ : d x ≠ 0) :
    Spin.bulkCost C u x ≤ LowerCost.value (approximant C d r M K) x := by
  have hp := gradient_positive C h h₀
  let J := hessSquare C u x 0 + hessSquare C u x 1
  have ht := (((tendsto_const_nhds (x := J)).div (speed_limit C h)
    (Real.sqrt_pos.mpr hp).ne').add_const (K*M/(r x)^2)).const_mul (density (g x))
  rw [Spin.bulkCost,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (H.gauss hc hp) (FullFlow.density_pos C x).le).trans
    (LowerCost.lower _ ht (fun n => ?_) (approximant_upper h hp M K r))
  apply mul_le_mul_of_nonneg_left _ (FullFlow.density_pos C x).le
  exact add_le_add_left ((div_le_iff₀' (speed_pos C h (regSize_pos n))).mpr
    (H.kato h (regSize_pos n))) _

structure Controlled (C : MetricConnection g) (S : Set E3) (v : E3 → ℝ)
    (d : Stokes.Form E3) (r : E3 → ℝ) (M K : ℝ) : Prop where
  compact : IsCompact S
  smooth : Spin.SmoothPhase S v d
  radius : ContinuousOn r S
  positive : ∀ x ∈ S, 0 < r x
  M_nonneg : 0 ≤ M
  K_nonneg : 0 ≤ K
  derivatives : ∀ x ∈ S, ∀ u, Spin.Representative d x u → Bounds C u x M (r x)
  curvature : ∀ x ∈ S, Curved C x K (r x)

namespace Controlled

variable {S : Set E3} {v : E3 → ℝ} (H : Controlled C S v d r M K)

include H in
theorem lift (hx : x ∈ S) : ∃ u, Spin.Representative d x u ∧ Bounds C u x M (r x) := by
  obtain ⟨u,hu,he⟩ := H.smooth x hx
  have hh : Spin.Representative d x u := ⟨hu,he.mono fun _ h => h.2⟩
  exact ⟨u,hh,H.derivatives x hx u hh⟩

include H in
theorem speed_regular (hx : x ∈ S) (hδ : 0 < δ) :
    ContDiffAt ℝ ∞ (speed C d δ) x := by
  obtain ⟨_,h,_⟩ := H.lift hx
  exact speed_smooth C h hδ

include H in
theorem weighted_laplace_integrable (hδ : 0 < δ) :
    IntegrableOn (fun x => density (g x) * C.laplace (speed C d δ) x) S := by
  apply ContinuousOn.integrableOn_compact H.compact
  intro x hx
  obtain ⟨_,hu,_⟩ := H.lift hx
  exact ((density_smooth C).continuous.continuousAt.mul
    (speed_laplace_smooth C hu hδ).continuousAt).continuousWithinAt

include H in
theorem weighted_volume_integrable :
    IntegrableOn (fun x => density (g x) * (1/(r x)^2)) S := by
  exact ContinuousOn.integrableOn_compact H.compact
    ((density_smooth C).continuous.continuousOn.mul
      (continuousOn_const.div (H.radius.pow 2) (fun x hx => (pow_pos (H.positive x hx) _).ne')))

theorem expand (n : ℕ) : approximant C d r M K n =
    fun x => density (g x) * C.laplace (speed C d (regSize n)) x +
      ((3+K)*M) * (density (g x) * (1/(r x)^2)) := by
  funext x
  unfold approximant
  ring

include H in
theorem approximant_integrable (n : ℕ) :
    IntegrableOn (approximant C d r M K n) S := by
  rw [expand]
  exact (H.weighted_laplace_integrable (regSize_pos n)).integrable.add
    (H.weighted_volume_integrable.integrable.const_mul _)

include H in
theorem bulk_bound {B : ℝ} (hB : ∀ δ > 0,
    (∫ x in S, density (g x) * C.laplace (speed C d δ) x) ≤ B) :
    ∃ W, Spin.BulkBound C S d W ∧ IntegrableOn W S ∧ (∀ x ∈ S, 0 ≤ W x) ∧
      (∫ x in S, W x) ≤ B + ((3+K)*M)*(∫ x in S, density (g x) * (1/(r x)^2)) := by
  let q := approximant C d r M K
  have hp (n : ℕ) : 0 ≤ᵐ[volume.restrict S] q n := by
    filter_upwards [ae_restrict_mem H.compact.measurableSet] with x hx
    obtain ⟨_,hu,hb⟩ := H.lift hx
    exact approximant_nonneg hu hb H.M_nonneg H.K_nonneg n
  have hb (n : ℕ) : (∫ x in S, q n x) ≤
      B + ((3+K)*M)*(∫ x in S, density (g x) * (1/(r x)^2)) := by
    unfold q
    rw [expand,integral_add (H.weighted_laplace_integrable (regSize_pos n)).integrable
      (H.weighted_volume_integrable.integrable.const_mul _),integral_const_mul]
    exact add_le_add_left (hB _ (regSize_pos n)) _
  obtain ⟨hi,he⟩ := LowerCost.integral q (fun n => (H.approximant_integrable n).integrable) hp hb
  refine ⟨LowerCost.value q,?_,hi,fun x _ => LowerCost.nonneg q x,he⟩
  intro x hx h₀ u hu
  exact bulk_domination hu (H.derivatives x hx u hu) (H.curvature x hx) h₀

end Controlled

end Derivatives

end StationaryEnds.RiemannianAppendix.Cut.Calibration
