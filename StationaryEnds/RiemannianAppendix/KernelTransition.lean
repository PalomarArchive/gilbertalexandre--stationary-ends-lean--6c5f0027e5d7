module

public import StationaryEnds.RiemannianAppendix.KernelIntegral

/-!
# Radial smoothing on a normal lift

Two successive changes of variables pass from the physical tangent
measure to the coordinate tangent measure of the rescaled pullback
and then to a fixed integration region in the lift. Only the lifted
logarithm is required to be injective. The map into the physical space
may have multiple sheets.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Blowdown MetricConnection
open scoped ContDiff

namespace Kernel

variable {δ R : ℝ} (K : Kernel δ)

theorem linear_integral (G : Bil3) {L : Frame} (hi : Function.Injective L) (f : E3 → ℝ) :
    (∫ v, K.weight G v * f v) = ∫ w, K.weight (G.bilinearComp L L) w * f (L w) := by
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := L) (f' := fun _ => L) (fun x _ => L.hasFDerivAt.hasFDerivWithinAt)
    hi.injOn (fun v => K.weight G v * f v)
  rw [Set.image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at he
  have hd : density (G.bilinearComp L L) = |L.det| * density G := by
    simpa using density_pull G zero_lt_one L
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, weight, hd, ContinuousLinearMap.bilinearComp_apply]
  ring

theorem chart_integral (g : E3 → Bil3) (R : ℝ) (hR : 0 < R) {ψ : E3 → E3} {x : E3}
    (hi : Function.Injective (fderiv ℝ ψ x)) (f : E3 → ℝ) :
    (∫ v, K.weight (g (ψ x)) v * f (R • v)) =
      ∫ w, K.weight (scaledPullback g R ψ x) w * f (fderiv ℝ ψ x w) := by
  let L := R⁻¹ • fderiv ℝ ψ x
  have hi' : Function.Injective L :=
    fun _ _ he => hi (smul_right_injective E3 (inv_ne_zero hR.ne') he)
  have he : (g (ψ x)).bilinearComp L L = scaledPullback g R ψ x := by
    ext v w
    simp only [L,ContinuousLinearMap.bilinearComp_apply,scaledPullback_apply,smul_apply,
      map_smul, smul_eq_mul, ← inv_pow]
    ring
  rw [K.linear_integral _ hi' (fun v => f (R • v)),he]
  simp only [L, smul_apply, smul_inv_smul₀ hR.ne']

theorem inverse_integral (G : Bil3) {A : Set E3} {τ : E3 → E3}
    (ha : MeasurableSet A) (ht : ∀ z ∈ A, DifferentiableAt ℝ τ z)
    (hi : InjOn τ A) (hr : ∀ v, G v v < δ^2 → v ∈ τ '' A)
    (hp : ∀ z ∈ A, 0 ≤ (fderiv ℝ τ z).det) (f : E3 → ℝ) :
    (∫ v, K.weight G v * f v) =
      ∫ z in A, f (τ z) * (K.weight G (τ z) * (fderiv ℝ τ z).det) := by
  have hz (v : E3) (hv : v ∉ τ '' A) : K.weight G v * f v = 0 := by
    have hge : δ^2 ≤ G v v := le_of_not_gt (fun h => hv (hr v h))
    rw [weight,K.zero _ hge,zero_mul,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_det_fderiv_smul volume ha
      (f' := fderiv ℝ τ) (fun z h => (ht z h).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun ha (fun z hz => ?_)
  rw [abs_of_nonneg (hp z hz),smul_eq_mul]
  ring

abbrev centers := ball (0:E3) (5/2)
abbrev domain := ball (0:E3) 4
abbrev region := closedBall (0:E3) 3

theorem region_sub : region ⊆ domain := closedBall_subset_ball (by norm_num)
theorem centers_sub : closedBall (0:E3) 2 ⊆ centers := closedBall_subset_ball (by norm_num)

variable {g : E3 → Bil3} {C : MetricConnection g} {P : Endpoint C} {ψ : E3 → E3}

/-- Inverse exponential in a lift of the rescaled metric. Its defining
relation uses only the physical geodesic equation through the endpoint. -/
structure Transition (P : Endpoint C) (R δ : ℝ) (ψ : E3 → E3) where
  τ : E3 × E3 → E3
  smooth : ContDiffOn ℝ ∞ τ (centers ×ˢ domain)
  full : ∀ x ∈ centers, Function.Injective (fderiv ℝ ψ x)
  lift : ∀ x ∈ centers, ∀ z ∈ region,
    P.point (ψ x, fderiv ℝ ψ x (τ (x,z))) = ψ z
  inj : ∀ x ∈ centers, InjOn (fun z => τ (x,z)) region
  covers : ∀ x ∈ centers, ∀ w, scaledPullback g R ψ x w w < δ^2 →
    w ∈ (fun z => τ (x,z)) '' region
  orient : ∀ x ∈ centers, ∀ z ∈ region, 0 ≤ (fderiv ℝ (fun y => τ (x,y)) z).det

abbrev Sample := Bil3 × E3 × Frame

def evaluate (b : Sample) := K.weight b.1 b.2.1 * b.2.2.det

def Transition.parameters (L : Transition P R δ ψ) (p : E3 × E3) : Sample :=
  (scaledPullback g R ψ p.1, L.τ p, fderiv ℝ (fun z => L.τ (p.1,z)) p.2)

theorem Transition.diff (L : Transition P R δ ψ) {x : E3} (hx : x ∈ centers)
    (z : E3) (hz : z ∈ region) : DifferentiableAt ℝ (fun v => L.τ (x,v)) z := by
  have hs := L.smooth.contDiffAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds (show (x,z) ∈ centers ×ˢ domain from
      ⟨hx,region_sub hz⟩))
  exact (hs.differentiableAt (by simp)).comp (f := fun v => (x,v)) z (by fun_prop)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X}

theorem lifted_formula (L : Transition P R δ ψ) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (o : X) (x : E3) (hx : x ∈ centers) :
    (K.average P h hR hδ hd).f o (Φ (ψ x)) =
      ∫ z in region, dist (Φ (ψ z)) o / R * K.evaluate (L.parameters (x,z)) := by
  rw [K.average_formula]
  let f := fun v : E3 => dist (Φ (P.point (ψ x,v))) o / R
  change (∫ v, K.weight (g (ψ x)) v * f (R • v)) = _
  rw [K.chart_integral g R hR (L.full x hx) f,
    K.inverse_integral _ measurableSet_closedBall (L.diff hx) (L.inj x hx)
      (L.covers x hx) (L.orient x hx)]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  simp only [f, L.lift x hx z hz, evaluate, Transition.parameters]

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
