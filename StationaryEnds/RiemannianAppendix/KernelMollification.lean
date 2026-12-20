module

public import StationaryEnds.RiemannianAppendix.CurvatureCharts

/-!
# Mollifying a bounded scalar field on a possibly collapsed annulus
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open _root_.StationaryEnds.RiemannianAppendix.Lift
open Kernel
open scoped ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g}
  {a ε δ R D : ℝ} {p o : X} {P : Endpoint C} {k : ℕ}

namespace Kernel

variable (K : Kernel δ)

def mollify (P : Endpoint C) (Φ : E3 ≃ₜ X) (R : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ v, f (transfer P Φ R (Φ.symm x) v) ∂K.tangent (g (Φ.symm x))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem scalar_formula {ψ : E3 → E3} (L : Transition P R δ ψ)
    (hR : 0 < R) (f : X → ℝ) (x : E3) (hx : x ∈ centers) :
    K.mollify P Φ R f (Φ (ψ x)) =
      ∫ z in region, f (Φ (ψ z)) * K.evaluate (L.parameters (x,z)) := by
  rw [mollify,Φ.symm_apply_apply,tangent_integral]
  let u := fun v : E3 => f (Φ (P.point (ψ x,v)))
  change (∫ v, K.weight (g (ψ x)) v * u (R • v)) = _
  rw [K.chart_integral g R hR (L.full x hx) u,
    K.inverse_integral _ measurableSet_closedBall (L.diff hx) (L.inj x hx)
      (L.covers x hx) (L.orient x hx)]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  simp only [u, L.lift x hx z hz, evaluate, Transition.parameters]

omit [ProperSpace X] [BorelSpace X] in
theorem close (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) {L : ℝ} (hL : 0 ≤ L) {f : X → ℝ}
    (hf : ∀ x y, dist (f x) (f y) ≤ L / R * dist x y) (x : X) :
    |K.mollify P Φ R f x - f x| ≤ L * δ := by
  let T := transfer P Φ R (Φ.symm x)
  let m := K.tangent (g (Φ.symm x))
  obtain ⟨W,hW⟩ := C.exists_orthonormal (Φ.symm x)
  have : IsProbabilityMeasure m := K.tangent_prob hW
  have hc : Continuous T := (transfer_cont P Φ R).comp (continuous_const.prodMk continuous_id)
  have hf' : Continuous f := (LipschitzWith.of_dist_le_mul
    (K:=(L/R).toNNReal) (f:=f) (by
      intro p q
      rw [Real.coe_toNNReal _ (div_nonneg hL hR.le)]
      exact hf _ _)).continuous
  have he : ∀ᵐ v ∂m, ‖f (T v) - f x‖ ≤ L*δ := by
    filter_upwards [K.tangent_support (g (Φ.symm x))] with v hv
    have hd := transfer_distance P h hR (Φ.symm x) v
    rw [Φ.apply_symm_apply] at hd
    rw [← dist_eq_norm]
    refine (hf _ _).trans ((mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_left (K.norm_bound hδ hv).le hR.le))
      (div_nonneg hL hR.le)).trans (le_of_eq ?_))
    field_simp
  have hi := Integrable.of_bound (f:=fun v => f (T v) - f x)
    (((hf'.comp hc).sub continuous_const).aestronglyMeasurable) _ he
  have hu : Integrable (fun v => f (T v)) m := by
    have hj : Integrable (fun v => f (T v) - f x + f x) m := hi.add (integrable_const (f x))
    simpa only [sub_add_cancel] using hj
  have hp := norm_integral_le_of_norm_le_const he
  rw [integral_sub hu (integrable_const _),integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs,mul_one] at hp
  exact hp

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem scalar_jets {B M : ℝ} (hB : 0 ≤ B) {f : X → ℝ} (hf : Continuous f)
    (hf₀ : ∀ q, 0 ≤ f q) (hf₁ : ∀ q, f q ≤ M) {ψ : E3 → E3} (hψ : Continuous ψ)
    (L : Transition P R δ ψ) (hR : 0 < R)
    (he : ∀ q ∈ centers ×ˢ domain, JetAt k B (K.evaluate ∘ L.parameters) q)
    (x : E3) (hx : x ∈ centers) :
    JetAt k (B * (M * volume.real region)) (K.mollify P Φ R f ∘ Φ ∘ ψ) x := by
  have hs : ContDiffOn ℝ ∞ (K.evaluate ∘ L.parameters) (centers ×ˢ domain) :=
    fun q hq => (he q hq).smooth.contDiffWithinAt
  have hb (j : ℕ) (hj : j ≤ k) (y : E3) (hy : y ∈ centers) (z : E3) (hz : z ∈ region) :
      ‖iteratedFDeriv ℝ j (K.evaluate ∘ L.parameters) (y,z)‖ ≤ B :=
    (he (y,z) ⟨hy,region_sub hz⟩).bound j hj
  obtain ⟨hu,hj⟩ := integral_control (s := centers) (t := domain) (A := region)
    (f := K.mollify P Φ R f ∘ Φ ∘ ψ) (F := K.evaluate ∘ L.parameters)
    (u := f ∘ Φ ∘ ψ)
    isOpen_ball isOpen_ball (isCompact_closedBall _ _) region_sub
    hs hB hb (hf.comp (Φ.continuous.comp hψ)) (fun _ => hf₀ _) (fun _ _ => hf₁ _)
    (K.scalar_formula L hR f)
  exact ⟨hu.contDiffAt (isOpen_ball.mem_nhds hx),fun j h => hj j h x hx⟩

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
