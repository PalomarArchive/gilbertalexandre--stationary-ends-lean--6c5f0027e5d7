module

public import StationaryEnds.RiemannianAppendix.LiftTransition
public import StationaryEnds.RiemannianAppendix.MetricGeometry
public import StationaryEnds.RiemannianAppendix.MinimizingReach

/-!
# Uniform radial averages from normal coordinate estimates

The lift scale and the smoothing radius are fixed before choosing
any annulus. The input concerns only the metric in tangent coordinates.
The construction supplies the kernels, gradient, covering, regularity
and all the bounds needed to select a regular level.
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
  {a ε : ℝ} {k : ℕ}

def chartMetric {x : X} (A : C.Exponential Φ x) (a R : ℝ) :=
  scaledPullback g (a*R) (chart A a R)

theorem smoothing_of_jets (C : MetricConnection g) (h : Physical μ Φ g)
    (hlen : LengthApprox Φ g) (ha : 0 < a) (ha' : a ≤ 1) (he : Tolerance ε)
    (hk : liftOrder ≤ k) (D : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (o : X) (R : ℝ), 0 < R →
      (∀ p, R ≤ dist p o → dist p o < 2*R → ∀ A : C.Exponential Φ p,
        Near (chartMetric A a R) ε ∧ ∀ u ∈ closedBall (0:E3) 10,
          JetAt (k+2) D (chartMetric A a R) u) →
      ∃ W : Smoothing o R a M, NormalAverage C Φ W ∧
        ∀ p, R ≤ dist p o → dist p o < 2*R → Sard.Bound k M (W.g o ∘ W.φ p) := by
  let δ := a/200
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/100 := by unfold δ; linarith
  have hd' : δ ≤ a/8 := by unfold δ; linarith
  obtain ⟨K⟩ := Kernel.exists_kernel hδ
  obtain ⟨P⟩ := C.exists_endpoint h
  obtain ⟨B,hB,hb⟩ := uniform_inverse he k D
  have hc : 0 < (a^2)^3 * (9/10) := by positivity
  obtain ⟨M,hM,hm⟩ := K.uniform_smoothing h P hδ hd ha ha' hc hB hk
  refine ⟨M,hM,fun o R hR hj => ?_⟩
  let A (p : X) := Classical.choice (Exponential.nonempty h C p)
  have hr (p : X) : (A p).Reaches := (A p).reaches h hlen
  have hh (p : X) (hp : R ≤ dist p o) (hp' : dist p o < 2*R) :
      ∃ L : Transition P R δ (chart (A p) a R), L.Control k ((a^2)^3 * (9/10)) B := by
    obtain ⟨h₁,h₂⟩ := hj p hp hp' (A p)
    exact hb P hR ha ha' hδ hd' (chart (A p) a R) (chart_smooth (A p) a R) h₁ h₂
  obtain ⟨W,_,hw,hφ,hu⟩ := hm o R hR A hr hh
  exact ⟨W,⟨hw,fun p _ _ => ⟨A p,by rw [hφ]⟩⟩,hu⟩

theorem uniform_of_jets (C : MetricConnection g) (h : Physical μ Φ g)
    (hlen : LengthApprox Φ g) (o : X) (ha : 0 < a) (ha' : a ≤ 1) (he : Tolerance ε)
    {D : ℝ} (hj : ∀ᶠ R : ℝ in atTop, ∀ p, R ≤ dist p o → dist p o < 2*R →
      ∀ A : C.Exponential Φ p, Near (chartMetric A a R) ε ∧
        ∀ u ∈ closedBall (0:E3) 10, JetAt (liftOrder+2) D (chartMetric A a R) u) :
    ∃ σ : Averages X, ∃ M : ℝ, 0 < M ∧ UniformAverages C Φ o σ a M := by
  let δ := a/200
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/100 := by unfold δ; linarith
  have hd' : δ ≤ a/8 := by unfold δ; linarith
  obtain ⟨K⟩ := Kernel.exists_kernel hδ
  obtain ⟨P⟩ := C.exists_endpoint h
  obtain ⟨B,hB,hb⟩ := uniform_inverse he liftOrder D
  have hc : 0 < (a^2)^3 * (9/10) := by positivity
  let A (p : X) := Classical.choice (Exponential.nonempty h C p)
  have hr (p : X) : (A p).Reaches := (A p).reaches h hlen
  refine ⟨K.averages P h hδ hd, K.uniform P h hδ hd ha ha' hc hB A hr ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hj] with R hR hJ p hp hp'
  obtain ⟨h₁,h₂⟩ := hJ p hp hp' (A p)
  exact hb P hR ha ha' hδ hd' (chart (A p) a R) (chart_smooth (A p) a R) h₁ h₂

end StationaryEnds.RiemannianAppendix.Cut
