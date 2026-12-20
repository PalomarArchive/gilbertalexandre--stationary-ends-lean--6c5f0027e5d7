module

public import StationaryEnds.RiemannianAppendix.BlowdownTestGradient

/-!
# The physical Ernst estimate forces unit curvature

The test against the exterior Ernst equations is made before passage
to the limit. Only the scalar and radial parts of the metric curvature
appear, without a compactness hypothesis on either normalized potential.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {D : Y → RadialJacobi}
  {v w : E3 → ℝ} {K : Y → ℝ}

namespace PhysicalBand

def scalar (D : RadialJacobi) (K : ℝ) :=
  2 * (K - (D.a 1 * D.c 1 - D.b 1 ^ 2) + (D.κ₁ 1 + D.κ₂ 1))

structure Curvature (B : PhysicalBand Φ o g S U D) (C : MetricConnection g)
    (v w : E3 → ℝ) (K : Y → ℝ) : Prop where
  radial : ∀ t ∈ middle, ∀ y, let T := fun n => U n ∘ normalMap t (B.rays y).e
    ∀ (a : ℕ × E3 → E3) (a₀ : E3), Tendsto a (around 0) (𝓝 a₀) → transverse a₀ = 0 →
      Tendsto (fun p => C.ricci (T p.1 p.2) (fderiv ℝ (T p.1) p.2 (a p))) (around 0)
        (𝓝 ((t * (split a₀).1)^2 * ((D y).κ₁ t + (D y).κ₂ t)))
  trace : ∀ y, let T := fun n => U n ∘ normalMap 1 (B.rays y).e
    Tendsto (fun p => S p.1 ^ 2 * C.ernstEnergy v w (T p.1 p.2)) (around 0)
      (𝓝 (scalar (D y) (K y)))

namespace Curvature

variable {B : PhysicalBand Φ o g S U D} {C : MetricConnection g}
    (h : B.Curvature C v w K)

include h in
lemma small [Nonempty Y] (hS : Tendsto S atTop atTop) (hq : ∀ y, (D y).Quadratic)
    {t : ℝ} (ht : t ∈ middle) (y : Y) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,y), S p.1^4 *
      C.ricci (U p.1 p.2) (C.gradient (cut (U p.1)) (U p.1 p.2)) ≤ b^2 := by
  let A := (B.rays y).patch t (middle_band ht)
  have hh := h.radial t ht y _ _ (A.test_limit C.smooth) (A.test_radial C)
  rw [((hq y).shape (middle_band ht)).2.2.2,mul_zero] at hh
  apply A.around_transfer (P := fun n z => S n^4 *
    C.ricci (U n z) (C.gradient (cut (U n)) (U n z)) ≤ b^2) (band_pos (middle_band ht))
  exact ((hh.congr' (A.test_ricci C hS ht B.inj)).eventually
    (gt_mem_nhds (pow_pos hb 2))).mono fun _ h' => le_of_lt h'

variable [CompactSpace Y] [Nonempty Y] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ}

def tests (hal : AlignedNormals μ o r₀) (hS : Tendsto S atTop atTop)
    (hq : ∀ y, (D y).Quadratic) (h : B.Curvature C v w K) :
    EnergyTests μ Φ C S where
  K n := U n '' cylinder middle Y
  f n := cut (U n)
  mass := B.mass hal hS
  test := B.test C.smooth hS
  small b hb := by
    have hh := compact_uniform (K := cylinder middle Y) (P := fun n z => S n^4 *
      C.ricci (U n z) (C.gradient (cut (U n)) (U n z)) ≤ b^2) middle_compact
      (fun z hz => h.small hS hq hz.1 z.2 hb)
    filter_upwards [hh] with n hn
    rintro _ ⟨z,hz,rfl⟩
    exact hn z hz

include h in
theorem constant (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop)
    (hal : AlignedNormals μ o r₀) (hq : ∀ y, (D y).Quadratic)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) (y : Y) :
    K y = 1 := by
  let E := tests hal hS hq h
  have hon : E.OnEnd v w := B.stationary hS he
  let A := (B.rays y).patch 1 band_one
  have hd : 0 < density (A.H 0) := by
    rw [A.area]
    have h₁ := (D y).positive 1 band_one
    positivity
  have hz := E.zero A.param hp hS hon (B.covers y) hd (h.trace y)
  obtain ⟨ha,hc,hb,hr⟩ := (hq y).shape band_one
  rw [scalar,ha,hc,hb,hr] at hz
  linarith

include h in
theorem curvature (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop)
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    ∀ y, K y = 1 :=
  h.constant hp hS hal (fun y => (B.rays y).quadratic hp hg hS hal) he

end Curvature

end PhysicalBand

end StationaryEnds.RiemannianAppendix.Blowdown
