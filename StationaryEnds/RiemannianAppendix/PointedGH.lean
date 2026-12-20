module

public import StationaryEnds.RiemannianAppendix.BlowdownAssembly

/-!
# Pointed convergence on large annular neighborhoods

The realization maps preserve the marked point exactly. Their rescaled
distortions and radial errors tend uniformly to zero. A uniform
neighborhood of the interior band admits arbitrarily close approximants
and the prelimit balls there carry a quantitative lower volume bound.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3}

def interiorBand : Set ℝ := Icc (1/20) 30

structure PointedGH (Φ : E3 ≃ₜ X) (o : X) (S : ℕ → ℝ) (p : ℕ → E3) where
  Z : Type
  [metric : MetricSpace Z]
  [compact : CompactSpace Z]
  z₀ : Z
  s : Z → ℝ
  continuous : Continuous s
  l : ℕ → Z → X
  pointed : ∀ n, l n z₀ = Φ (p n)
  unit : s z₀ = 1
  radial : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z : Z,
    |dist (l n z) o / S n - s z| < ε
  distortion : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z y : Z,
    |dist (l n z) (l n y) / S n - dist z y| < ε

attribute [instance] PointedGH.metric PointedGH.compact

namespace PointedGH

variable (P : PointedGH Φ o S p)

/-- A fixed physical ball at every interior lift is exhausted to
vanishing relative error and has Euclidean-order volume from below. -/
def Thick [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ δ ν : ℝ, 0 < δ ∧ δ ≤ 1/10000 ∧ 0 < ν ∧
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z, P.s z ∈ interiorBand →
      ∀ q ∈ ball (P.l n z) (δ*S n), ∃ y, dist q (P.l n y) < ε*S n) ∧
    (∀ᶠ n in atTop, ∀ z, P.s z ∈ interiorBand →
      ∀ a : ℝ, 0 < a → a ≤ δ →
        ν * (a*S n)^3 ≤ μ.real (ball (P.l n z) (a*S n/100)))

def subseq {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    PointedGH Φ o (S ∘ σ) (p ∘ σ) where
  Z := P.Z
  z₀ := P.z₀
  s := P.s
  continuous := P.continuous
  l := P.l ∘ σ
  pointed n := P.pointed (σ n)
  unit := P.unit
  radial ε hε := hσ.tendsto_atTop.eventually (P.radial ε hε)
  distortion ε hε := hσ.tendsto_atTop.eventually (P.distortion ε hε)

theorem Thick.subseq [MeasurableSpace X] {μ : Measure X} {P : PointedGH Φ o S p}
    (h : P.Thick μ) {σ : ℕ → ℕ} (hσ : StrictMono σ) : (P.subseq hσ).Thick μ := by
  obtain ⟨δ,ν,hδ,hδ',hν,ha,hv⟩ := h
  exact ⟨δ,ν,hδ,hδ',hν,fun ε hε => hσ.tendsto_atTop.eventually (ha ε hε),
    hσ.tendsto_atTop.eventually hv⟩

theorem radial_tendsto (z : P.Z) :
    Tendsto (fun n => dist (P.l n z) o / S n) atTop (𝓝 (P.s z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact (P.radial ε hε).mono fun n h => by simpa only [Real.dist_eq] using h z

theorem dist_tendsto (z y : P.Z) :
    Tendsto (fun n => dist (P.l n z) (P.l n y) / S n) atTop (𝓝 (dist z y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact (P.distortion ε hε).mono fun n h => by simpa only [Real.dist_eq] using h z y

theorem radial_lipschitz (hS : Tendsto S atTop atTop) : LipschitzWith 1 P.s := by
  apply LipschitzWith.of_dist_le_mul
  intro z y
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  refine le_of_tendsto_of_tendsto ((P.radial_tendsto z).sub (P.radial_tendsto y)).abs
    (P.dist_tendsto z y) ?_
  filter_upwards [hS.eventually (eventually_gt_atTop 0)] with n hn
  rw [← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hn.le

end PointedGH

end StationaryEnds.RiemannianAppendix.Blowdown
