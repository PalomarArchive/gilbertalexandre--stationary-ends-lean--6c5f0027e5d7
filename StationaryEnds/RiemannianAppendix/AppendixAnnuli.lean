module

public import StationaryEnds.RiemannianAppendix.AnnularBands
public import StationaryEnds.RiemannianAppendix.AppendixCubic
public import StationaryEnds.RiemannianAppendix.BlowdownHarmonic

/-!
# Euclidean rescaled annuli for the intrinsic Riemannian metric

The exterior Ernst system supplies curvature estimates and flatness.
The two conclusions of Proposition 17 hold together with the sharp
Euclidean value of the asymptotic volume ratio.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Completion.Coupled.Ernst

variable {g : E3 → Bil3} {v w : E3 → ℝ} {α : Coords → Coords}

namespace Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

/-- Conclusions on arbitrary marked sequences and a single covering chain. -/
structure RescaledAnnuli (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) : Prop where
  sequential : ∀ {η : ℝ}, 0 < η → ∀ {S : ℕ → ℝ} {p : ℕ → E3},
    Tendsto S atTop atTop → (∀ n, Pass μ Φ o η (S n) (p n)) →
    ∃ e : ℕ → ShellChart, (∀ n, p n ∈ (e n).F '' standardAnnulus) ∧
      SmoothAnnularLimit Φ o g S e
  dyadic : ∀ {η : ℝ}, 0 < η → η < π * 4 / 3 / 2 * (1/20) ^ 3 →
    ∃ (A : ShellChain) (p : ℕ → E3),
      A.r = (fun x => dist (Φ x) o) ∧ SmoothAnnularLimit Φ o g A.S A.e ∧
      (∀ j, Pass μ Φ o η (A.S j) (p j) ∧ p j ∈ (A.e j).F '' standardAnnulus ∧
        p (j+1) ∈ (A.e j).F '' standardAnnulus) ∧
      ∀ᶠ j in atTop, ∀ x, 1 ≤ dist (Φ x) o / A.S j → dist (Φ x) o / A.S j ≤ 5 / 2 →
        x ∈ (A.e j).F '' standardAnnulus ∧ (3 / 2 ≤ dist (Φ x) o / A.S j →
          x ∈ (A.e (j+1)).F '' standardAnnulus)
  ratio : Tendsto (fun R : ℝ => μ.real (ball o R) / R^3) atTop (𝓝 (π*4/3))

variable [ProperSpace X] [BorelSpace X]

theorem Physical.harmonic_rescaled (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    RescaledAnnuli μ Φ o g := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : LocallyConnectedSpace X := Φ.symm.locallyConnectedSpace
  let : ConnectedSpace X := Φ.surjective.connectedSpace Φ.continuous
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨r₀,⟨G,_⟩,hr,hst⟩ := ((h.comparison_of_harmonic ha o hv).and
    ((eventually_ge_atTop 0).and ((at_infinity_iff Φ o).mp hv))).exists
  have he := hv
  rw [Completion.infinity_eq_cocompact] at he
  have hd := h.connection.tower.stationary_decay h ha o hr he
  obtain ⟨_,b,hb,ht,_⟩ := h.cubic_growth ha hd hr
    (fun y hy => h.connection.ricci_nonneg (hst y hy))
  obtain ⟨N,hN,hc⟩ := G.shell_cover hr
  have hj := h.harmonic_jets ha o hv
  refine ⟨fun {_} hη {_} {_} hS hp => sequential_shells hj hη hS hp,
    fun hη hη' => dyadic_shells hj hN hc hb ht hη hη',?_⟩
  obtain ⟨A,_,_,hL,_,hB⟩ := dyadic_shells hj hN hc hb ht
    (η := π * 4 / 3 / 4 * (1/20) ^ 3) (by positivity) (by linarith [pi_pos])
  have heq := hL.ratio A.S_pos A.S_tendsto
    (hB.mono fun _ hj x hx hx' => (hj _ hx (by linarith)).1) h ht
  rwa [← heq]

theorem Physical.vacuum_rescaled (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x) :
    RescaledAnnuli μ Φ o g := by
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth h.smooth)
  exact h.harmonic_rescaled ha o (hw.mono fun _ hx => hx.2)

end Blowdown

open Blowdown Completion.Geometry

/-- Proposition 17. Neither curvature estimates nor noncollapse are additional inputs. -/
theorem euclidean_rescaled_annuli (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x u v, g x u v = g x v u) (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (o : E3) (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    let C := MetricConnection.leviCivita hg hs hp
    CompleteSpace (Space C) → RescaledAnnuli (measure C) (chart C) (chart C o) g := by
  intro C hc
  let := (physical C).proper_of_metric (approximates C)
  exact (physical C).harmonic_rescaled (approximates C) _ hv

theorem euclidean_rescaled_vacuum (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x u v, g x u v = g x v u) (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (o : E3) (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x) :
    let C := MetricConnection.leviCivita hg hs hp
    CompleteSpace (Space C) → RescaledAnnuli (measure C) (chart C) (chart C o) g := by
  intro C hc
  let := (physical C).proper_of_metric (approximates C)
  exact (physical C).vacuum_rescaled (approximates C) _ hv

end StationaryEnds.RiemannianAppendix
