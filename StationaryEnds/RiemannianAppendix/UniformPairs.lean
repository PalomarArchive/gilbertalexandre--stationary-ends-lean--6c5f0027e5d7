module

public import StationaryEnds.RiemannianAppendix.InteriorLifts

/-!
# Uniform charts at all centers of a truncated piece
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)

open Kernel Straighten

variable {b c ρ M : ℝ}

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
def LiftPair.restrict (U : J.LiftPair x b c ρ M) {s B : ℝ} (hs : s ≤ ρ) (hB : M ≤ B) :
    J.LiftPair x b c s B where
  p := U.p
  mem := U.mem
  E := U.E
  φ := U.φ
  zero := U.zero
  size := U.size
  jets t z hz := (U.jets t z hz).mono le_rfl hB
  side := U.side
  cover y hy hxy := U.cover y hy (hxy.trans (mul_le_mul_of_nonneg_right hs (decade_pos _ _).le))
  boundary i y hy hxy :=
    U.boundary i y hy (hxy.trans (mul_le_mul_of_nonneg_right hs (decade_pos _ _).le))

theorem uniform_pairs (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hbt : b ≤ thickness w L)
    (hw' : w ≤ 1) (hc : c ∈ Ioc (0:ℝ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
      {Φ : E3 ≃ₜ X} {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      {o : X} {g : E3 → Bil3} {C : MetricConnection g} {σ : Averages X} {n : ℕ}
      {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g} {hw : 0 < w}
      {r₀ : ℝ} {G : ExteriorNormals μ o r₀} (J : Truncation A h hw G)
      (_Q : Controls g Φ D L), ∀ x ∈ J.S, Nonempty (J.LiftPair x b c ρ M) := by
  obtain ⟨s,hs,B,hB,hF⟩ := flatten liftOrder_two (show 1 ≤ phaseBound b D w from le_max_left _ _) hc.1
  let ℓ := min (c/3) (s/6)
  have hℓ : 0 < ℓ := lt_min (by linarith [hc.1]) (by linarith [hs.1])
  obtain ⟨T,hT,hj⟩ := JetAt.compact (isCompact_closedBall (0:E3) 3)
    (f:=ℓ • (id : E3 → E3)) (fun _ _ => by change ContDiffAt ℝ ∞ (fun x : E3 => ℓ • x) _; fun_prop)
    liftOrder
  refine ⟨b*ℓ,mul_pos hb hℓ,max B T,hB.trans (le_max_left _ _),?_⟩
  intro X _ _ _ _ _ _ Φ μ _ _ o g C σ n A h hw r₀ G J Q x hx
  by_cases hfar : ∀ i, ∀ y ∈ J.surface i, 3*(b*ℓ) * decade n J.k < dist x y
  · exact J.interior_lifts Q hx hb hℓ (by linarith [show ℓ ≤ c/3 from min_le_left _ _])
      le_rfl (fun z hz => (hj z hz).mono le_rfl (le_max_right _ _)) hfar
  push Not at hfar
  obtain ⟨i,y,hy,hxy⟩ := hfar
  obtain ⟨E,P,he⟩ := J.phase_exists Q ha hb hba hbt hw' hy
  obtain ⟨F⟩ := hF P
  rw [dist_comm] at hxy
  have hρ : 2 * (3 * (b*ℓ)) ≤ b*s := by
    linarith [mul_le_mul_of_nonneg_left (show ℓ ≤ s/6 from min_le_right _ _) hb.le]
  obtain ⟨U⟩ := J.boundary_lifts Q hb hbt hc.2 hs.2 hρ hy hxy E P he F
  exact ⟨LiftPair.restrict J U (by linarith [mul_pos hb hℓ]) (le_max_left _ _)⟩

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
