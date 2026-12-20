module

public import StationaryEnds.RiemannianAppendix.DetectionTheory
public import StationaryEnds.RiemannianAppendix.AngularEnergy

/-!
# Short representatives with a controlled angular frame
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

def ControlledSurvival (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → ∀ Q : Controls g Φ D L, ∀ hw : 0 < w, w ≤ 1 →
    ∀ N : ℕ, ∀ᶠ K : ℝ in atTop, ∀ H : Uniform N D w L K, ∀ M : ℝ, 0 < M → ∀ c₀ : ℝ, 0 < c₀ →
      ∃ c ∈ Ioc (0:ℝ) c₀, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        ∀ J : Truncation A h hw G, ∀ U : AnnularNet o (decade n J.k) (thickness w L) N,
        ∀ Y : ∀ i, J.Orient i, ∀ W : SheetAtlas (J.Point Q) K,
          (∀ i, (Y i).A.ControlledFrame C M) →
          (J.block Q U H Y W).G.mass < ε → Nonempty (Carried (J.block Q U H Y W).G c)

end StationaryEnds.RiemannianAppendix.Cut
