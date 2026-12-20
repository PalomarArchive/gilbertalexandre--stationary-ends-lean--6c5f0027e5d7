module

public import StationaryEnds.RiemannianAppendix.SpinPhysicalEstimate
public import StationaryEnds.RiemannianAppendix.SpinBudgetMass
public import StationaryEnds.RiemannianAppendix.AngularEnergy

/-!
# Boundary restrictions and the common frame scale
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Spin

theorem TorusParameter.restriction_zero_iff {P : Type*} [MetricSpace P]
    (T : TorusParameter P) (f : C(P,Circle)) :
    T.restriction f = 0 ↔ Even (winding f T.meridian) ∧ Even (winding f T.longitude) := by
  have he (a : ℤ) : (a : ZMod 2) = 0 ↔ Even a := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_num
  constructor
  · intro h
    exact ⟨(he _).mp (congrFun h 0), (he _).mp (congrFun h 1)⟩
  rintro ⟨h,k⟩
  funext i
  fin_cases i
  · exact (he _).mpr h
  exact (he _).mpr k

namespace Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

theorem common_frame {M : ℝ} {i : J.Index} (Y : J.Orient i)
    (hY : Y.A.ControlledFrame C M) :
    ∃ G' : Plane → ℝ, (∀ z, 0 ≤ G' z) ∧
      IntegrableOn (fun z => G' z * Y.A.element g z) square ∧
      (∫ z in square, G' z * Y.A.element g z) ≤ M * (∫ z in square, Y.A.element g z) ∧
      TangentBound C Y.A.u (decade n J.k) G' := by
  obtain ⟨G',hn,hi,hm,hb⟩ := hY
  refine ⟨G',hn,hi,hm,fun z v => ?_⟩
  exact (mul_le_mul_of_nonneg_right (J.scale_bound i).1 (sqrt_nonneg _)).trans (hb z v)

variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

variable {l r m : ℕ} {δ B D' M : ℝ} (T : NetPartition (J.Point Q) l δ) {c : Cochain l}

theorem phase_trace (hc : Cocycle T.graph c) {f : E3 → ℝ} {D₁ : Stokes.Form E3}
    (hf : SmoothPhase (Φ ⁻¹' J.S) f D₁)
    (hm : ∀ p, (f (Φ.symm ((J.domain Q).e p)) : Circle) = T.map hc p)
    (j : Fin J.count) (ht : T.Tangential ((J.block Q U H Y W).G.parameter j) D') :
    ∃ F : Plane → ℝ, Trace (Φ ⁻¹' J.S) f D₁ (Y (J.enumerate j)).A.u
      (J.defining (J.enumerate j) ∘ Φ) F
      (winding (T.map hc) ((J.block Q U H Y W).G.parameter j).meridian)
      (winding (T.map hc) ((J.block Q U H Y W).G.parameter j).longitude) := by
  let P := (J.block Q U H Y W).G.parameter j
  obtain ⟨F,hF,he⟩ := P.lifts (T.map hc)
  refine ⟨F,J.spinDefining (Y _),hf,P.periods (ht.smooth_real hc hF he) _ he,?_⟩
  intro z
  refine (he z).trans ((hm (P.φ z)).symm.trans ?_)
  exact congrArg (fun x => (f x : Circle)) (J.phase_center Q U H Y W j z)

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
