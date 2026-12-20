module

public import StationaryEnds.RiemannianAppendix.SpinSecondForm
public import StationaryEnds.RiemannianAppendix.SpinTrace

/-!
# Volume and boundary bounds on a regular physical band
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Spin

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

theorem volume_bound {M H δ : ℝ} {D₁ : Stokes.Form E3} {f : E3 → ℝ} {Rmp : Ramp}
    (hM : 0 < M) (hs : C.SectionBound Φ o r₀ M) (hr : r₀ ≤ decade n J.k) (hδ : 0 < δ)
    (hj : ∀ x ∈ Φ ⁻¹' J.S, ∀ u v, g x u u = 1 → g x v v = 1 →
      decade n J.k * |D₁ x u| ≤ H ∧
      decade n J.k ^ 2 * |fderiv ℝ D₁ x u v - D₁ x (C.Γ x u v)| ≤ H)
    (hlow : ∀ x ∈ Φ ⁻¹' J.S, Rmp.active (f x) →
      ∃ v, g x v v = 1 ∧ δ ≤ decade n J.k * |D₁ x v|) :
    ∀ x ∈ Φ ⁻¹' J.S, Rmp.active (f x) → ∀ u, Representative D₁ x u →
      bulkCost C u x ≤ volumeBudget M H δ * density (g x) / (decade n J.k)^3 := by
  intro x hx ha u hu
  have hd : decade n J.k < dist (Φ x) o :=
    lt_of_not_ge fun he => disjoint_left.mp J.away hx (mem_closedBall.mpr he)
  have hR := decade_pos n J.k
  have ht : |C.sectionCurvature u x| ≤ M/(decade n J.k)^2 :=
    (hs u x (hr.trans_lt hd)).trans
      (div_le_div_of_nonneg_left hM.le (by positivity) (pow_le_pow_left₀ hR.le hd.le 2))
  exact volume_cost C hR hδ ht (hj x hx) (hlow x hx ha) hu

variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

variable {l r m : ℕ} {δ B D' M : ℝ} (T : NetPartition (J.Point Q) l δ) {c : Cochain l}

/-- The selected ramp has uniform width. Both density majorants are
independent of the selected lift, representative and point. -/
theorem phase_budgets (hT : T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B)
    (Z : NormalLifts T (J.block Q U H Y W).G.parameter r D') (hB : 0 < B) (hD : 0 < D')
    (hn : l ≤ m) (hc : Cocycle T.graph c) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound m)
    (hM : 0 < M) (hs : C.SectionBound Φ o r₀ M) (hr : r₀ ≤ decade n J.k) :
    ∃ f D₁, ∃ Rmp : Ramp, SmoothPhase (Φ ⁻¹' J.S) f D₁ ∧
      (∀ p, (f (Φ.symm ((J.domain Q).e p)) : Circle) = T.map hc p) ∧
      (∀ x ∈ Φ ⁻¹' J.S, ∀ u v, g x u u = 1 → g x v v = 1 →
        decade n J.k * |D₁ x u| ≤ liftBudget m B ∧
        decade n J.k ^ 2 * |fderiv ℝ D₁ x u v - D₁ x (C.Γ x u v)| ≤ liftBudget m B) ∧
      Rmp.width = bandWidth m r D' ∧ Active (Φ ⁻¹' J.S) Rmp f D₁ ∧
      (∀ x ∈ Φ ⁻¹' J.S, Rmp.active (f x) → ∀ u, Representative D₁ x u →
        bulkCost C u x ≤ volumeBudget M (liftBudget m B) (bandWidth m r D'/D') *
          density (g x) / (decade n J.k)^3) ∧
      (∀ i : J.Index, ∀ Y' : J.Orient i, BoundaryBound C Y'.A.u (J.defining i ∘ Φ) D₁
        (fun z => edgeBudget (liftBudget m B) D w L * areaElement g Y'.A.u z /
          (decade n J.k)^2)) ∧
      ∀ i : J.Index, ∀ Y' : J.Orient i, ∀ F : Plane → ℝ,
        (∀ z, (F z : Circle) = (f (Y'.A.u z) : Circle)) →
          Transverse Rmp Y'.A.u (J.defining i ∘ Φ) D₁ F := by
  obtain ⟨f,D₁,t₀,hf,hm,hj,ht,ht',hh⟩ := J.phase_band Q U H Y W T hT Z hB hD hn hc hb
  have hw' := bandWidth_pos m r D'
  have hδ := div_pos hw' hD
  let Rmp : Ramp := ⟨t₀,t₀+bandWidth m r D',ht,lt_add_of_pos_right _ hw',ht'⟩
  have hle {s} (ha : Rmp.active s) : Int.fract s ∈ Icc t₀ (t₀ + bandWidth m r D') :=
    ⟨ha.1.le,ha.2.le⟩
  have hlow (x) (hx : x ∈ Φ ⁻¹' J.S) (ha : Rmp.active (f x)) :
      ∃ v, g x v v = 1 ∧ bandWidth m r D'/D' ≤ decade n J.k * |D₁ x v| :=
    (hh _ (hle ha)).1 x hx (AddCircle.coe_fract _).symm
  refine ⟨f,D₁,Rmp,hf,hm,hj,add_sub_cancel_left _ _,?_,
    J.volume_bound hM hs hr hδ hj hlow,fun _ Y' => J.edge_bound Q hj Y',?_⟩
  · intro x hx ha hzero
    obtain ⟨v,_,hv⟩ := hlow x hx ha
    rw [hzero] at hv
    exact hδ.not_ge (by simpa using hv)
  intro i Y' F hF z ha
  obtain ⟨j,rfl⟩ := J.enumerate.surjective i
  obtain ⟨z',hz'⟩ := (Y (J.enumerate j)).A.image.symm.subset (Y'.A.mem z)
  have he : (Y (J.enumerate j)).A.u z' = Y'.A.u z := Φ.injective hz'
  have hp := (hh _ (hle ha)).2 j z'
  dsimp only at hp
  rw [he] at hp
  obtain ⟨v,_,hv,hv'⟩ := hp ((hF z).symm.trans (AddCircle.coe_fract _).symm)
  refine ⟨v,hv,fun hzero => hδ.not_ge ?_⟩
  simpa [hzero] using hv'

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
