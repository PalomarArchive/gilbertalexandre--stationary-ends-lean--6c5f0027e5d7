module

public import StationaryEnds.RiemannianAppendix.SpinPhaseTrace

/-!
# Normalized mass detected by a single odd boundary restriction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Spin

def Spin.massCost (m r : ℕ) (B D' M D w L T : ℝ) :=
  volumeBudget M (liftBudget m B) (bandWidth m r D'/D') +
  100 * edgeBudget (liftBudget m B) D w L + 100 * liftBudget m B * T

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

variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

variable {l r m : ℕ} {δ B D' M : ℝ} (T : NetPartition (J.Point Q) l δ) {c : Cochain l}

set_option maxHeartbeats 1200000 in
theorem odd_mass {κ J₀ : ℝ} (hκ : 0 < κ) (hp : PhysicalEstimate C κ)
    (hJ : 0 < J₀) (hY : ∀ i, (Y i).A.ControlledFrame C J₀)
    (hT : T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B)
    (ht : ∀ i, T.Tangential ((J.block Q U H Y W).G.parameter i) D')
    (Z : NormalLifts T (J.block Q U H Y W).G.parameter r D') (hB : 0 < B) (hD : 0 < D')
    (hn : l ≤ m) (hc : Cocycle T.graph c) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound m)
    (hM : 0 < M) (hs : C.SectionBound Φ o r₀ M) (hr : r₀ ≤ decade n J.k)
    (j₀ : Fin J.count)
    (ho : ((J.block Q U H Y W).G.parameter j₀).restriction (T.map hc) ≠ 0)
    (he : ∀ j ≠ j₀, ((J.block Q U H Y W).G.parameter j).restriction (T.map hc) = 0) :
    π^2 * bandWidth m r D' ≤ κ *
      (massCost m r B D' M D w L J₀ * (J.block Q U H Y W).G.mass) := by
  obtain ⟨f,D₁,Rmp,hf,hm,hj,hwid,ha,hvol,hedge,hreg⟩ :=
    J.phase_budgets Q U H Y W T hT Z hB hD hn hc hb hM hs hr
  choose F hF using fun j => J.phase_trace Q U H Y W T hc hf hm j (ht j)
  choose G' hG hi hmean htan using fun j =>
    J.common_frame (Y (J.enumerate j)) (hY _)
  let P := (J.block Q U H Y W).G.parameter
  let V := volumeBudget M (liftBudget m B) (bandWidth m r D'/D')
  let E := edgeBudget (liftBudget m B) D w L
  have hH : 0 ≤ liftBudget m B := by unfold liftBudget; positivity
  have hV : 0 ≤ V := volumeBudget_nonneg hM hH (div_pos (bandWidth_pos _ _ _) hD)
  have hE : 0 ≤ E := edgeBudget_nonneg hH Q.D_pos hw Q.L_pos
  have hR := decade_pos n J.k
  have hbound := hp (m := j₀) (P := Rmp) (G := G') (F := F)
    (a := fun i => winding (T.map hc) (P i).meridian)
    (b := fun i => winding (T.map hc) (P i).longitude)
    (k := fun i => J.defining (J.enumerate i) ∘ Φ)
    (W := fun x => V * density (g x) / (decade n J.k)^3)
    (B := fun j z => E * areaElement g (Y (J.enumerate j)).A.u z / (decade n J.k)^2)
    (J.stokes_unit Y) (Φ.isCompact_preimage.mpr J.compact) (J.frontier_null Y)
    (fun _ => abs_one) hf ha hF (fun j => hreg _ (Y _) (F j) (hF j).value)
    (fun i hi => ((P i).restriction_zero_iff _).mp (he i hi))
    (fun h => ho (((P j₀).restriction_zero_iff _).mpr h)) hR hH
    (fun x hx v hv => (hj x hx v v hv hv).1) hvol (fun _ => hedge _ (Y _)) htan
    (J.volume_integrable _) (fun _ => J.area_integrable (Y _) _)
    (fun i => J.frame_integrable (Y _) _ (hi i))
    (fun x _ => volume_term_nonneg hV hR _ x) (fun _ z _ => area_term_nonneg hE _ _ _ z) hG
  rw [hwid,Finset.sum_add_distrib,← add_assoc] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
  rw [massCost,add_mul]
  exact add_le_add (J.budget_mass Q U H Y W hV hE)
    (J.frame_mass Q U H Y W hH hJ.le hmean)

set_option maxHeartbeats 800000 in
theorem short_loop {κ J₀ : ℝ} (hκ : 0 < κ) (hp : PhysicalEstimate C κ)
    (hJ : 0 < J₀) (hY : ∀ i, (Y i).A.ControlledFrame C J₀)
    (hT : T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B)
    (ht : ∀ i, T.Tangential ((J.block Q U H Y W).G.parameter i) D')
    (Z : NormalLifts T (J.block Q U H Y W).G.parameter r D') (hB : 0 < B) (hD : 0 < D')
    (hn : l ≤ m) (hM : 0 < M) (hs : C.SectionBound Φ o r₀ M) (hr : r₀ ≤ decade n J.k)
    (hwedge : wedgeCost m D' * (J.block Q U H Y W).G.mass < 1)
    (hsmall : κ * (massCost m r B D' M D w L J₀ * (J.block Q U H Y W).G.mass) <
      π^2 * bandWidth m r D') :
    let R := (J.block Q U H Y W).G
    ∃ γ : RectLoop R.X, γ.length < 15*δ ∧ R.periods.cls γ ≠ 0 := by
  let J' := J.block Q U H Y W
  let R := J'.G
  have hcost : 0 ≤ wedgeCost m D' := by unfold wedgeCost; positivity
  have harea (i) : wedgeCost m D' * (R.parameter i).area < 1 :=
    (mul_le_mul_of_nonneg_left (area_le_size R.μ R.parameter i) hcost).trans_lt hwedge
  dsimp only
  by_contra! hshort
  obtain ⟨c,hc,hb,ho,he⟩ := R.periods.select R.parameter R.spans T hn R.minimize
    hD.le ht harea hshort J'.entry
  exact hsmall.not_ge
    (J.odd_mass Q U H Y W T hκ hp hJ hY hT ht Z hB hD hn hc hb hM hs hr J'.entry ho he)

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
