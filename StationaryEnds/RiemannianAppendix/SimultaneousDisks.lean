module

public import StationaryEnds.RiemannianAppendix.NormalDiskFamily
public import StationaryEnds.RiemannianAppendix.DiskLimits
public import StationaryEnds.RiemannianAppendix.VacuumDerivatives

/-!
# Simultaneous smooth disks above a marked metric limit

The hypotheses consist of the physical metric and distances, the
exterior volume contraction and the stationary equations at infinity.
One subsequence carries the marked limit, noncollapse and smooth
disk estimates throughout the interior band.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}
    {r₀ b : ℝ} {C : MetricConnection g} {J : C.CurvatureTower}

theorem intrinsic_segments (C : MetricConnection g)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) : UnitSegments Φ g := by
  intro x y hxy
  obtain ⟨A⟩ := Exponential.nonempty h C (Φ x)
  obtain ⟨v,hv,hd⟩ := A.reaches h ha (Φ y)
  rw [dist_comm] at hd
  have hT : 0 < ‖v‖ := hd ▸ dist_pos.mpr (Φ.injective.ne hxy)
  obtain ⟨hu,he⟩ := RadialMap.unit_vector hT
  let u := ‖v‖⁻¹ • v
  refine ⟨A.ray u,continuous_iff_continuousAt.mpr (fun t => (A.tangent u t).continuousAt),
    ?_,?_,fun t _ => ⟨A.vel u t,A.tangent u t,?_⟩⟩
  · simpa [Exponential.ray] using Φ.injective A.base
  · rw [hd,Exponential.ray,show ‖v‖ • u = v from he]
    exact Φ.injective hv
  · rw [A.speed,show ‖u‖ = 1 from hu,one_pow]

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

theorem simultaneous_disks (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hd : J.Decay Φ o r₀) (hS : Tendsto S atTop atTop) (ht : P.Thick μ) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, Nonempty (Disks (P.subseq hσ) g) := by
  obtain ⟨A⟩ := NormalDisk.prelimit h ha hd hS ht
  obtain ⟨σ,hσ,⟨D⟩⟩ := A.extraction h hS
  exact ⟨σ,hσ,⟨D.disks hσ hS h (intrinsic_segments C h ha)⟩⟩

variable [NoncompactSpace X] [μ.IsOpenPosMeasure]

theorem compact_disks (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hd : J.Decay Φ o r₀) (hb : 0 < b)
    (hS : Tendsto S atTop atTop) (hp : ∀ n, Pass μ Φ o b (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : PointedGH Φ o (S ∘ σ) (p ∘ σ),
      Q.Thick μ ∧ Nonempty (Disks Q g) := by
  obtain ⟨τ,hτ,P,ht⟩ := pointed_compactness G hr hb hS hp
  obtain ⟨σ,hσ,hd'⟩ := simultaneous_disks h ha hd (hS.comp hτ.tendsto_atTop) ht
  exact ⟨τ ∘ σ,hτ.comp hσ,P.subseq hσ,ht.subseq hσ,hd'⟩

open Completion.Coupled.Ernst (RawVacuumAt chartMetric Coords)

theorem vacuum_disks (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    {v : E3 → ℝ} {α : Coords → Coords}
    (hv : ∀ᶠ y in ADM.infinity, RawVacuumAt (chartMetric g) v α y)
    (hb : 0 < b) (hS : Tendsto S atTop atTop) (hp : ∀ n, Pass μ Φ o b (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : PointedGH Φ o (S ∘ σ) (p ∘ σ),
      Q.Thick μ ∧ Nonempty (Disks Q g) :=
  compact_disks h ha G hr (C.tower.vacuum_decay h ha o hr hv) hb hS hp

end StationaryEnds.RiemannianAppendix.Blowdown
