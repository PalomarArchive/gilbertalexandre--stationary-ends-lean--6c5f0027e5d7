module

public import StationaryEnds.RiemannianAppendix.BlowdownGauss
public import StationaryEnds.RiemannianAppendix.BlowdownCurvatureDisk

/-!
# Annuli from smooth Gaussian column compactness

The limit assumptions are geometric. The radial Jacobi fields and
the curvature used by the Ernst estimate are derived from the limiting
metric of the physical sequence. The Gauss curvature used in the link
classification is computed on the induced metric at radius one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Completion.Coupled.Ernst

variable {X : Type*} [MetricSpace X]

structure ColumnLimit (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3)
    (S : ℕ → ℝ) (p : ℕ → E3) where
  link : Type
  [metric : MetricSpace link]
  [compact : CompactSpace link]
  U : ℕ → ℝ × link → E3
  inj : ∀ᶠ n in atTop, InjOn (U n) (cylinder radii link)
  pointed : ∀ᶠ n in atTop, p n ∈ U n '' cylinder radii link
  column : ∀ y, Column Φ o g S U y
  L : PolarLink link (fun y => (column y).curvature)
  minimizing : L.Minimizing
  arc : L.ArcLength
  atlas : PolarAtlas L (fun y => (column y).e)

attribute [instance] ColumnLimit.metric ColumnLimit.compact

variable {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {p : ℕ → E3}
  {v w : E3 → ℝ} [MeasurableSpace X] {μ : Measure X} {r₀ : ℝ}

def ColumnCompactness (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) :=
  Limits μ Φ o (fun S p => Nonempty (ColumnLimit Φ o g S p))

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

def ColumnLimit.disk (P : ColumnLimit Φ o g S p)
    (C : MetricConnection g) (hp : Physical μ Φ g) (hal : AlignedNormals μ o r₀)
    (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    CurvatureDisk Φ o C v w S p :=
  letI : MeasurableSpace P.link := borel P.link
  letI : BorelSpace P.link := ⟨rfl⟩
  let hc := fun y => (P.column y).cone C hp hg hS hal he
  { link := P.link
    K := fun y => (P.column y).curvature
    D := fun _ => Round.ray
    U := P.U
    B := ⟨P.inj,fun y => (hc y).rays C hS⟩
    pointed := P.pointed
    curvature := by
      constructor
      · intro t ht y T a a₀ ha hr
        have hu := (hc y).radial_limit C hS (middle_band ht) ha hr
        simp only [Round.ray,add_zero,mul_zero]
        exact hu
      · intro y T
        simp only [PhysicalBand.scalar,Round.ray,inv_one,mul_one,zero_pow
          (by norm_num : 2 ≠ 0),sub_zero,add_zero]
        exact (hc y).scalar_limit C hS he
    L := P.L
    minimizing := P.minimizing
    arc := P.arc
    atlas := P.atlas }

namespace ColumnCompactness

variable (hc : ColumnCompactness μ Φ o g) (C : MetricConnection g)
  (hp : Physical μ Φ g) (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
  (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x)

include hc C hp hal hg he

theorem curvature : CurvatureCompactness μ Φ o C v w := by
  intro a ha S p hS h
  obtain ⟨σ,hσ,⟨P⟩⟩ := hc a ha S p hS h
  exact ⟨σ,hσ,⟨P.disk C hp hal hg (hS.comp hσ.tendsto_atTop) he⟩⟩

theorem measured : Measured μ Φ o g :=
  (hc.curvature C hp hal hg he).measured hp hal hg he

theorem annuli : LocalAnnuli μ Φ o (ExtendedJets g) :=
  (hc.measured C hp hal hg he).annuli hp hal

theorem metricAnnuli : MetricAnnuli μ Φ o g :=
  (hc.measured C hp hal hg he).metricAnnuli hp hal

end ColumnCompactness

end StationaryEnds.RiemannianAppendix.Blowdown
