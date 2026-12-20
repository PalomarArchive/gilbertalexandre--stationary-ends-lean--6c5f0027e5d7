module

public import StationaryEnds.RiemannianAppendix.PeriodGenerators
public import StationaryEnds.RiemannianAppendix.AngularSurface
public import StationaryEnds.RiemannianAppendix.CompactLength
public import StationaryEnds.RiemannianAppendix.CutIncidence

/-!
# From an embedded metric region to a block of the cut exhaustion

The oriented collars fix the central angular charts. All homology
coordinates, boundary inclusions and periods are constructed from
these charts in the given ambient Euclidean coordinates. Intrinsic
distance and compactness supply the minimizing arcs.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {S : Set X} {K : ℝ}

/-- A compact length region with an intrinsic measured metric, the
ambient two-sided boundary collars, and the internal retractions. -/
structure Embedded (Φ : E3 ≃ₜ X) (S : Set X) (K : ℝ) where
  P : Type
  [metric : MetricSpace P]
  [compact : CompactSpace P]
  [measurable : MeasurableSpace P]
  [borel : BorelSpace P]
  μ : Measure P
  [finite : IsFiniteMeasure μ]
  [positive : μ.IsOpenPosMeasure]
  intrinsic : Intrinsic P
  e : P → X
  continuous : Continuous e
  inj : Function.Injective e
  image : range e = S
  n : ℕ
  A : Fin n → AngularSurface
  B : ∀ i, Collar P (A i).torus K
  T : Fin n → Stokes.Tube
  cover : (⋃ i, range ((T i).slice 0)) = frontier (Φ ⁻¹' S)
  disjoint : Pairwise fun i j => Disjoint (T i).zone (T j).zone
  sign : ∀ i x, x ∈ (T i).zone → (Φ x ∈ S ↔ (T i).height x ≤ 0)
  center : ∀ i z, Φ ((T i).slice 0 z) = e (((A i).parameter (B i)).φ z)
  transport : SheetAtlas P K

attribute [instance] Embedded.metric Embedded.compact Embedded.measurable Embedded.borel
  Embedded.finite Embedded.positive

namespace Embedded

variable (D : Embedded Φ S K) (hs : IsConnected S)

def parameter (i : Fin D.n) := (D.A i).parameter (D.B i)

def region (hs : IsConnected S) : Stokes.Region D.n where
  K := Φ ⁻¹' S
  compact := Φ.isCompact_preimage.mpr (D.image ▸ isCompact_range D.continuous)
  connected := Φ.isConnected_preimage.mpr hs
  T := D.T
  cover := D.cover
  disjoint := D.disjoint
  sign := D.sign

include hs in
theorem periods : ∃ H : Periods D.P D.n, H.Spans D.parameter ∧ H.Stokes D.parameter := by
  apply (D.region hs).periods _ (Φ.symm ∘ D.e) (Φ.symm.continuous.comp D.continuous)
  · intro x
    change Φ (Φ.symm (D.e x)) ∈ S
    rw [Φ.apply_symm_apply]
    exact D.image.subset (mem_range_self _)
  intro i z
  exact Φ.symm_apply_eq.mpr (D.center i z).symm

def H := (D.periods hs).choose

def Y := (D.H hs).piece D.parameter (D.periods hs).choose_spec.1 (D.periods hs).choose_spec.2

theorem inclusion (i : Fin D.n) (γ : RectLoop (D.A i).torus.T) :
    (D.H hs).matrix D.parameter (Pi.single i ((D.A i).torus.cls γ)) =
      (D.H hs).cls ((D.B i).includeLoop γ) := by
  ext j
  rw [Periods.matrix_single]
  exact ((D.A i).inclusion (D.B i) (D.H hs j) γ).symm

def body : Body (D.Y hs) K where
  X := D.P
  μ := D.μ
  parameter := D.parameter
  periods := D.H hs
  torus i := (D.A i).torus
  collar := D.B
  image i := (D.A i).image (D.B i)
  spans := (D.periods hs).choose_spec.1
  inclusion := D.inclusion hs
  minimize := D.intrinsic.minimize
  transport := D.transport

def cell : Cell S K where
  Y := D.Y hs
  G := D.body hs
  e := D.e
  continuous := D.continuous
  inj := D.inj
  image := D.image
  frame i := (D.A i).frame

theorem face_image (i : Fin D.n) : range ((D.cell hs).face i).e =
    Φ '' range ((D.T i).slice 0) := by
  change range (D.e ∘ (D.B i).ι) = _
  rw [range_comp,(D.A i).image (D.B i),← range_comp,← range_comp]
  exact congrArg range (funext fun z => (D.center i z).symm)

theorem apart : Pairwise fun i j => Disjoint
    (range ((D.cell hs).face i).e) (range ((D.cell hs).face j).e) := by
  intro i j hij
  rw [D.face_image hs i,D.face_image hs j]
  rw [disjoint_left]
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩ ⟨_,⟨w,rfl⟩,he⟩
  have he' := Φ.injective he
  exact disjoint_left.mp (D.disjoint hij) ((D.T i).slice_zone (by norm_num) z)
    (he' ▸ (D.T j).slice_zone (by norm_num) w)

theorem cover_images : (⋃ i, range ((D.cell hs).face i).e) = frontier S := by
  change (⋃ i : Fin D.n, range ((D.cell hs).face i).e) = _
  simp_rw [D.face_image hs]
  rw [← image_iUnion,D.cover,← Φ.preimage_frontier,image_preimage_eq _ Φ.surjective]

def block : Block S K where
  toCell := D.cell hs
  apart := D.apart hs
  cover := D.cover_images hs

end Embedded

end Cut

end StationaryEnds.RiemannianAppendix
