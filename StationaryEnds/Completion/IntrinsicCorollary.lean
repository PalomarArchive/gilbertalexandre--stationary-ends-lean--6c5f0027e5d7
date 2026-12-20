module

public import StationaryEnds.Completeness.VacuumCompleteness
public import StationaryEnds.Completion.EntryClassification
public import StationaryEnds.RiemannianAppendix.VacuumComparison

/-!
# Complete rest-space ends and the classification

The quotient distance, volume and properness come from the rest-space
hypothesis and the vacuum equations. Local cut geometry suffices for a
positive volume ratio. With disk compactness the same representative
gives the full radial estimates, normalized clock, analytic completion
and a criterion for arbitrary spacetime isometries.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open Elliptic SectionChange Coupled.Ernst StationaryEnds.Punctured
open ADM (infinity)
open Marked (atEnd Transform)

/-- A stationary vacuum product end, with the quotient filled by any smooth
positive metric through the compact interior. Vacuum and smoothness of the
stationary fields are imposed only on a tail. -/
structure RestEnd where
  g : E3 → Bil3
  v : Coupled.Scalar
  α : Coords → Coords
  smooth : ContDiff ℝ ∞ g
  symmetric : ∀ x u w, g x u w = g x w u
  positive : ∀ x u, u ≠ 0 → 0 < g x u u
  norm : ContDiff ℝ ∞ v
  lapse : ∀ x, 0 < v x
  vacuum : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x
  complete : Completeness.Complete (fun x => (v x)⁻¹ • g x)

namespace RestEnd

variable (A : RestEnd)

def connection : MetricConnection A.g :=
  MetricConnection.leviCivita A.smooth A.symmetric A.positive

abbrev QuotientSpace := Space A.connection
abbrev origin : A.QuotientSpace := chart A.connection 0
abbrev μ := measure A.connection

instance proper : ProperSpace A.QuotientSpace :=
  proper_of_rest A.connection A.vacuum A.lapse A.complete

theorem complete_orbit : Completeness.Complete A.g :=
  Completeness.complete_of_proper (physical A.connection) (approximates A.connection)

theorem nonnegative : ∀ᶠ r : ℝ in atTop,
    ∀ y : E3, r < dist (chart A.connection y) A.origin → ∀ u, 0 ≤ A.connection.ricci y u :=
  (physical A.connection).ricci_of_vacuum A.origin A.vacuum

theorem comparison : ∀ᶠ r : ℝ in atTop, ExteriorNormals A.μ A.origin r ∧
    AlignedNormals A.μ A.origin r :=
  (physical A.connection).comparison_of_vacuum A.origin A.vacuum (approximates A.connection)

def cuts : Prop := ∀ᶠ r : ℝ in atTop, Nonempty (Cut.Geometry A.μ (chart A.connection) A.origin r)

def disks : Prop := DiskCompactness A.μ (chart A.connection) A.origin A.g

theorem cubic (h : A.cuts) :
    ∃ b, 0 < b ∧ Tendsto (fun R => A.μ.real (ball A.origin R) / R ^ 3) atTop (𝓝 b) ∧
      ∀ᶠ R : ℝ in atTop, b/2 * R^3 ≤ A.μ.real (ball A.origin R) ∧
        A.μ.real (ball A.origin R) ≤ 2*b*R^3 :=
  (physical A.connection).cubic_of_vacuum A.origin A.vacuum (approximates A.connection) h

theorem entry (h : A.cuts) (h' : A.disks) :
    ∃ w s d Y, (∀ᶠ x in infinity, VacuumAt (chartMetric A.g) A.v w A.α x) ∧
      CompleteEntry (chartMetric A.g) A.v w s d Y :=
  (physical A.connection).entry_of_vacuum A.origin A.vacuum (approximates A.connection) h h'

def metric : Spacetime := stat4 (inCoords A.v) A.α (inCoords (chartMetric A.g))

/-- Existence of a chart realizing the physical spacetime suffices for classification. -/
def Completable : Prop :=
  ∃ s B Φ Ψ, Realizes (chartMetric A.g) A.v A.α s B Φ Ψ

theorem complete_entry (h : A.cuts) (h' : A.disks) :
    ∃ w s d Y B Φ Ψ, (∀ᶠ x in infinity, VacuumAt (chartMetric A.g) A.v w A.α x) ∧
      CompleteEntry (chartMetric A.g) A.v w s d Y ∧
      (∃! a : ℝ, 0 < a ∧ Tendsto (fun y => a * Real.sqrt (A.v y)) infinity (𝓝 1)) ∧
      (∃! c : ℝ, Tendsto (fun y => s⁻¹ * (w y - c)) infinity (𝓝 0)) ∧
      Realizes (chartMetric A.g) A.v A.α s B Φ Ψ := by
  obtain ⟨w,s,d,Y,hv,he⟩ := A.entry h h'
  obtain ⟨_,_,hr⟩ := he.realizes_radial hv (A.vacuum.mono fun _ hx => hx.shift)
  exact ⟨w,s,d,Y,_,_,_,hv,he,he.unique_time,he.unique_twist,hr⟩

theorem completable (h : A.cuts) (h' : A.disks) : A.Completable := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr⟩ := A.complete_entry h h'
  exact ⟨_,_,_,_,hr⟩

def Unmarked (A B : RestEnd) : Prop := Product.OrientedIso atEnd A.metric B.metric
def Unoriented (A B : RestEnd) : Prop := Product.Iso atEnd A.metric B.metric

variable {A B : RestEnd} {s s' : ℝ} {C D : Compact} {Φ Ψ Υ Χ : Transform}

theorem classification
    (h : Realizes (chartMetric A.g) A.v A.α s C Φ Ψ)
    (h' : Realizes (chartMetric B.g) B.v B.α s' D Υ Χ) :
    (A.Unmarked B ↔ Related C.data D.data) ∧ (A.Unoriented B ↔ RelatedSigned C.data D.data) :=
  h.invariants h'

theorem flat_iff (h : Realizes (chartMetric A.g) A.v A.α s C Φ Ψ) :
    (∀ᶠ p in atEnd, FlatAt A.metric p) ↔ C.moments = 0 :=
  h.flat_iff (A.vacuum.mono fun _ hx => hx.finite)

theorem minkowski_iff (h : Realizes (chartMetric A.g) A.v A.α s C Φ Ψ) :
    Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ (∀ᶠ p in atEnd, FlatAt A.metric p) := by
  obtain ⟨_,_,hm⟩ := RawEnd.minkowski.compact_spec
  rw [← RawEnd.minkowski_metric,flat_iff h]
  refine (h.oriented_iff hm).trans ⟨?_,?_⟩
  · rintro ⟨_,_,hh,_,_⟩
    exact hh.zero_iff.mpr RawEnd.minkowski_moments
  · intro he
    exact Compact.Isometric.unmarked (Compact.isometric_iff.mpr
      (he.trans RawEnd.minkowski_moments.symm))

/-- The complete orbit metric may be used in place of the complete rest metric. -/
def ofOrbit {g : E3 → Bil3} {v : Coupled.Scalar} {α : Coords → Coords}
    (C : MetricConnection g) (hv : ContDiff ℝ ∞ v) (hp : ∀ x, 0 < v x)
    (hr : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    (hc : Completeness.Complete g) : RestEnd :=
  ⟨g,v,α,C.smooth,C.symm,C.pos,hv,hp,hr,
    (Completeness.vacuum_rest_iff C hr hv.continuous hp).mpr hc⟩

end RestEnd

end

end StationaryEnds.Completion.Geometry
