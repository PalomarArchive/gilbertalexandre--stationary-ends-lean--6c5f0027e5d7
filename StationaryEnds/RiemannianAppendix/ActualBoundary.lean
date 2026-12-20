module

public import StationaryEnds.RiemannianAppendix.PieceCollar

/-!
# Indexing the actual boundary tori

The exhaustion separates frontiers at distinct levels. Hence
the location of a face in the ambient space determines both the
physical scale and its side, even when a later comparison uses a
different enumeration of boundary tori.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Exhaustion

variable {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
variable (E : Exhaustion X) {k l : ℕ}

theorem separates_levels (hk : k < l) (P : Side (E.K k)) (Q : Side (E.K l)) :
    Disjoint (frontier P.U) (frontier Q.U) := by
  refine disjoint_left.mpr fun x hp hq => ?_
  exact disjoint_left.mp (E.avoids l Q) hq.1
    (interior_mono (E.mono (show k+1 ≤ l from hk))
      (E.nested k (P.frontier_mem (E.closed k) hp)))

theorem same_level (P : Side (E.K k)) (Q : Side (E.K l))
    (he : (frontier P.U ∩ frontier Q.U).Nonempty) : k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (not_disjoint_iff_nonempty_inter.mpr he (E.separates_levels h P Q))
  · exact h
  exact False.elim (not_disjoint_iff_nonempty_inter.mpr he (E.separates_levels h Q P).symm)

end Cut.Exhaustion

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
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)

abbrev count := Nat.card J.Index

def enumerate : Fin J.count ≃ J.Index := (Finite.equivFin J.Index).symm

variable (Y : ∀ i, J.Orient i)

theorem indexed_cover :
    (⋃ j, range ((Y (J.enumerate j)).tube.slice 0)) = frontier (Φ ⁻¹' J.S) := by
  rw [← J.oriented_cover Y]
  exact J.enumerate.surjective.iUnion_comp (fun i => range ((Y i).tube.slice 0))

theorem indexed_apart : Pairwise fun j k =>
    Disjoint (Y (J.enumerate j)).tube.zone (Y (J.enumerate k)).tube.zone :=
  fun _ _ h => J.oriented_apart Y (J.enumerate.injective.ne h)

theorem indexed_center (j : Fin J.count) (z : Plane) :
    Φ ((Y (J.enumerate j)).tube.slice 0 z) = (J.domain Q).e
      (((J.torusFace (Y (J.enumerate j))).parameter (J.collar Q U H (Y (J.enumerate j)))).φ z) :=
  J.central_parameter Q U H _ z

theorem central_image (i : J.Index) :
    Φ '' range ((Y i).tube.slice 0) = J.surface i := by
  rw [← range_comp,(Y i).central_face]
  rfl

theorem unique_level {l : ℕ} (P : Side (J.E.K l))
    (he : J.surface i = frontier P.U) : J.level i = l := by
  obtain ⟨x,hx⟩ := (J.parts.connected i).nonempty
  exact J.E.same_level (k := J.level i) (J.side i) P ⟨x,hx,he.subset hx⟩

theorem unique_side (P : Side (J.E.K (J.level i))) (he : J.surface i = frontier P.U) :
    J.side i = P := by
  obtain ⟨x,hx⟩ := (J.parts.connected i).nonempty
  by_contra hn
  exact disjoint_left.mp (J.E.disjoint _ _ _ hn) hx (he.subset hx)

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
