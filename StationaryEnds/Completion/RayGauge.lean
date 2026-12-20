module

public import StationaryEnds.Completion.RayEquivalence

/-!
# The radial proposition with Cartesian O₅ hypotheses

Translation from the displayed weighted derivative bounds to the
minimal estimates for the finite regularity closure.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds


/-- Up to five derivatives, each Cartesian differentiation lowers the
power of radius by one. -/
def weightedFive (p : ℝ) (f : Scalar) : Prop :=
  ∀ l : List (Fin 3), l.length ≤ 5 → Decay (p - l.length) (ddl l f)

theorem of_weightedFive {R : ℝ} {G : MetricField} {U : Pair} (hR : 0 < R)
    (hG : ∀ x ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun y => G y i j) x)
    (hU : ∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) x)
    (hg : ∀ i j, weightedFive (3/2) (fun x => G x i j - (1:Mat3) i j))
    (hu : ∀ k, weightedFive 0 (U k))
    (hp : ∀ x ∈ punct R, (G x).PosDef)
    (hr : ∀ x ∈ punct R, G x *ᵥ vec x = vec x) : KelvinBounds R G U := by
  refine ⟨hR,⟨?_,?_,?_,?_⟩,?_,hG,hU,hp,hr⟩
  · exact fun i j x hx => ((hG _ hx i j).of_le (by norm_num)).contDiffWithinAt
  · exact fun x hx => Matrix.mul_nonsing_inv _ (hp x hx).det_pos.ne'.isUnit
  · exact fun i j => by simpa using hg i j [] (by simp)
  · intro a i j
    have he := hg i j [a] (by simp)
    norm_num at he
    exact he.congr (Eventually.of_forall fun x => by rw [dd,dd,fderiv_sub_const])
  intro k
  refine ⟨fun x hx => ((hU _ hx k).of_le (by norm_num)).contDiffWithinAt,?_,?_,?_,?_⟩
  · simpa using hu k [] (by simp)
  · exact fun i => by simpa using hu k [i] (by simp)
  · exact fun i j => by simpa using hu k [i,j] (by simp)
  exact fun i j l => by simpa using hu k [i,j,l] (by simp)

end KelvinBounds

/-- Proposition 8 on the original punctured ball in the radial gauge. -/
theorem radial_orbit_iff {R : ℝ} {G : MetricField} {U : Pair} (hR : 0 < R)
    (hG : ∀ x ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun y => G y i j) x)
    (hU : ∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) x)
    (hg : ∀ i j, KelvinBounds.weightedFive (3/2) (fun x => G x i j - (1:Mat3) i j))
    (hu : ∀ k, KelvinBounds.weightedFive 0 (U k))
    (hp : ∀ x ∈ punct R, (G x).PosDef)
    (hr : ∀ x ∈ punct R, G x *ᵥ vec x = vec x) :
    (∀ x ∈ punct R, CoordinateOrbit G (fun y => (G y)⁻¹) U (vec x)) ↔
      KelvinBounds.RayEquations R G U :=
  (KelvinBounds.of_weightedFive hR hG hU hg hu hp hr).ray_equivalence


end StationaryEnds.Completion.Coupled
