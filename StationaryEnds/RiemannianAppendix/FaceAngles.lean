module

public import StationaryEnds.RiemannianAppendix.FaceMetric
public import StationaryEnds.RiemannianAppendix.AngularSurface

/-!
# Metric tori from the actual periodic immersions of cut faces

An angular map onto a physical frontier descends to a homeomorphism
for its intrinsic length metric. Its coordinate loops are rectifiable
by the straight-segment estimate. Neither fact requires any control
on the distortion of the chosen angular coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

/-- A smooth angular immersion, one-to-one modulo integral periods. -/
structure Angles (Φ : E3 ≃ₜ X) {S : Set X} (P : Side S) where
  u : Plane → E3
  smooth : ContDiff ℝ 2 u
  immersion : ∀ z, Function.Injective (fderiv ℝ u z)
  fibers : ∀ z w, u z = u w ↔ flatTorus.φ z = flatTorus.φ w
  image : range (Φ ∘ u) = frontier P.U

namespace Angles

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)

theorem mem (z : Plane) : Φ (A.u z) ∈ frontier P.U :=
  A.image.subset (mem_range_self z)

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

def point : C(Plane,B.Point) := ⟨_,B.param_continuous A.smooth A.mem⟩

theorem point_eq (z w : Plane) : A.point B z = A.point B w ↔ flatTorus.φ z = flatTorus.φ w := by
  constructor
  · intro h
    exact (A.fibers z w).mp (congrArg MetricFace.Point.x h)
  intro h
  have he := (A.fibers z w).mpr h
  change (⟨A.u z,A.mem z⟩ : B.Point) = ⟨A.u w,A.mem w⟩
  exact (by congr 1)

def descend : C(Circle × Circle,B.Point) :=
  Character.quotient.lift (A.point B) (fun z w => (A.point_eq B z w).mpr)

theorem descend_eq (z : Plane) : A.descend B (flatTorus.φ z) = A.point B z :=
  DFunLike.congr_fun (Character.quotient.lift_comp (A.point B)
    (fun z w => (A.point_eq B z w).mpr)) z

theorem onto : Function.Surjective (A.descend B) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,hz⟩ := A.image.symm.subset hx
  refine ⟨flatTorus.φ z,?_⟩
  rw [A.descend_eq B z]
  have he : A.u z = x := Φ.injective hz
  subst x
  rfl

theorem bijective : Function.Bijective (A.descend B) := by
  refine ⟨?_,A.onto B⟩
  intro x y
  obtain ⟨z,rfl⟩ := Character.quotient.surjective x
  obtain ⟨w,rfl⟩ := Character.quotient.surjective y
  change A.descend B (flatTorus.φ z) = A.descend B (flatTorus.φ w) → _
  rw [A.descend_eq B z,A.descend_eq B w]
  exact (A.point_eq B z w).mp

def chart : (Circle × Circle) ≃ₜ B.Point :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (A.descend B) (A.bijective B))
    (A.descend B).continuous

theorem chart_apply (z : Plane) : A.chart B (flatTorus.φ z) = A.point B z :=
  A.descend_eq B z

theorem chart_value (z : Plane) : (A.chart B (flatTorus.φ z)).x = A.u z := by
  rw [A.chart_apply]
  rfl

theorem axis (p : ℝ → Plane) (hp : MapsTo p (Icc 0 1) square)
    (hi : ∀ s t, dist (p s) (p t) ≤ dist s t) :
    BoundedVariationOn (fun t => A.chart B (flatTorus.φ (p t))) (Icc 0 1) := by
  obtain ⟨L,hL,h⟩ := B.lipschitz A.smooth A.mem
    (show IsCompact square from isCompact_Icc) (convex_Icc _ _)
  have hl : LipschitzOnWith L.toNNReal (fun t => A.chart B (flatTorus.φ (p t))) (Icc 0 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [A.chart_apply,A.chart_apply,Real.coe_toNNReal _ hL.le]
    exact (h _ (hp hs) _ (hp ht)).trans (mul_le_mul_of_nonneg_left (hi s t) hL.le)
  have hf := hl.locallyBoundedVariationOn 0 1 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rwa [inter_self] at hf

theorem meridian :
    BoundedVariationOn (fun t : ℝ => A.chart B ((t:Circle),0)) (Icc 0 1) := by
  refine A.axis B (fun t => (t,0)) ?_ ?_
  · intro t ht
    exact ⟨⟨ht.1,le_rfl⟩,ht.2,zero_le_one⟩
  intro s t
  simp [Prod.dist_eq]

theorem longitude :
    BoundedVariationOn (fun t : ℝ => A.chart B (0,(t:Circle))) (Icc 0 1) := by
  refine A.axis B (fun t => (0,t)) ?_ ?_
  · intro t ht
    exact ⟨⟨le_rfl,ht.1⟩,zero_le_one,ht.2⟩
  intro s t
  simp [Prod.dist_eq]

end Angles

end Cut

end StationaryEnds.RiemannianAppendix
