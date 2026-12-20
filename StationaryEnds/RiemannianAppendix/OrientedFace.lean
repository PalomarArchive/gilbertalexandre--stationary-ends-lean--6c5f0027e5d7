module

public import StationaryEnds.RiemannianAppendix.AngularSweep
public import StationaryEnds.RiemannianAppendix.TubeCoordinates

/-!
# Oriented angular collars on regular cut sides

The flow through time ±η in the interior of the regular strip
gives an actual two-sided parametrization. On its image the signed
coordinate equals the rescaled difference of the level functions.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection Cut.FacePatch

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

structure OrientedFace (B : MetricFace C Φ μ P) (c : ℝ) where
  A : Angles Φ P
  nonzero : c ≠ 0
  width_le : |c| * 4 ≤ width w
  positive : ∀ x, 0 < (fderiv ℝ (A.sweep B c) x).det

namespace OrientedFace

variable {B : MetricFace C Φ μ P} {c : ℝ}
variable [BorelSpace X] [LocallyConnectedSpace X]

theorem exists_of_angles (B : MetricFace C Φ μ P) (h : Nonempty (Angles Φ P)) (hc : c ≠ 0)
    (hw : |c| * 4 ≤ width w) : Nonempty (OrientedFace B c) := by
  obtain ⟨A,hA⟩ := h.some.orient B c hc
  exact ⟨⟨A,hc,hw,hA⟩⟩

variable (Y : OrientedFace B c)

omit [BorelSpace X] [LocallyConnectedSpace X] in
include Y in
theorem time_bound {t : ℝ} (ht : |t| < 4) : |c*t| ≤ width w := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)).trans Y.width_le

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem sweep_apply (x : E3) :
    Φ (Y.A.sweep B c x) = B.F.toFlow.H (c * (splitL x).1) (Φ (Y.A.u (splitL x).2)) := by
  simp [Angles.sweep,Angles.enter,GradientFlow.toFlow,GradientFlow.H]

def tube : Stokes.Tube where
  φ := Y.A.sweep B c
  smooth := Y.A.smooth_sweep B c
  positive x _ := Y.positive x
  fibers x hx y hy := by
    constructor
    · intro h
      have he := congrArg Φ h
      rw [Y.sweep_apply,Y.sweep_apply] at he
      obtain ⟨ht,hz⟩ := B.F.toFlow.injection B.regular B.scale
        (P.frontier_subset (T.closed B.scale) (Y.A.mem _))
        (P.frontier_subset (T.closed B.scale) (Y.A.mem _))
        (Y.time_bound hx) (Y.time_bound hy) he
      exact ⟨mul_left_cancel₀ Y.nonzero ht,(Y.A.fibers _ _).mp (Φ.injective hz)⟩
    rintro ⟨ht,hz⟩
    rw [Angles.sweep,Angles.sweep,Angles.enter,Angles.enter,ht,(Y.A.fibers _ _).mpr hz]

theorem slice_apply (t : ℝ) (z : Plane) :
    Φ (Y.tube.slice t z) = B.F.toFlow.H (c*t) (Φ (Y.A.u z)) := by
  change Φ (Y.A.sweep B c (Stokes.join t z)) = _
  rw [Y.sweep_apply,Stokes.split_join]

theorem center (z : Plane) : Y.tube.slice 0 z = Y.A.u z :=
  Φ.injective (by rw [Y.slice_apply,mul_zero,B.F.toFlow.zero])

theorem central_face : range (Φ ∘ Y.tube.slice 0) = frontier P.U := by
  rw [funext Y.center,Y.A.image]

theorem zone_subset : Y.tube.zone ⊆ Φ ⁻¹' B.F.toFlow.tube P := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(c * (splitL x).1,Φ (Y.A.u (splitL x).2)),
    ⟨abs_le.mp (Y.time_bound hx),Y.A.mem _⟩,(Y.sweep_apply x).symm⟩

theorem level {x : E3} (hx : x ∈ Y.tube.zone) :
    T.f o (Φ x) = T.t + c * Y.tube.height x := by
  obtain ⟨ht,he⟩ := Y.tube.properties hx
  conv_lhs => rw [← he,Y.slice_apply]
  exact B.F.toFlow.face_level B.regular B.scale
    (P.frontier_subset (T.closed B.scale) (Y.A.mem _)) (Y.time_bound ht)

theorem zone_exact {x : E3} : x ∈ Y.tube.zone ↔
    ∃ t : ℝ, |t| < 4 ∧ ∃ y ∈ frontier P.U, Φ x = B.F.toFlow.H (c*t) y := by
  constructor
  · intro hx
    obtain ⟨ht,he⟩ := Y.tube.properties hx
    refine ⟨_,ht,_,Y.A.mem (Y.tube.coordinates x).2,?_⟩
    exact (congrArg Φ he.symm).trans (Y.slice_apply _ _)
  rintro ⟨t,ht,y,hy,he⟩
  obtain ⟨z,rfl⟩ := Y.A.image.symm.subset hy
  rw [Φ.injective (he.trans (Y.slice_apply t z).symm)]
  exact Y.tube.slice_zone ht z

end OrientedFace
end Cut

end StationaryEnds.RiemannianAppendix
