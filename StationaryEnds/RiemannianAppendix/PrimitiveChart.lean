module

public import StationaryEnds.RiemannianAppendix.PrimitiveGlobal
public import StationaryEnds.RiemannianAppendix.PrimitiveReflection

/-!
# Prescribing a primitive first angle on the physical boundary

Every nonsingular twice differentiable primitive phase is a first
coordinate of an oriented chart of the actual boundary torus. No
smoothness beyond two derivatives of the original chart or lift is
required.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a₀ D w : ℝ} {T : RegularCut o R a₀ D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) (B : MetricFace C Φ μ P)
variable {a b : ℤ} {F : Plane → ℝ}

def reparametrize {L : Primitive.Frame F} (Z : Primitive.Cylinder F L) : Angles Φ P where
  u := A.u ∘ Z.glue
  smooth := A.smooth.comp Z.glue_smooth
  immersion z := by
    rw [fderiv_comp z (A.smooth.differentiable (by norm_num) _) (Z.glue_smooth.differentiable
      (by norm_num) _)]
    exact (A.immersion _).comp (Z.glue_regular z)
  fibers z w := by
    rw [Function.comp_apply,Function.comp_apply,A.fibers,Z.glue_fibers]
  image := by
    rw [← Function.comp_assoc,range_comp,range_eq_univ.mpr Z.glue_surjective,image_univ,A.image]

variable [BorelSpace X] [LocallyConnectedSpace X]

theorem primitive_chart (hab : IsCoprime a b) (hF : PeriodicLift F a b)
    (hd : ∀ z, fderiv ℝ F z ≠ 0) {c : ℝ} (hc : c ≠ 0) (hw : |c| * 4 ≤ width w) :
    ∃ Y : OrientedFace B c, ∀ z : Plane, ∃ p, Y.A.u z = A.u p ∧ F p = z.1 := by
  obtain ⟨L⟩ := Primitive.frame hF hab
  obtain ⟨U⟩ := Primitive.transverse hF hd
  obtain ⟨H⟩ := U.transfer hF
  obtain ⟨p⟩ := Primitive.parameter hF hd H L
  obtain ⟨Z⟩ := Primitive.cylinder hF.smooth H p
  let E := A.reparametrize Z
  rcases E.sign_constant B c hc with h|h
  · exact ⟨⟨E,hc,hw,h⟩,fun z => ⟨Z.glue z,rfl,Z.glue_phase z⟩⟩
  have h' (x) : 0 < (fderiv ℝ (E.opposite.sweep B c) x).det := by
    rw [E.opposite_det]
    exact neg_pos.mpr (h _)
  exact ⟨⟨E.opposite,hc,hw,h'⟩,fun z => ⟨Z.glue (flipSecond z),rfl,Z.glue_phase _⟩⟩

end Cut.Angles

end StationaryEnds.RiemannianAppendix
