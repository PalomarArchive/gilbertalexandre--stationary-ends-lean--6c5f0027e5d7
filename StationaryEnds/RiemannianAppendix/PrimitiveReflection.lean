module

public import StationaryEnds.RiemannianAppendix.OrientedFace

/-!
# Correcting orientation while retaining the first angular coordinate

Reflection of only the second angle reverses the sweep determinant.
The first angle can therefore be prescribed before fixing the normal
orientation.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection Cut.FacePatch

namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) (B : MetricFace C Φ μ P) (c : ℝ)

def flipSecond : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

def opposite : Angles Φ P where
  u := A.u ∘ flipSecond
  smooth := A.smooth.comp flipSecond.contDiff
  immersion z := by
    rw [fderiv_comp z (A.smooth.differentiable (by norm_num) _) (flipSecond.differentiable _),
      flipSecond.hasFDerivAt.fderiv]
    exact (A.immersion _).comp flipSecond.injective
  fibers z w := by
    rw [Function.comp_apply,Function.comp_apply,A.fibers]
    change ((z.1:Circle),((-z.2:ℝ):Circle)) = ((w.1:Circle),((-w.2:ℝ):Circle)) ↔
      ((z.1:Circle),(z.2:Circle)) = ((w.1:Circle),(w.2:Circle))
    simp only [Prod.mk.injEq,AddCircle.coe_neg,neg_inj]
  image := by
    rw [← Function.comp_assoc,Set.range_comp,Set.range_eq_univ.mpr
      flipSecond.surjective,image_univ,A.image]


def flipSweep : E3 ≃L[ℝ] E3 :=
  splitL.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr flipSecond).trans splitL.symm)

theorem split_flip (x : E3) : splitL (flipSweep x) =
    ((splitL x).1,flipSecond (splitL x).2) := splitL.apply_symm_apply _

theorem flipSweep_det : flipSweep.toContinuousLinearMap.det = -1 := by
  have he₀ : flipSweep (axes 0) = axes 0 := by
    apply splitL.injective
    rw [split_flip,split_zero,map_zero]
  have he₁ : flipSweep (axes 1) = axes 1 := by
    apply splitL.injective
    rw [split_flip,split_one]
    simp [flipSecond]
  have he₂ : flipSweep (axes 2) = -axes 2 := by
    apply splitL.injective
    rw [split_flip,map_neg,split_two]
    simp [flipSecond]
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix axes,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,he₀,he₁,he₂,Module.Basis.repr_self]

theorem opposite_sweep : A.opposite.sweep B c = A.sweep B c ∘ flipSweep := by
  funext x
  simp only [Function.comp_apply,sweep,enter,split_flip]
  rfl

theorem opposite_det (x : E3) :
    (fderiv ℝ (A.opposite.sweep B c) x).det = -(fderiv ℝ (A.sweep B c) (flipSweep x)).det := by
  rw [A.opposite_sweep,fderiv_comp x ((A.smooth_sweep B c).differentiable (by norm_num) _)
    (flipSweep.differentiable x),flipSweep.hasFDerivAt.fderiv]
  change LinearMap.det (_ ∘ₗ flipSweep.toContinuousLinearMap.toLinearMap) = _
  rw [LinearMap.det_comp,show LinearMap.det flipSweep.toContinuousLinearMap.toLinearMap =
    -1 from flipSweep_det,mul_neg_one]

end Cut.Angles

end StationaryEnds.RiemannianAppendix
