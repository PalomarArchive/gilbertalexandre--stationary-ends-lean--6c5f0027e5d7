module

public import StationaryEnds.RiemannianAppendix.AngularDifferential

/-!
# Christoffel terms in the conformally flat angular parametrization
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Angles

open Stokes.Tube

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P)

variable {u : E3 → ℝ} {L : Plane ≃L[ℝ] Plane}


def FlatGram (g : E3 → Bil3) (u : E3 → ℝ) (L : Plane ≃L[ℝ] Plane) : Prop :=
  ∀ z a b, g (A.u z) (fderiv ℝ A.u z a) (fderiv ℝ A.u z b) =
    Real.exp (-2 * u (A.u z)) * ((L a).1 * (L b).1 + (L a).2 * (L b).2)

lemma along_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {z : Plane} (hf : DifferentiableAt ℝ f z) (v : Plane) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have h : DifferentiableAt ℝ f (z + (0:ℝ) • v) := by simpa using hf
  simpa [Function.comp_def] using (h.hasFDerivAt.comp_hasDerivAt 0 hd)

theorem edge_deriv (z v a : Plane) :
    HasDerivAt (fun t : ℝ => fderiv ℝ A.u (z + t • v) a)
      (fderiv ℝ (fderiv ℝ A.u) z v a) 0 := by
  simpa using (along_plane (A.regular_d z) v).clm_apply (hasDerivAt_const _ a)

variable (C : MetricConnection g) (h : A.FlatGram g u L) {z : Plane}
  (hu : DifferentiableAt ℝ u (A.u z))

include h hu

theorem gram_derivative (v a b : Plane) :
    g (A.u z) (A.acceleration C z v a) (fderiv ℝ A.u z b) +
      g (A.u z) (fderiv ℝ A.u z a) (A.acceleration C z v b) =
    -2 * fderiv ℝ u (A.u z) (fderiv ℝ A.u z v) *
        g (A.u z) (fderiv ℝ A.u z a) (fderiv ℝ A.u z b) := by
  have hd := along_plane (A.regular_u z) v
  have hp := C.product_rule hd (A.edge_deriv z v a) (A.edge_deriv z v b)
  have hd' : DifferentiableAt ℝ u (A.u (z + (0:ℝ) • v)) := by simpa
  have he := (((hd'.hasFDerivAt.comp_hasDerivAt 0 hd).const_mul (-2)).exp).mul_const
    ((L a).1 * (L b).1 + (L a).2 * (L b).2)
  simp only [zero_smul,add_zero,Function.comp_def,h _ a b] at hp he
  rw [acceleration,acceleration,h _ a b,hp.unique he]
  ring

theorem conformal_connection (v a b : Plane) :
    let x := A.u z
    let W := fderiv ℝ A.u z
    let du := fderiv ℝ u x
    g x (A.acceleration C z v a) (W b) =
      -(du (W v)) * g x (W a) (W b) -
        du (W a) * g x (W v) (W b) + du (W b) * g x (W v) (W a) := by
  dsimp only
  have h₁ := A.gram_derivative C h hu v a b
  have h₂ := A.gram_derivative C h hu a v b
  have h₃ := A.gram_derivative C h hu b v a
  rw [A.acceleration_symm C z a v,C.symm _ _ (A.acceleration _ _ _ _)] at h₂
  rw [A.acceleration_symm C z b a,A.acceleration_symm C z b v,
    C.symm _ _ (A.acceleration _ _ a b),C.symm _ (A.acceleration _ _ v b) _] at h₃
  linarith only [h₁,h₂,h₃]

end Cut.Angles

end StationaryEnds.RiemannianAppendix
