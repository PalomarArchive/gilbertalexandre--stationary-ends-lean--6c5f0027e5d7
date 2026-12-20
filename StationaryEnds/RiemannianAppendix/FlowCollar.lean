module

public import StationaryEnds.RiemannianAppendix.FlowJacobian
public import StationaryEnds.RiemannianAppendix.GradientFlow
public import StationaryEnds.RiemannianAppendix.CutCollars

/-!
# The actual collar density

The initial factor is the reciprocal length of the scaled gradient.
The remaining factor is the volume distortion of the flow. In an
adapted orthonormal frame the logarithmic derivative of this product
uses precisely the three diagonal Hessian entries.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}

namespace RegularCut

def metricHessian (T : RegularCut o R a D w) (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (x : X) (i j : Fin 3) :=
  R^2 * C.components (T.pull Φ) (Φ.symm x) i j

def sectional (T : RegularCut o R a D w) (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (x : X) := R^2 * C.sectionCurvature (T.pull Φ) (Φ.symm x)

def levelK (T : RegularCut o R a D w) (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (x : X) := R^2 * C.levelCurvature (T.pull Φ) (Φ.symm x)

end RegularCut

namespace GradientFlow

variable (F : GradientFlow C Φ T)

def J (x : X) (s : ℝ) := F.Y.volumeJac g (Φ.symm x) s / T.q x


theorem J_zero (x : X) : F.J x 0 = 1 / T.q x := by
  rw [J,F.Y.volumeJac_zero C]

include F

theorem q_sq {x : E3} (hx : x ∈ T.strip Φ) :
    T.q (Φ x) ^ 2 = R^2 * C.gradientSq (T.pull Φ) x := by
  rw [F.grad x hx,mul_pow,Real.sq_sqrt (F.positive x hx).le]

theorem covD_eq {x : E3} (hx : x ∈ T.strip Φ) :
    C.covD F.V x = C.covD (C.normalized (T.pull Φ)) x := by
  rw [covD,covD,(F.agree x hx).eq_of_nhds,(F.agree x hx).fderiv_eq]

variable (hR : 0 < R)

include hR

theorem curvature_eq {x : E3} (hx : x ∈ T.strip Φ) :
    T.levelK C Φ (Φ x) = T.sectional C Φ (Φ x) +
      (T.metricHessian C Φ (Φ x) 0 0 * T.metricHessian C Φ (Φ x) 1 1 -
        T.metricHessian C Φ (Φ x) 0 1 ^ 2) / T.q (Φ x) ^ 2 := by
  have hp := F.positive x hx
  rw [F.q_sq hx]
  simp only [RegularCut.levelK,RegularCut.sectional,RegularCut.metricHessian,
    Homeomorph.symm_apply_apply,levelCurvature]
  field_simp


theorem trace_eq {x : E3} (hx : x ∈ T.strip Φ) :
    (∑ i, g x (C.covD F.V x (C.adapted (T.pull Φ) x (axes i)))
      (C.adapted (T.pull Φ) x (axes i))) =
      (T.metricHessian C Φ (Φ x) 0 0 + T.metricHessian C Φ (Φ x) 1 1 -
        T.metricHessian C Φ (Φ x) 2 2) / T.q (Φ x) ^ 2 := by
  have hp := F.positive x hx
  rw [F.covD_eq hx,F.q_sq hx]
  have hh := C.stretch_sum (F.regular x hx) hp
  simp only [axis] at hh
  rw [hh]
  simp only [RegularCut.metricHessian,Homeomorph.symm_apply_apply]
  field_simp

variable [BorelSpace X] [LocallyConnectedSpace X] (hw : 0 < w)
include hw

omit F in
theorem face_strip {x : X} (hx : x ∈ frontier T.core) : Φ.symm x ∈ T.strip Φ := by
  simp only [RegularCut.strip,RegularCut.pull,mem_ofPred_eq,Function.comp_apply,
    Homeomorph.apply_symm_apply,T.boundary hR hx,sub_self,abs_zero]
  positivity

theorem J_pos {x : X} (hx : x ∈ frontier T.core) (s : ℝ) : 0 < F.J x s := by
  have hq := F.q_positive _ (face_strip hR hw hx)
  rw [Φ.apply_symm_apply] at hq
  exact div_pos (F.Y.volumeJac_pos F.smooth C _ s) hq

theorem orbit_strip {x : X} (hx : x ∈ frontier T.core) {s : ℝ} (hs : |s| ≤ width w) :
    F.Y.map (Φ.symm x,s) ∈ T.strip Φ := by
  change |T.f o (F.toFlow.H s x) - T.t| ≤ w/20
  rw [F.toFlow.face_level hw hR hx hs,add_sub_cancel_left]
  exact hs.trans ((min_le_left _ _).trans (by linarith))

theorem evolve {x : X} (hx : x ∈ frontier T.core) {s : ℝ} (hs : |s| ≤ width w) :
    let y := F.H s x
    HasDerivAt (F.J x) (((T.metricHessian C Φ y 0 0 + T.metricHessian C Φ y 1 1 -
      T.metricHessian C Φ y 2 2) / T.q y ^ 2) * F.J x s) s := by
  have he := F.Y.volumeJac_deriv F.smooth C (Φ.symm x) s (C.adapted_ortho (T.pull Φ) _)
  rw [F.trace_eq hR (F.orbit_strip hR hw hx hs)] at he
  have hd := he.div_const (T.q x)
  rw [mul_div_assoc] at hd
  exact hd

theorem q_continuous : ContinuousOn T.q (frontier T.core) := by
  let q := fun x => R * √(C.gradientSq (T.pull Φ) (Φ.symm x))
  have hq : EqOn T.q q (frontier T.core) := by
    intro x hx
    simpa [q] using F.grad _ (face_strip hR hw hx)
  refine ContinuousOn.congr ?_ hq
  intro x hx
  have hg := (C.gradientSq_smooth (F.regular _ (face_strip hR hw hx))).continuousAt
  exact (continuousAt_const.mul ((hg.comp Φ.symm.continuous.continuousAt).sqrt)).continuousWithinAt

theorem J_continuous : ContinuousOn (fun z : ℝ × X => F.J z.2 z.1)
    (univ ×ˢ frontier T.core) := by
  have hy := (F.Y.volumeJac_continuous C).comp
    ((Φ.symm.continuous.comp continuous_snd).prodMk continuous_fst)
  have hq : ContinuousOn (fun z : ℝ × X => T.q z.2) (univ ×ˢ frontier T.core) :=
    (F.q_continuous hR hw).comp continuous_snd.continuousOn (fun z hz => hz.2)
  refine hy.continuousOn.div hq ?_
  intro z hz
  simpa using (F.q_positive _ (face_strip hR hw hz.2)).ne'

end GradientFlow
end Cut

end StationaryEnds.RiemannianAppendix
