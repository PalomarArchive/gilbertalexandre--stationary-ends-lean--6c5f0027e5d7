module

public import StationaryEnds.RiemannianAppendix.BlowdownLipschitz

/-!
# Smoothness from the homothetic Hessian equation

The limiting gradient starts as a Lipschitz field. At its differentiability
points the geometric Hessian equation prescribes the derivative by a
continuous formula. The line estimate and the ordinary chain rule make
this equation classical and then smooth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff NNReal RealInnerProductSpace

namespace Homothety

variable {g : E3 → Bil3} (C : MetricConnection g) {U : Set E3}
    {f : E3 → ℝ} {V : E3 → E3} {K : ℝ≥0}

def rhs (V : E3 → E3) (x : E3) :=
  ContinuousLinearMap.id ℝ E3 - C.Γ x (V x)

def Equation (V : E3 → E3) (x : E3) :=
  ∀ u, fderiv ℝ V x u + C.Γ x u (V x) = u

variable {C}

lemma equation_iff (x : E3) : Equation C V x ↔ fderiv ℝ V x = rhs C V x := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun u => ?_
    rw [rhs,sub_apply,C.torsion]
    exact eq_sub_of_add_eq (h u)
  · intro h u
    rw [h,rhs,sub_apply,C.torsion,sub_add_cancel]
    rfl

lemma classical (ho : IsOpen U) (hV : LipschitzOnWith K V U)
    (h : ∀ x ∈ U, DifferentiableAt ℝ V x → Equation C V x) (x : E3) (hx : x ∈ U) :
    HasFDerivAt V (rhs C V x) x := by
  have hc := hV.continuousOn.continuousAt (ho.mem_nhds hx)
  refine Lipschitz.hasFDerivAt hV (ho.mem_nhds hx)
    (continuousAt_const.sub (C.smoothΓ.continuous.continuousAt.clm_apply hc)) ?_
  filter_upwards [hV.ae_differentiableWithinAt_of_mem] with y hy hu
  have hd := (hy hu).differentiableAt (ho.mem_nhds hu)
  rw [← (equation_iff _).mp (h y hu hd)]
  exact hd.hasFDerivAt

lemma smooth (ho : IsOpen U) (hV : LipschitzOnWith K V U)
    (h : ∀ x ∈ U, DifferentiableAt ℝ V x → Equation C V x) :
    ContDiffOn ℝ ∞ V U := by
  have hh := classical ho hV h
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact hV.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (hh x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hd : ContDiffOn ℝ n (rhs C V) U :=
      contDiffOn_const.sub ((C.smoothΓ.of_le (by simp)).contDiffOn.clm_apply ih)
    exact hd.congr (fun x hx => (hh x hx).fderiv)

lemma potential (ho : IsOpen U) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hV : ContDiffOn ℝ ∞ (C.gradient f) U) : ContDiffOn ℝ ∞ f U := by
  have hh : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
    apply (C.smooth.contDiffOn.clm_apply hV).congr
    exact fun x _ => ContinuousLinearMap.ext fun u => (C.gradient_pair f x u).symm
  have h : ContDiffOn ℝ (∞ + 1) f U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
      ⟨fun x hx => (hf x hx).differentiableWithinAt,by simp,hh⟩
  simpa using h

end Homothety

end StationaryEnds.RiemannianAppendix.Blowdown
