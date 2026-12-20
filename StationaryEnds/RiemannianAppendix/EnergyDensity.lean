module

public import StationaryEnds.RiemannianAppendix.MetricConnection
public import StationaryEnds.RiemannianAppendix.IndexForm

/-!
# Variations of the geodesic energy density

The variation is the Cartesian perturbation q + aV, with independent
parameter a. The first derivative is a boundary term on a geodesic.
The second derivative splits into the index density and another exact
derivative. This latter term cancels at corners since the field V itself
is continuous.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)
def energy (g : E3 → Bil3) (x u : E3) := g x u u / 2

def first (x u v w : E3) :=
  g x u (w + C.Γ x v u)

def second (x u v w : E3) :=
  g x (w + C.Γ x v u) (w + C.Γ x v u) +
  g x u (fderiv ℝ C.Γ x v v u + C.Γ x v w + C.Γ x v (w + C.Γ x v u))

def indexDensity (x u v w : E3) :=
  g x (w + C.Γ x u v) (w + C.Γ x u v) - g x (C.curvature x v u u) v

def correction (x u v : E3) :=
  g x u (C.Γ x v v)

theorem first_variation (x u v w : E3) (s : ℝ) :
    HasDerivAt (fun a : ℝ => energy g (x+a • v) (u+a • w))
      (C.first (x+s • v) (u+s • w) v w) s := by
  have hq : HasDerivAt (fun a : ℝ => x + a • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  have hu : HasDerivAt (fun a : ℝ => u + a • w) w s := by
    simpa using ((hasDerivAt_id' s).smul_const w).const_add u
  refine ((C.product_rule hq hu hu).div_const 2).congr_deriv ?_
  unfold first
  rw [C.symm _ (w + _)]
  ring

theorem second_variation (x u v w : E3) (s : ℝ) :
    HasDerivAt (fun a : ℝ => C.first (x+a • v) (u+a • w) v w)
      (C.second (x+s • v) (u+s • w) v w) s := by
  have hq : HasDerivAt (fun a : ℝ => x + a • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  have hu : HasDerivAt (fun a : ℝ => u + a • w) w s := by
    simpa using ((hasDerivAt_id' s).smul_const w).const_add u
  have hd := (C.connection_rule hq (hasDerivAt_const _ v) hu).const_add w
  simp only [map_zero,zero_apply,add_zero] at hd
  exact C.product_rule hq hu hd

/-- A geodesic parameterized on a closed interval. -/
structure Geodesic (a b : ℝ) (q u : ℝ → E3) : Prop where
  tangent : ∀ t ∈ Icc a b, HasDerivAt q (u t) t
  motion : ∀ t ∈ Icc a b, HasDerivAt u (-(C.Γ (q t) (u t) (u t))) t

namespace Geodesic
variable {C} {a b : ℝ} {q u v w : ℝ → E3} (h : C.Geodesic a b q u)

include h

theorem linear_boundary {t : ℝ} (ht : t ∈ Icc a b) (hv : HasDerivAt v (w t) t) :
    HasDerivAt (fun s => g (q s) (u s) (v s)) (C.first (q t) (u t) (v t) (w t)) t := by
  simpa [first,C.torsion (q t) (v t) (u t)] using C.product_rule
    (h.tangent _ ht) (h.motion _ ht) hv

theorem quadratic_boundary {t : ℝ} (ht : t ∈ Icc a b) (hv : HasDerivAt v (w t) t) :
    HasDerivAt (fun s => C.correction (q s) (u s) (v s))
      (C.second (q t) (u t) (v t) (w t) - C.indexDensity (q t) (u t) (v t) (w t)) t := by
  have hγ := C.connection_rule (h.tangent _ ht) hv hv
  refine (C.product_rule (h.tangent _ ht) (h.motion _ ht) hγ).congr_deriv ?_
  have hsk := C.skew (q t) (v t) (u t) (u t) (v t)
  simp only [second,indexDensity,neg_add_cancel,map_zero,zero_apply,zero_add,
    C.torsion (q t) (u t) (v t),C.torsion (q t) (w t) (v t),map_add,add_apply]
  simp only [curvature,map_add,map_sub,add_apply,sub_apply,
    C.gamma_symm (q t) (v t) (u t) (v t),C.torsion (q t) (u t) (v t)] at hsk ⊢
  linear_combination -hsk

theorem admissible : IndexForm.Admissible a b q u :=
  ⟨h.tangent,fun t ht => (h.motion t ht).continuousAt.continuousWithinAt⟩

theorem speed {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    g (q t) (u t) (u t) = g (q s) (u s) (u s) := by
  by_cases he : a = b
  · rw [show t = s by linarith [ht.1,ht.2,hs.1,hs.2]]
  have h' (t : ℝ) (ht : t ∈ Icc a b) := C.geodesic_speed (h.tangent t ht) (h.motion t ht)
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t => g (q t) (u t) (u t)) (fun t ht =>
      (h' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [((h' t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc (lt_of_le_of_ne (ht.1.trans ht.2) he) t ht)]
      simp) ht hs

end Geodesic
end MetricConnection
end StationaryEnds.RiemannianAppendix
