module

public import StationaryEnds.RiemannianAppendix.DegreeChains

/-!
# Alternating identities for spherical Jacobians
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

def form2 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : E3) (b : ℝ → ℝ) (U : Y → E3) (x v : Y) : ℝ :=
  b (height2 d (U x)) * triple d (U x) (fderiv ℝ U x v)

def form3 (d : Quat) (b : ℝ → ℝ) (U : E3 → Quat) (x v w : E3) : ℝ :=
  b (height3 d (U x)) * jac3 d (U x) (fderiv ℝ U x v) (fderiv ℝ U x w)

def area (u v : E2) := u 0*v 1 - u 1*v 0

theorem inner3 (u v : E3) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem inner2 (u v : E2) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem det2 (L : E2 →L[ℝ] E2) :
    L.det = area (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,area,mul_comm]

theorem det3 (L : E3 →L[ℝ] E3) :
    L.det = triple (L (EuclideanSpace.single 0 1))
      (L (EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 2 1)) := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,triple]
  ring

theorem area_resolve (q d u v : E2) :
    ⟪q,d⟫ * area u v = ⟪q,u⟫ * area d v - ⟪q,v⟫ * area d u := by
  simp only [area,inner2]
  ring

theorem triple_resolve (q d u v w : E3) :
    ⟪q,d⟫ * triple u v w = ⟪q,u⟫ * triple d v w +
      ⟪q,v⟫ * triple d w u + ⟪q,w⟫ * triple d u v := by
  simp only [triple,inner3]
  ring

theorem triple_swap (d u v : E3) : triple d u v = -triple d v u := by
  unfold triple
  ring

theorem triple_cyclic (d u v : E3) : triple d u v = triple u v d := by
  unfold triple
  ring

theorem jac3_resolve (q d p u v w : Quat) :
    height3 q d * jac3 p u v w = height3 q p * jac3 d u v w -
      height3 q u * jac3 d p v w - height3 q v * jac3 d p w u -
      height3 q w * jac3 d p u v := by
  unfold height3 jac3
  linear_combination (norm := (simp only [triple_swap d.2 w.2 p.2,
    triple_swap d.2 u.2 p.2,triple_swap d.2 v.2 p.2]; ring)) p.1 * triple_resolve q.2 d.2 u.2 v.2 w.2 -
    d.1 * triple_resolve q.2 p.2 u.2 v.2 w.2 -
    u.1 * triple_resolve q.2 d.2 p.2 v.2 w.2 -
    v.1 * triple_resolve q.2 d.2 p.2 w.2 u.2 -
    w.1 * triple_resolve q.2 d.2 p.2 u.2 v.2

theorem jac3_cycle (d u v w : Quat) : jac3 d u v w = jac3 d v w u := by
  unfold jac3
  rw [triple_cyclic u.2]
  ring

theorem jac3_swap (d u v w : Quat) : jac3 d u v w = -jac3 d u w v := by
  unfold jac3
  rw [triple_swap u.2 v.2 w.2,triple_swap d.2 v.2 w.2,
    triple_swap d.2 w.2 u.2,triple_swap d.2 u.2 v.2]
  ring

theorem projected_area {p u v : E3} (d : E3) (hp : ‖p‖ = 1)
    (hu : ⟪p,u⟫ = 0) (hv : ⟪p,v⟫ = 0) :
    triple d u v = height2 d p * triple p u v := by
  have h := triple_resolve p d p u v
  rw [hu,hv,real_inner_self_eq_norm_sq,hp,real_inner_comm d p] at h
  simpa [height2] using h.symm

theorem height3_unit {p : Quat} (hp : unit p) : height3 p p = 1 := by
  rw [height3,real_inner_self_eq_norm_sq,← sq]
  exact hp

theorem height3_comm (p q : Quat) : height3 p q = height3 q p := by
  rw [height3,height3,real_inner_comm,mul_comm]

theorem projected_volume {p u v w : Quat} (d : Quat) (hp : unit p)
    (hu : orthogonal p u) (hv : orthogonal p v) (hw : orthogonal p w) :
    jac3 d u v w = height3 d p * jac3 p u v w := by
  have h := jac3_resolve p d p u v w
  change height3 p u = 0 at hu
  change height3 p v = 0 at hv
  change height3 p w = 0 at hw
  rw [hu,hv,hw,height3_unit hp,height3_comm p d] at h
  simpa using h.symm

theorem differential_area {p u v d : E3} (hd : ‖d‖ = 1) (hp : ‖p‖ = 1)
    (hu : ⟪p,u⟫ = 0) (hv : ⟪p,v⟫ = 0) (b : ℝ → ℝ) :
    deriv b (height2 d p) * (height2 d u * triple d p v - height2 d v * triple d p u) +
      2 * b (height2 d p) * triple d u v =
        multiplier 2 b (height2 d p) * triple p u v := by
  have h := triple_resolve d d p u v
  rw [real_inner_self_eq_norm_sq,hd,triple_swap d v p,projected_area d hp hu hv] at h
  rw [projected_area d hp hu hv]
  unfold multiplier
  unfold height2 at h ⊢
  norm_num at h ⊢
  linear_combination deriv b ⟪d,p⟫ * h

theorem differential_volume {p u v w d : Quat} (hd : unit d) (hp : unit p)
    (hu : orthogonal p u) (hv : orthogonal p v) (hw : orthogonal p w) (b : ℝ → ℝ) :
    deriv b (height3 d p) * (height3 d u * jac3 d p v w +
      height3 d v * jac3 d p w u + height3 d w * jac3 d p u v) +
      3 * b (height3 d p) * jac3 d u v w =
        multiplier 3 b (height3 d p) * jac3 p u v w := by
  have h := jac3_resolve d d p u v w
  rw [height3_unit hd,projected_volume d hp hu hv hw] at h
  rw [projected_volume d hp hu hv hw]
  unfold multiplier
  norm_num at h ⊢
  linear_combination deriv b (height3 d p) * h

end StationaryEnds.RiemannianAppendix.Cut.Degree
