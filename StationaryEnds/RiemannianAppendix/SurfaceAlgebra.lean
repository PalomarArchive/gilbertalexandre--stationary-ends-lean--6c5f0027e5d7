module

public import StationaryEnds.RiemannianAppendix.SurfaceDisk

/-!
# Oriented area in Cartesian coordinates

For any tangent pair the alternating part of an ambient bilinear
form is its normal curl times the signed area of that pair.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace

namespace Cut.Surface

def cross (u v : E3) : E3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1,u 2 * v 0 - u 0 * v 2,u 0 * v 1 - u 1 * v 0]

theorem inner_cross (u v w : E3) : ⟪u,cross v w⟫ = triple u v w := by
  simp [dot,Fin.sum_univ_succ,cross,triple]
  ring

theorem cross_left (v w : E3) : ⟪v,cross v w⟫ = 0 := by rw [inner_cross,triple]; ring
theorem cross_right (v w : E3) : ⟪w,cross v w⟫ = 0 := by rw [inner_cross,triple]; ring

theorem cross_dot (a b u v : E3) :
    ⟪cross a b,cross u v⟫ = ⟪a,u⟫ * ⟪b,v⟫ - ⟪a,v⟫ * ⟪b,u⟫ := by
  simp [dot,Fin.sum_univ_succ,cross]
  ring

theorem triple_cross (n u v : E3) :
    cross n (cross u v) = ⟪n,v⟫ • u - ⟪n,u⟫ • v := by
  ext i
  fin_cases i <;> simp [dot,Fin.sum_univ_succ,cross] <;> ring

theorem cross_zero (u : E3) : cross u 0 = 0 := by
  ext i
  fin_cases i <;> simp [cross]

variable {n u v : E3}

theorem cross_tangent (hn : ‖n‖ = 1) (hu : ⟪n,u⟫ = 0) (hv : ⟪n,v⟫ = 0) :
    cross u v = triple n u v • n := by
  have he := triple_cross n u v
  rw [hu,hv,zero_smul,zero_smul,sub_zero] at he
  have hh := triple_cross n n (cross u v)
  rw [he,cross_zero,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,inner_cross] at hh
  exact (sub_eq_zero.mp hh.symm).symm

theorem triple_sq (hn : ‖n‖ = 1) (hu : ⟪n,u⟫ = 0) (hv : ⟪n,v⟫ = 0) :
    (triple n u v)^2 = ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2 := by
  have hh := cross_dot u v u v
  rw [cross_tangent hn hu hv,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,real_inner_comm u v] at hh
  linarith

def rotor (b : Bil3) : E3 :=
  WithLp.toLp 2 ![b (ev 1) (ev 2) - b (ev 2) (ev 1),
    b (ev 2) (ev 0) - b (ev 0) (ev 2),b (ev 0) (ev 1) - b (ev 1) (ev 0)]


theorem rotor_eq (b : Bil3) (u v : E3) :
    b u v - b v u = ⟪cross u v,rotor b⟫ := by
  conv_lhs =>
    rw [← ev_sum u,← ev_sum v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul]
  simp [dot,Fin.sum_univ_succ,cross,rotor]
  ring

theorem curl_eq (N : E3 → E3) (W : E3 → (E3 →L[ℝ] ℝ)) (x : E3) :
    curl N W x = ⟪N x,rotor (fderiv ℝ W x)⟫ := by
  simp [dot,Fin.sum_univ_succ,rotor,curl]
  ring

theorem curl_tangent {N : E3 → E3} {x : E3} (W : E3 → (E3 →L[ℝ] ℝ))
    (hn : ‖N x‖ = 1) (hu : ⟪N x,u⟫ = 0) (hv : ⟪N x,v⟫ = 0) :
    fderiv ℝ W x u v - fderiv ℝ W x v u = triple (N x) u v * curl N W x := by
  rw [rotor_eq,cross_tangent hn hu hv,real_inner_smul_left,← curl_eq]


theorem nonzero (p : E3 →L[ℝ] Plane) (hu : p u = (1,0)) (hv : p v = (0,1)) :
    cross u v ≠ 0 := by
  intro h
  have he := triple_cross u u v
  rw [h,cross_zero] at he
  have hh := congrArg p he
  rw [map_zero,map_sub,map_smul,map_smul,hu,hv] at hh
  have hh' := congrArg Prod.snd hh
  have hz : ⟪u,u⟫ = 0 := by simpa using hh'.symm
  rw [inner_self_eq_zero.mp hz,map_zero] at hu
  simpa using (congrArg Prod.fst hu)


def volumeForm : E3 →L[ℝ] Bil3 :=
  ({
      toFun := tripleL
      map_add' := by
        intro x y
        ext u v
        simp [triple]
        ring
      map_smul' := by
        intro a x
        ext u v
        simp [triple]
        ring } : E3 →ₗ[ℝ] Bil3).toContinuousLinearMap

theorem volumeForm_apply (u v w : E3) : volumeForm u v w = triple u v w := rfl

theorem curl_continuous {N : E3 → E3} {x : E3} {W : E3 → (E3 →L[ℝ] ℝ)}
    (hn : ContinuousAt N x) (hw : ContDiffAt ℝ 1 W x) :
    ContinuousAt (curl N W) x := by
  have hd := hw.continuousAt_fderiv one_ne_zero
  have he (i j : Fin 3) := (hd.clm_apply (continuousAt_const (y := ev i))).clm_apply
    (continuousAt_const (y := ev j))
  have hf (i : Fin 3) := (EuclideanSpace.proj i).continuous.continuousAt.comp hn
  exact (((hf 0).mul ((he 1 2).sub (he 2 1))).add
    ((hf 1).mul ((he 2 0).sub (he 0 2)))).add
    ((hf 2).mul ((he 0 1).sub (he 1 0)))

end Cut.Surface

end StationaryEnds.RiemannianAppendix
