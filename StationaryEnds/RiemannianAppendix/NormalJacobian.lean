module

public import StationaryEnds.RiemannianAppendix.SurfaceParts

/-!
# The signed normal Jacobian

The cofactor calculation identifies the chart Jacobian of the
Euclidean Gauss map with the intrinsic determinant expressed
through the projected Cartesian fields. Orthogonal changes of
coordinates act by an integer sign.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace

namespace Cut.Surface

theorem triple_cyclic (u v w : E3) : triple u v w = triple v w u := by
  unfold triple
  ring

theorem triple_swap (u v w : E3) : triple u v w = -triple u w v := by
  unfold triple
  ring

def cofactor (n : E3) (A : E3 →L[ℝ] E3) : E3 :=
  WithLp.toLp 2 ![triple n (A (ev 1)) (A (ev 2)),
    triple n (A (ev 2)) (A (ev 0)),triple n (A (ev 0)) (A (ev 1))]

theorem triple_map (n : E3) (A : E3 →L[ℝ] E3) (u v : E3) :
    triple n (A u) (A v) = ⟪cross u v,cofactor n A⟫ := by
  let b : Bil3 := ContinuousLinearMap.compL ℝ E3 E3 ℝ
    |>.flip A |>.comp ((volumeForm n).comp A)
  have he : rotor b = (2:ℝ) • cofactor n A := by
    have hb (v w : E3) : b v w = triple n (A v) (A w) := rfl
    ext i
    fin_cases i <;> simp [rotor,cofactor,hb,triple] <;> ring
  have hh := rotor_eq b u v
  rw [he,real_inner_smul_right] at hh
  change triple n (A u) (A v) - triple n (A v) (A u) = _ at hh
  rw [triple_swap n (A v)] at hh
  linarith

def shape (N : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  (fderiv ℝ N x).comp (ContinuousLinearMap.id ℝ E3 -
    (innerSL ℝ (N x)).smulRight (N x))

theorem shape_apply (N : E3 → E3) (x v : E3) :
    shape N x v = fderiv ℝ N x (project N x v) := by
  simp [shape,project,real_inner_comm v (N x)]

variable {S : Set E3} {N : E3 → E3} {x u v : E3}

theorem shape_tangent (hu : ⟪N x,u⟫ = 0) :
    shape N x u = fderiv ℝ N x u := by
  simp [shape,hu]

theorem gauss_columns (N : E3 → E3) (x : E3) :
    let a := shape N x (ev 0)
    let b := shape N x (ev 1)
    let c := shape N x (ev 2)
    gauss N x = cross b c 0 + cross c a 1 + cross a b 2 := by
  dsimp only
  simp only [gauss,← shape_apply,ev_left,Fin.sum_univ_succ]
  simp [cross]
  ring


theorem Embedded.normal_cofactor (B : Embedded S N) (hx : x ∈ S) :
    ⟪N x,cofactor (N x) (shape N x)⟫ = gauss N x := by
  have ht (u : E3) : ⟪N x,shape N x u⟫ = 0 := by
    rw [shape_apply,B.normal_deriv hx]
  have he (v w : E3) := cross_tangent (B.unit hx) (ht v) (ht w)
  rw [dot,gauss_columns]
  dsimp only
  rw [he,he,he]
  simp [Fin.sum_univ_succ,cofactor]
  ring

theorem Embedded.normal_jacobian (B : Embedded S N) (hx : x ∈ S)
    (hu : ⟪N x,u⟫ = 0) (hv : ⟪N x,v⟫ = 0) :
    triple (N x) (fderiv ℝ N x u) (fderiv ℝ N x v) = triple (N x) u v * gauss N x := by
  rw [← shape_tangent hu,← shape_tangent hv,triple_map,cross_tangent (B.unit hx) hu hv,
    real_inner_smul_left,B.normal_cofactor hx]


variable (Q : E3 ≃ₗᵢ[ℝ] E3)

def polarity := triple (Q (ev 0)) (Q (ev 1)) (Q (ev 2))

theorem basis_normal {i j : Fin 3} (h : i ≠ j) :
    ⟪Q (ev i),Q (ev j)⟫ = 0 := by
  rw [Q.inner_map_map,ev_left]
  simp [ev,h]

theorem polarity_sq : (polarity Q)^2 = 1 := by
  rw [polarity,triple_sq (by rw [Q.norm_map,ev_norm]) (basis_normal Q (by decide))
    (basis_normal Q (by decide)),basis_normal Q (i := 1) (j := 2) (by decide)]
  simp [ev_norm]

theorem integer_polarity : ∃ e : ℤ, (e:ℝ) = polarity Q := by
  rcases sq_eq_one_iff.mp (polarity_sq Q) with h | h
  · exact ⟨1,by simp [h]⟩
  exact ⟨-1,by simp [h]⟩

theorem cofactor_column (n : E3) {i j k : Fin 3} (hj : i ≠ j) (hk : i ≠ k) :
    triple (Q n) (Q (ev j)) (Q (ev k)) =
      triple (Q (ev i)) (Q (ev j)) (Q (ev k)) * n i := by
  rw [← inner_cross,cross_tangent (by rw [Q.norm_map,ev_norm])
    (basis_normal Q hj) (basis_normal Q hk),real_inner_smul_right,Q.inner_map_map,ev_right]


theorem cofactor_orthogonal (n : E3) :
    cofactor (Q n) Q.toContinuousLinearEquiv.toContinuousLinearMap = polarity Q • n := by
  ext i
  fin_cases i
  · exact cofactor_column Q n (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  · change triple (Q n) (Q (ev 2)) (Q (ev 0)) = polarity Q * n 1
    rw [cofactor_column Q n (i := 1) (by decide) (by decide),polarity,triple_cyclic (Q (ev 0))]
  change triple (Q n) (Q (ev 0)) (Q (ev 1)) = polarity Q * n 2
  rw [cofactor_column Q n (i := 2) (by decide) (by decide),polarity,triple_cyclic (Q (ev 2))]

theorem triple_orthogonal (n u v : E3) :
    triple (Q n) (Q u) (Q v) = polarity Q * triple n u v := by
  have h := triple_map (Q n) Q.toContinuousLinearEquiv.toContinuousLinearMap u v
  rw [cofactor_orthogonal,real_inner_smul_right,real_inner_comm,inner_cross] at h
  exact h

theorem Embedded.projected_jacobian (B : Embedded S N) (hx : x ∈ S)
    (hu : ⟪N x,u⟫ = 0) (hv : ⟪N x,v⟫ = 0) :
    cross (Q (fderiv ℝ N x u)) (Q (fderiv ℝ N x v)) 2 =
      polarity Q * triple (N x) u v * (Q (N x) 2 * gauss N x) := by
  have h (u : E3) : ⟪Q (N x),Q (fderiv ℝ N x u)⟫ = 0 := by
    rw [Q.inner_map_map,B.normal_deriv hx]
  rw [cross_tangent (by rw [Q.norm_map,B.unit hx]) (h u) (h v),
    triple_orthogonal,B.normal_jacobian hx hu hv]
  simp
  ring

end Cut.Surface

end StationaryEnds.RiemannianAppendix
