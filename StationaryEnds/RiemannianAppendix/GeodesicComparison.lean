module

public import StationaryEnds.RiemannianAppendix.TransverseIndex

/-!
# Exterior volume comparison from the Ricci tensor

The trace is taken on the full tangent space. The geodesic equation,
smoothness of the exponential and existence of minimizing initial
vectors suffice. We construct the parallel frame and Jacobi fields and
prove the index inequality using the length functional of the metric.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

/-- The endomorphism v ↦ R(v,u)u. -/
def tidalMap (x u : E3) : E3 →ₗ[ℝ] E3 where
  toFun v := C.curvature x v u u
  map_add' v w := by
    apply C.ext_vec x
    intro z
    rw [map_add (g x),add_apply,C.jacobi_symm x u (v+w) z,C.jacobi_symm x u v z,
      C.jacobi_symm x u w z,map_add]
  map_smul' a v := by
    apply C.ext_vec x
    intro z
    simp only [RingHom.id_apply,map_smul,smul_apply,smul_eq_mul]
    rw [C.jacobi_symm x u (a • v) z,C.jacobi_symm x u v z,map_smul,smul_eq_mul]

def ricci (x u : E3) := LinearMap.trace ℝ E3 (C.tidalMap x u)

theorem ricci_frame (x u : E3) {W : Frame} (hw : OrthonormalAt (g x) W) :
    C.ricci x u = ∑ i, g x (C.curvature x (W (axes i)) u u) (W (axes i)) := by
  have hs : Function.Surjective W.toLinearMap := frame_onto hw
  let A := LinearEquiv.ofBijective W.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let b := axes.map A
  have he (i : Fin 3) (z : E3) : b.repr z i = g x z (W (axes i)) := by
    obtain ⟨v,rfl⟩ := A.surjective z
    rw [show b = axes.map A from rfl,Module.Basis.map_repr,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,C.symm]
    change _ = g x (W (axes i)) (W v)
    rw [frame_pairing hw]
    exact (OrthonormalBasis.coe_toBasis_repr_apply _ _ _).trans
      (OrthonormalBasis.repr_apply_apply _ _ _)
  rw [ricci,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,he]
  rfl

variable {C} {q u : ℝ → E3} {T : ℝ} {W : ℝ → Frame}

theorem AngularPair.ricci (A : C.AngularPair q u T W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    C.ricci (q t) (u t) = A.system.k t + A.system.n t := by
  rw [C.ricci_frame _ _ (A.ortho t ht),Fin.sum_univ_three,A.axis t ht,
    C.curvature_same,map_zero,zero_apply,zero_add]
  rfl

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x o : X} {r₀ : ℝ}

namespace Exponential

variable (A : C.Exponential Φ x)

theorem frame {v : E3} (hv : ‖v‖ = 1) (ht : 0 < T) :
    ∃ (U : Frame) (W : ℝ → Frame), OrthonormalAt flatMetric U ∧ U (axes 0) = v ∧
      W 0 = (fderiv ℝ A.F 0).comp U ∧ C.ParallelFrame (A.ray v) (A.vel v) T W := by
  obtain ⟨U,hU,he⟩ := initial_axes hv
  let B := (fderiv ℝ A.F 0).comp U
  have hb : OrthonormalAt (g (A.ray v 0)) B := by
    unfold ray
    rw [zero_smul]
    refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
    exact (frame_pairing A.ortho (U p) (U q)).trans (frame_pairing hU p q)
  have h₀ : B (axes 0) = A.vel v 0 := by simp [B,vel,he]
  have hc : Continuous (A.ray v) :=
    continuous_iff_continuousAt.mpr (fun s => (A.tangent v s).continuousAt)
  have hd : Continuous (A.vel v) :=
    continuous_iff_continuousAt.mpr (fun s => (A.equation v s).continuousAt)
  obtain ⟨W,hW,h⟩ := (A.geodesic v 0 T).parallel_frame ht.le hc hd hb h₀
  exact ⟨U,W,hU,he,hW,h⟩

def fields (v : E3) (ht : 0 < T) {U : Frame}
    (h₀ : W 0 = (fderiv ℝ A.F 0).comp U)
    (hW : C.ParallelFrame (A.ray v) (A.vel v) T W) :
    C.AngularPair (A.ray v) (A.vel v) T W where
  toParallelFrame := hW
  toGeodesic := A.geodesic v 0 T
  positive := ht
  Y₁ := A.angular v (U (axes 1))
  Y₂ := A.angular v (U (axes 2))
  Z₁ := A.angularD v (U (axes 1))
  Z₂ := A.angularD v (U (axes 2))
  field₁ := A.jacobi v _
  field₂ := A.jacobi v _
  initial₁ := ⟨A.angular_zero _ _, by rw [h₀,A.angularD_zero]; rfl⟩
  initial₂ := ⟨A.angular_zero _ _, by rw [h₀,A.angularD_zero]; rfl⟩

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)

theorem variations (hmin : A.Reaches)
    (hr : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u) :
    (A.radialMap h hmin).GeodesicVariations Φ g o r₀ := by
  refine ⟨by rw [A.coordinates h hmin]; exact A.smooth.differentiable (by simp),A.inj h hmin,?_⟩
  intro v hv T ht hm
  obtain ⟨U,W,hU,he,h₀,hW⟩ := A.frame hv ht
  let D := A.fields v ht h₀ hW
  have hd : dist (Φ (A.ray v T)) (Φ (A.ray v 0)) = T := by
    have he' : dist (Φ (A.ray v T)) x = ‖T • v‖ := hm
    rw [show A.ray v 0 = A.F 0 by simp [ray],A.base,he',norm_smul,hv,mul_one,
      Real.norm_of_nonneg ht.le]
  refine ⟨D.system,U,D.continuous_curvature,D.stable h (A.unit_arc hv _ _) hd,hU,he,?_⟩
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  rw [A.coordinates]
  refine ⟨fun h' => ?_,W s,hW.ortho s hs',D.differential hs ?_ ?_ ?_⟩
  · rw [← D.ricci hs']
    exact hr _ h' _
  · rw [he]
    rfl
  · exact (map_smul (fderiv ℝ A.F (s • v)) s (U (axes 1))).symm
  · exact (map_smul (fderiv ℝ A.F (s • v)) s (U (axes 2))).symm

end Exponential

theorem comparison [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (h : Physical μ Φ g) (hr₀ : 0 ≤ r₀)
    (hr : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u)
    (hexp : ∀ x, ∃ A : C.Exponential Φ x, A.Reaches) :
    ExteriorNormals μ o r₀ ∧ AlignedNormals μ o r₀ := by
  apply aligned_of_variations h hr₀
  intro x
  obtain ⟨A,hmin⟩ := hexp x
  exact ⟨A.radialMap h hmin,A.variations h hmin hr⟩

end MetricConnection
end StationaryEnds.RiemannianAppendix
