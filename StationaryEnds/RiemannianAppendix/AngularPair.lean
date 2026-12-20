module

public import StationaryEnds.RiemannianAppendix.GeodesicDeviation
public import StationaryEnds.RiemannianAppendix.ParallelFrame

/-!
# Jacobi components in a parallel orthonormal frame

Only the metric compatibility and the Jacobi equation are used to
obtain the scalar system. The longitudinal component vanishes by the
initial conditions and the skew symmetry of curvature.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} {C : MetricConnection g}

theorem frame_resolution {G : Bil3} {W : Frame} (h : OrthonormalAt G W) (v : E3) :
    (∑ i, G (W (axes i)) v • W (axes i)) = v := by
  obtain ⟨v,rfl⟩ := frame_onto h v
  simp only [frame_pairing h,← map_smul,← map_sum]
  apply congrArg W
  simpa only [axes,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis] using axes.sum_repr v

theorem axes_inner (i j : Fin 3) :
    ⟪axes i,axes j⟫ = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j

variable {q u Y Z : ℝ → E3} {T : ℝ} {W : ℝ → Frame}

def component (g : E3 → Bil3) (q : ℝ → E3) (W : ℝ → Frame) (Y : ℝ → E3)
    (i : Fin 3) (t : ℝ) := g (q t) (W t (axes i)) (Y t)

def tidal (C : MetricConnection g) (q u : ℝ → E3) (W : ℝ → Frame)
    (i j : Fin 3) (t : ℝ) :=
  g (q t) (C.curvature (q t) (W t (axes i)) (u t) (u t)) (W t (axes j))

namespace ParallelFrame
variable (P : C.ParallelFrame q u T W) (h : C.Geodesic 0 T q u)
  (J : C.Jacobi q u Y Z)

include P h J in
theorem component_deriv (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (component g q W Y i) (component g q W Z i t) t := by
  simpa only [component,neg_add_cancel,map_zero,zero_apply,zero_add,sub_add_cancel]
    using! C.product_rule (h.tangent _ ht) (P.column (axes i) t ht) (J.first t)

include P in
theorem projection (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) (v : E3) :
    g (q t) (W t (axes i)) (C.curvature (q t) v (u t) (u t)) =
    tidal C q u W i 1 t * g (q t) (W t (axes 1)) v +
    tidal C q u W i 2 t * g (q t) (W t (axes 2)) v := by
  rw [C.symm,C.jacobi_symm]
  conv_lhs => rhs; rw [← frame_resolution (P.ortho t ht) v]
  simp only [Fin.sum_univ_three,map_add,map_smul,smul_eq_mul,P.axis t ht,
    C.orthogonal,tidal]
  ring

include P h J in
theorem component_second (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (component g q W Z i)
      (-(tidal C q u W i 1 t * component g q W Y 1 t +
        tidal C q u W i 2 t * component g q W Y 2 t)) t := by
  have he := C.product_rule (h.tangent _ ht) (P.column (axes i) t ht) (J.second t)
  simpa only [component,neg_add_cancel,map_zero,zero_apply,zero_add,sub_add_cancel,
    map_neg,P.projection i ht] using! he

private theorem const_zero {F : ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, HasDerivAt F 0 t)
    (h₀ : F 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) : F t = 0 := by
  rcases lt_or_eq_of_le ht.1 with ht'|ht'
  · have hc := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := F)
      (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [((h s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_Icc (ht'.trans_le ht.2) s hs)]
        simp) ht ⟨le_rfl,ht.1.trans ht.2⟩
    exact hc.trans h₀
  · rwa [←ht']

include P h J in
theorem transverse (hY : Y 0 = 0) (hZ : component g q W Z 0 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Y t = component g q W Y 1 t • W t (axes 1) + component g q W Y 2 t • W t (axes 2) := by
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (component g q W Z 0) 0 s := by
    simpa only [tidal,P.axis s hs,C.curvature_same,map_zero,zero_apply,
      zero_mul,zero_add,neg_zero] using P.component_second h J 0 hs
  have hy (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (component g q W Y 0) 0 s := by
    rw [← const_zero hz hZ hs]
    exact P.component_deriv h J 0 hs
  have h0 := const_zero hy (by simp [component,hY]) ht
  have he := frame_resolution (P.ortho t ht) (Y t)
  rw [Fin.sum_univ_three,show g (q t) (W t (axes 0)) (Y t) = 0 from h0,
    zero_smul,zero_add] at he
  exact he.symm

end ParallelFrame

structure AngularPair (C : MetricConnection g) (q u : ℝ → E3) (T : ℝ) (W : ℝ → Frame)
    extends C.ParallelFrame q u T W, C.Geodesic 0 T q u where
  positive : 0 < T
  Y₁ : ℝ → E3
  Y₂ : ℝ → E3
  Z₁ : ℝ → E3
  Z₂ : ℝ → E3
  field₁ : C.Jacobi q u Y₁ Z₁
  field₂ : C.Jacobi q u Y₂ Z₂
  initial₁ : Y₁ 0 = 0 ∧ Z₁ 0 = W 0 (axes 1)
  initial₂ : Y₂ 0 = 0 ∧ Z₂ 0 = W 0 (axes 2)

namespace AngularPair
variable (A : C.AngularPair q u T W)

theorem tidal_symm (i j : Fin 3) (t : ℝ) :
    C.tidal q u W i j t = C.tidal q u W j i t :=
  C.jacobi_symm _ _ _ _

def system : JacobiPair T where
  a := component g q W A.Y₁ 1
  b := component g q W A.Y₂ 1
  c := component g q W A.Y₁ 2
  d := component g q W A.Y₂ 2
  u := component g q W A.Z₁ 1
  v := component g q W A.Z₂ 1
  w := component g q W A.Z₁ 2
  z := component g q W A.Z₂ 2
  k := C.tidal q u W 1 1
  m := C.tidal q u W 1 2
  n := C.tidal q u W 2 2
  base := by simp [component,A.initial₁.1,A.initial₂.1]
  initial := by
    have h₀ := A.ortho 0 ⟨le_rfl,A.positive.le⟩
    simp only [component,A.initial₁.2,A.initial₂.2,frame_pairing h₀,axes_inner]
    norm_num
  equations := by
    intro t ht
    have h := Ico_subset_Icc_self ht
    refine ⟨A.toParallelFrame.component_deriv A.toGeodesic A.field₁ 1 h,A.toParallelFrame.component_deriv A.toGeodesic A.field₂ 1 h,A.toParallelFrame.component_deriv A.toGeodesic A.field₁ 2 h,A.toParallelFrame.component_deriv A.toGeodesic A.field₂ 2 h,
      A.toParallelFrame.component_second A.toGeodesic A.field₁ 1 h,A.toParallelFrame.component_second A.toGeodesic A.field₂ 1 h,?_,?_⟩
    · rw [tidal_symm (C := C) (q := q) (u := u) (W := W) 1 2]
      exact A.toParallelFrame.component_second A.toGeodesic A.field₁ 2 h
    · rw [tidal_symm (C := C) (q := q) (u := u) (W := W) 1 2]
      exact A.toParallelFrame.component_second A.toGeodesic A.field₂ 2 h

theorem first_col {s : ℝ} (hs : s ∈ Icc 0 T) :
    A.Y₁ s = A.system.a s • W s (axes 1) + A.system.c s • W s (axes 2) := by
  have h₀ := A.ortho 0 ⟨le_rfl,A.positive.le⟩
  exact A.toParallelFrame.transverse A.toGeodesic A.field₁ A.initial₁.1
    (by simp [component,A.initial₁.2,frame_pairing h₀,axes_inner]) hs

theorem second_col {s : ℝ} (hs : s ∈ Icc 0 T) :
    A.Y₂ s = A.system.b s • W s (axes 1) + A.system.d s • W s (axes 2) := by
  have h₀ := A.ortho 0 ⟨le_rfl,A.positive.le⟩
  exact A.toParallelFrame.transverse A.toGeodesic A.field₂ A.initial₂.1
    (by simp [component,A.initial₂.2,frame_pairing h₀,axes_inner]) hs

theorem differential {L U : Frame} {s : ℝ} (hs : s ∈ Ioo 0 T)
    (h₀ : L (U (axes 0)) = u s)
    (h₁ : s • L (U (axes 1)) = A.Y₁ s)
    (h₂ : s • L (U (axes 2)) = A.Y₂ s) :
    L.comp U = (W s).comp (A.system.radial s) := by
  have he (i : Fin 3) : A.system.radial s (axes i) =
      ∑ j, A.system.columns s j i • axes j := Matrix.toLin_self axes axes _ i
  have hc := Ioo_subset_Icc_self hs
  suffices ∀ i, L (U (axes i)) = W s (A.system.radial s (axes i)) from
    ContinuousLinearMap.ext (fun v => LinearMap.congr_fun
      (axes.ext (f₁ := (L.comp U).toLinearMap)
        (f₂ := ((W s).comp (A.system.radial s)).toLinearMap) this) v)
  intro i
  rw [he,Fin.sum_univ_three]
  fin_cases i
  · simpa [JacobiPair.columns,A.axis _ hc] using h₀
  · have h := h₁.trans (A.first_col hc)
    apply smul_right_injective _ hs.1.ne'
    simpa [JacobiPair.columns,smul_add,smul_smul,mul_div_cancel₀ _ hs.1.ne'] using h
  · have h := h₂.trans (A.second_col hc)
    apply smul_right_injective _ hs.1.ne'
    simpa [JacobiPair.columns,smul_add,smul_smul,mul_div_cancel₀ _ hs.1.ne'] using h

end AngularPair
end MetricConnection
end StationaryEnds.RiemannianAppendix
