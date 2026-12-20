module

public import StationaryEnds.RiemannianAppendix.AngularPair

/-!
# The index form in the parallel transverse plane

Lift every continuous, piecewise C¹ plane variation to the parallel
frame along the same physical geodesic. Its covariant derivative is the
lift of the ordinary derivative. Minimality therefore gives the index
inequality used to exclude a conjugate point.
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
open JacobiPair

def transverse : Plane →L[ℝ] E3 :=
  (EuclideanSpace.proj 0).smulRight (axes 1) + (EuclideanSpace.proj 1).smulRight (axes 2)

theorem transverse_apply (v : Plane) :
    transverse v = v 0 • axes 1 + v 1 • axes 2 := rfl

theorem plane_dot (v w : Plane) : ⟪v,w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

theorem transverse_inner (v w : Plane) : ⟪transverse v,transverse w⟫ = ⟪v,w⟫ := by
  rw [plane_dot,transverse_apply,transverse_apply]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    axes_inner]
  norm_num
  ring

namespace AngularPair

variable {T : ℝ} {q u : ℝ → E3} {W : ℝ → Frame} (A : C.AngularPair q u T W)

theorem plane_curvature (v : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    g (q t) (C.curvature (q t) (W t (transverse v)) (u t) (u t))
      (W t (transverse v)) = ⟪A.system.curvature t v,v⟫ := by
  have h (i : Fin 3) := A.toParallelFrame.projection i ht (W t (transverse v))
  conv_lhs =>
    rhs
    rw [transverse_apply,map_add,map_smul,map_smul]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    C.symm _ _ (W t (axes 1)),C.symm _ _ (W t (axes 2)),h 1,h 2,
    tidal_symm (C := C) (q := q) (u := u) (W := W) 2 1]
  simp only [frame_pairing (A.ortho t ht),transverse_apply,inner_add_right,
    real_inner_smul_right,axes_inner,plane_dot,curvature_apply,pair₀,pair₁]
  norm_num [system]
  ring

include A in
theorem continuous_frame : ContinuousOn W (Icc 0 T) :=
  fun t ht => (A.equation t ht).continuousAt.continuousWithinAt

include A in
theorem continuous_tidal (i j : Fin 3) :
    ContinuousOn (C.tidal q u W i j) (Icc 0 T) := by
  have hc : ContinuousOn q (Icc 0 T) := fun t ht =>
    (A.tangent t ht).continuousAt.continuousWithinAt
  have hu := A.toGeodesic.admissible.2
  have hw := A.continuous_frame
  let Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 := C.Γ
  have hΓ : ContinuousOn (fun t => Γ (q t)) (Icc 0 T) := C.smoothΓ.continuous.comp_continuousOn hc
  have hg : ContinuousOn (fun t => g (q t)) (Icc 0 T) := C.smooth.continuous.comp_continuousOn hc
  have hd : Continuous (fun z : E3 × E3 => fderiv ℝ Γ z.1 z.2) :=
    C.smoothΓ.continuous_fderiv_apply (by simp)
  have h1 : ContinuousOn (fun t => fderiv ℝ Γ (q t) (W t (axes i))) (Icc 0 T) :=
    hd.comp_continuousOn (hc.prodMk (hw.clm_apply continuousOn_const))
  have h2 : ContinuousOn (fun t => fderiv ℝ Γ (q t) (u t)) (Icc 0 T) :=
    hd.comp_continuousOn (hc.prodMk hu)
  have he (k : Fin 3) : ContinuousOn (fun t => W t (axes k)) (Icc 0 T) :=
    hw.clm_apply continuousOn_const
  have h3 := ((h1.clm_apply hu).clm_apply hu).sub ((h2.clm_apply (he i)).clm_apply hu)
  have h4 := (hΓ.clm_apply (he i)).clm_apply ((hΓ.clm_apply hu).clm_apply hu)
  have h5 := (hΓ.clm_apply hu).clm_apply ((hΓ.clm_apply (he i)).clm_apply hu)
  exact (hg.clm_apply ((h3.add h4).sub h5)).clm_apply (he j)

theorem continuous_curvature : ContinuousOn A.system.curvature (Ico 0 T) := by
  apply ContinuousOn.mono (s := Icc 0 T) _ Ico_subset_Icc_self
  have hk : ContinuousOn A.system.k (Icc 0 T) := A.continuous_tidal 1 1
  have hm : ContinuousOn A.system.m (Icc 0 T) := A.continuous_tidal 1 2
  have hn : ContinuousOn A.system.n (Icc 0 T) := A.continuous_tidal 2 2
  unfold JacobiPair.curvature
  fun_prop

def lift (W : ℝ → Frame) (V : ℝ → Plane) (t : ℝ) := W t (transverse (V t))

def velocity (C : MetricConnection g) (q u : ℝ → E3) (W : ℝ → Frame)
    (V V' : ℝ → Plane) (t : ℝ) :=
  W t (transverse (V' t)) - C.Γ (q t) (u t) (lift W V t)

variable {a b : ℝ} {V V' : ℝ → Plane}

include A in
theorem admissible (hI : Icc a b ⊆ Icc 0 T) (hV : IndexForm.Admissible a b V V') :
    IndexForm.Admissible a b (lift W V) (velocity C q u W V V') := by
  constructor
  · intro t ht
    have he := transverse.hasFDerivAt.comp_hasDerivAt t (hV.1 t ht)
    refine ((A.equation t (hI ht)).clm_apply he).congr_deriv ?_
    simp [velocity,lift,sub_eq_add_neg,add_comm]
  · have hc : ContinuousOn q (Icc a b) := fun t ht =>
      (A.tangent t (hI ht)).continuousAt.continuousWithinAt
    have hu := A.toGeodesic.admissible.2.mono hI
    have hw := A.continuous_frame.mono hI
    have hv : ContinuousOn V (Icc a b) := fun t ht => (hV.1 t ht).continuousAt.continuousWithinAt
    exact (hw.clm_apply (transverse.continuous.comp_continuousOn hV.2)).sub
      (((C.smoothΓ.continuous.comp_continuousOn hc).clm_apply hu).clm_apply
        (hw.clm_apply (transverse.continuous.comp_continuousOn hv)))

theorem index_eq (hI : Icc a b ⊆ Icc 0 T) (hab : a ≤ b) (V V' : ℝ → Plane) :
    action C.indexDensity a b q u (lift W V) (velocity C q u W V V') 0 =
      IndexForm.value A.system.curvature a b V V' := by
  rw [action_zero,IndexForm.value]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  simp only [indexDensity,velocity,sub_add_cancel,lift,IndexForm.density,
    frame_pairing (A.ortho t (hI ht)),transverse_inner,A.plane_curvature (V t) (hI ht)]

theorem stable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X}
    {μ : Measure X} (h : Physical μ Φ g) (hunit : C.UnitArc 0 T q u)
    (hd : dist (Φ (q T)) (Φ (q 0)) = T) : IndexForm.Stable A.system.curvature T := by
  intro s hs V V' D D' hv hd' h₀ hm h₁
  have hl : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2.le
  have hr : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs.1.le le_rfl
  have hseg {a b : ℝ} (hi : Icc a b ⊆ Icc 0 T) : C.UnitArc a b q u :=
    ⟨⟨fun _ ht => A.tangent _ (hi ht),fun _ ht => A.motion _ (hi ht)⟩,
      fun _ ht => hunit.unit _ (hi ht)⟩
  have hj : C.MinimizingJoin Φ 0 s T q u q u := ⟨hseg hl,hseg hr,hs,rfl,by rwa [sub_zero]⟩
  rw [← A.index_eq hl hs.1.le,← A.index_eq hr hs.2.le]
  exact hj.index_nonnegative h (A.admissible hl hv) (A.admissible hr hd')
    (by simp [lift,h₀]) (by simp [lift,hm]) (by simp [lift,h₁])

end AngularPair
end MetricConnection
end StationaryEnds.RiemannianAppendix
