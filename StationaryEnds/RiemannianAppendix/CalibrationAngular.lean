module

public import StationaryEnds.RiemannianAppendix.CalibrationBoundaryRates
public import StationaryEnds.RiemannianAppendix.PrimitiveChart
public import StationaryEnds.RiemannianAppendix.AngularDifferential
public import StationaryEnds.RiemannianAppendix.AngularMeasure
public import StationaryEnds.RiemannianAppendix.SpinFlux

/-!
# Angular coordinates adapted to a primitive phase

The tangential lower bound excludes critical points in every angle
chart. Reparametrization respects the physical orientation, and the
Jacobian integral gives the normalized face area.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Calibration.Derivatives MetricConnection Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {R a D w L M K b : ℝ}
    {T : RegularCut o R a D w} {P : Side T.core}
    {g : E3 → Bil3} {C : MetricConnection g} {B : MetricFace C Φ μ P}
    {u v : E3 → ℝ} {d : Stokes.Form E3}


variable {c : ℝ}

omit [PreconnectedSpace X] in
theorem angular_rank (B : MetricFace C Φ μ P) (A : Angles Φ P) (z : Plane)
    {F : Plane → ℝ}
    (hd : ∀ v, fderiv ℝ F z v = d (A.u z) (fderiv ℝ A.u z v))
    (hu : Spin.Representative d (A.u z) u)
    (hp : 0 < Surface.gradNorm C (threshold T Φ) u (A.u z)) : fderiv ℝ F z ≠ 0 := by
  intro hz
  have h (i : Fin 3) (hi : i ≠ 2) :
      fderiv ℝ u (A.u z) (C.axis (threshold T Φ) (A.u z) i) = 0 := by
    have ht := C.axis_tangent (threshold T Φ) (A.u z) hi
    unfold threshold at ht
    rw [fderiv_const_sub,neg_apply,neg_eq_zero] at ht
    obtain ⟨p,hp⟩ := A.tangent_onto B z ht
    unfold threshold
    rw [hu.2.eq_of_nhds,← hp,← hd,hz,zero_apply]
  simp only [Surface.gradNorm,h 0 (by decide),h 1 (by decide)] at hp
  norm_num at hp

theorem oriented_angles (U : LengthDomain Φ (closure P.U) 1) (Y : OrientedFace B c)
    {F : C(U.Point,Circle)} (hp : Primitive (Y.A.surface B) (onFace B U F))
    (hf : Spin.SmoothPhase (Φ ⁻¹' closure P.U) v d)
    (he : ∀ x, F x = (v (Φ.symm (U.e x)) : Circle))
    (hgrad : ∀ x, Φ x ∈ frontier P.U → ∀ u, Spin.Representative d x u →
      0 < Surface.gradNorm C (threshold T Φ) u x) :
    ∃ Z : OrientedFace B c, ∀ z, (v (Z.A.u z) : Circle) = (z.1 : Circle) := by
  obtain ⟨a,b,f,hab,hf',h₀,hd⟩ := primitive_lift U Y hp hf he
  have hr (z : Plane) : fderiv ℝ f z ≠ 0 := by
    have hz := Y.A.mem z
    obtain ⟨u,hu,he⟩ := hf _ (frontier_subset_closure hz)
    have hl : Spin.Representative d (Y.A.u z) u := ⟨hu,he.mono fun _ h => h.2⟩
    exact angular_rank B Y.A z (hd z) hl (hgrad _ hz u hl)
  obtain ⟨Z,hZ⟩ := Y.A.primitive_chart B hab hf' hr Y.nonzero Y.width_le
  refine ⟨Z,fun z => ?_⟩
  obtain ⟨p,he',hp⟩ := hZ z
  rw [he',←h₀,hp]

omit [PreconnectedSpace X] in
theorem angular_area (B : MetricFace C Φ μ P) (H : FaceAtlas Φ P) (A : Angles Φ P) :
    (∫ z in square, Spin.areaElement g A.u z) = R^2 * (H.area g).real univ := by
  rw [A.angular_total H B,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  change Spin.areaElement g A.u z = R^2 * A.element g z
  rw [Angles.element,mul_div_cancel₀ _ (pow_ne_zero 2 B.scale.ne')]
  rfl

end StationaryEnds.RiemannianAppendix.Cut.Calibration
