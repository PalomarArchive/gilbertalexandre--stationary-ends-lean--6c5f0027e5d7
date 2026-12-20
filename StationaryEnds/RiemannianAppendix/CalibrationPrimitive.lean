module

public import StationaryEnds.RiemannianAppendix.ActualEntry
public import StationaryEnds.RiemannianAppendix.CalibrationTubeMass
public import StationaryEnds.RiemannianAppendix.PeriodGenerators
public import StationaryEnds.RiemannianAppendix.SpinCritical

/-!
# Primitive boundary period on the compact side

Specialize the integral splitting to one torus. A Bézout pair of
boundary periods allows a circle-valued representative with connected
regular boundary fibers. Real-valued adjustments preserve this class.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection GradientFlow Truncation

def coords (A : AngularSurface) : TorusParameter A.T where
  φ z := A.e.symm (flatTorus.φ z)
  cont := A.e.symm.continuous.comp flatTorus.cont
  first z := by rw [flatTorus.first]
  second z := by rw [flatTorus.second]
  fibers x y h := flatTorus.fibers x y (A.e.symm.injective h)
  horizontal := A.meridian
  vertical := A.longitude
  density := A.density
  positive := A.positive
  regular := A.regular

def Primitive (A : AngularSurface) (F : C(A.T,Circle)) : Prop :=
  IsCoprime (winding F (coords A).meridian) (winding F (coords A).longitude)

theorem Primitive.adjust {A : AngularSurface} {F : C(A.T,Circle)}
    (h : Primitive A F) (u : C(A.T,ℝ)) : Primitive A (adjusted F u) := by
  rwa [Primitive,adjusted_winding,adjusted_winding]

theorem Primitive.nonzero {A : AngularSurface} {F : C(A.T,Circle)}
    (h : Primitive A F) : ∃ γ : RectLoop A.T, winding F γ ≠ 0 := by
  by_contra! hn
  obtain ⟨a,b,he⟩ := h
  simp [hn] at he

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X} {R a D w c : ℝ}
    {g : E3 → Bil3} {C : MetricConnection g} {T : RegularCut o R a D w}
    {P : Side T.core} {B : MetricFace C Φ μ P}
    (U : LengthDomain Φ (closure P.U) 1) (Y : OrientedFace B c)

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem face_base_e (u : B.Point) :
    U.e (face_base U B u) = Φ u.x :=
  (compactDomain U).inv (by rw [compact_range]; exact frontier_subset_closure u.mem)

theorem primitive [ProperSpace X] (hc : c < 0) (hb : Bornology.IsBounded P.U) :
    ∃ F : C(U.Point,Circle), Primitive (Y.A.surface B) (onFace B U F) := by
  let R' := Y.region hc hb
  obtain ⟨f,q,v,hf,hq,hv,_⟩ := R'.generators
  have hi (x : U.Point) : Φ.symm (U.e x) ∈ R'.K := by
    change Φ (Φ.symm (U.e x)) ∈ closure P.U
    rw [Φ.apply_symm_apply]
    exact (compact_range U).subset (mem_range_self x)
  let F : C(U.Point,Circle) := ⟨fun x => f 0 (Φ.symm (U.e x)),
    continuous_iff_continuousAt.mpr fun x =>
      (hf 0 _ ((R'.depth_sign.mpr (hi x)).trans_lt (by norm_num))).continuousAt.comp
        (Φ.symm.continuous.continuousAt) |>.comp U.continuous.continuousAt⟩
  refine ⟨F,(v 0).2,-(v 0).1,?_⟩
  have he := (hq 0 0).read (coords (Y.A.surface B)) (onFace B U F) (by
    intro z
    let u : B.Point := (coords (Y.A.surface B)).φ z
    change f 0 (Φ.symm (U.e (face_base U B u))) = f 0 (Y.tube.slice 0 z)
    rw [face_base_e U u, Φ.symm_apply_apply, Y.center]
    exact congrArg _ (Y.A.chart_value B z))
  have h₁ := hv 0 0
  rw [he,ite_eq_left rfl,Stokes.det₂] at h₁
  dsimp only at h₁
  linear_combination h₁

/-- A real adjustment on the compact side preserves the primitive
boundary class, even before the phase has been smoothed. -/
theorem preserved {F : C(U.Point,Circle)}
    (hp : Primitive (Y.A.surface B) (onFace B U F)) (u : C(U.Point,ℝ)) :
    Primitive (Y.A.surface B) (onFace B U (adjusted F u)) :=
  hp.adjust (u.comp ⟨face_base U B,(face_base_lip U B).continuous⟩)

theorem primitive_lift {F : C(U.Point,Circle)}
    (hp : Primitive (Y.A.surface B) (onFace B U F))
    {f : E3 → ℝ} {d : E3 → E3 →L[ℝ] ℝ}
    (hf : Spin.SmoothPhase (Φ ⁻¹' closure P.U) f d)
    (he : ∀ x, F x = (f (Φ.symm (U.e x)) : Circle)) :
    ∃ (m n : ℤ) (u : Plane → ℝ), IsCoprime m n ∧ PeriodicLift u m n ∧
      (∀ z, (u z : Circle) = (f (Y.A.u z) : Circle)) ∧
      ∀ z v, fderiv ℝ u z v = d (Y.A.u z) (fderiv ℝ Y.A.u z v) := by
  let A := coords (Y.A.surface B)
  let H := onFace B U F
  obtain ⟨u,hu,h⟩ := A.lifts H
  have ht (z : Plane) : (u z : Circle) = (f (Y.A.u z) : Circle) := by
    rw [h]
    let p : B.Point := A.φ z
    change F (face_base U B p) = _
    rw [he,face_base_e U p,Φ.symm_apply_apply]
    exact congrArg (fun x => (f x : Circle)) (Y.A.chart_value B z)
  have hd (z : Plane) : ContDiffAt ℝ 2 u z ∧
      HasFDerivAt u ((d (Y.A.u z)).comp (fderiv ℝ Y.A.u z)) z := by
    obtain ⟨v,hv,hv'⟩ := hf _ (frontier_subset_closure (Y.A.mem z))
    have hY := Y.A.smooth.contDiffAt (x := z)
    have hloc := Stokes.difference (hu.continuousAt (x := z))
      (hv.continuousAt.comp hY.continuousAt)
      ((hY.continuousAt.eventually hv').mono fun w hw => (ht w).trans hw.1)
    have hv₂ := hv.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
    refine ⟨((hv₂.comp z hY).add contDiffAt_const).congr_of_eventuallyEq hloc,?_⟩
    have hvd := (hv₂.differentiableAt (by simp)).hasFDerivAt
    rw [hv'.self_of_nhds.2] at hvd
    exact ((hvd.comp z (hY.differentiableAt (by simp)).hasFDerivAt).add_const
      (u z - v (Y.A.u z))).congr_of_eventuallyEq hloc
  exact ⟨_,_,u,hp,A.periods (contDiff_iff_contDiffAt.mpr fun z => (hd z).1) H h,ht,
    fun z v => by rw [(hd z).2.fderiv]; rfl⟩

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
def phaseField (F : C(U.Point,Circle)) : PhaseField (closure P.U) :=
  ⟨fun x => F ((compactDomain U).π x),F.continuous.comp_continuousOn
    ((compactDomain U).inside.mono (compact_range U).symm.subset)⟩

theorem detects (r : ℝ) (F : C(U.Point,Circle))
    (h : ∀ γ : RectLoop B.Point, γ.length ≤ r → (Y.A.surface B).torus.cls γ ≠ 0 →
      winding (onFace B U F) γ ≠ 0) :
    Y.boundary.Detects (Y.boundary_range.subset.trans frontier_subset_closure) r := by
  intro γ hn hl
  exact ⟨phaseField U F,h γ hl hn⟩

theorem primitive_control [ProperSpace X] [CompactSpace B.Point] {L : ℝ}
    (Q : Controls g Φ D L) (hb : T.Bounds C Φ L) (hc : c < 0)
    (hk : Bornology.IsBounded P.U)
    (hr : ∀ z, Φ z ∈ closure P.U → ∀ v, 0 ≤ C.ricci z v)
    (hf : frontier (closure P.U) = frontier P.U)
    (hdiam : Metric.diam (univ : Set B.Point) ≤ windowSize D w L/4) :
    ∃ (F : C(U.Point,Circle)) (M : ℝ), 0 < M ∧ Tight F M ∧
      Primitive (Y.A.surface B) (onFace B U F) ∧
      M*R ≤ 2*(stretchFactor D w L + 1)*optimum (onFace B U F) := by
  obtain ⟨G,hG⟩ := primitive U Y hc hk
  obtain ⟨γ,hγ⟩ := hG.nonzero
  have hp := nonzero B U G hγ
  obtain ⟨u,hu,hc⟩ := control B Q hb U hr hf G hp hdiam
  exact ⟨_,_,hp,hu,preserved U Y hG u,hc⟩

end StationaryEnds.RiemannianAppendix.Cut.Calibration
