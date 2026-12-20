module

public import StationaryEnds.Completeness.ExteriorRestriction

/-!
# Actual spacetime restriction

A stationary field satisfying the vacuum equation for large radius
induces a stationary product on a closed end. Its norm, shift and
spatial coefficients extend smoothly across the compact boundary.
All conformal powers have the same completeness test as in exterior
coordinates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

namespace ClosedEnd
variable {R : ℝ}


variable {a : Coords → Coords} {W : E3 → ℝ}

lemma norm_congr (h : RawVacuumAt (chartMetric g) N a v) (he : W =ᶠ[𝓝 v] N) :
    RawVacuumAt (chartMetric g) W a v := by
  refine ⟨h.positive,he.self_of_nhds.symm ▸ h.lapse,h.metric,
    h.norm.congr_of_eventuallyEq he,h.shift,fun i j => ?_⟩
  let z : Fin 4 → ℝ := Fin.cons (0:ℝ) (Ernst.vec v)
  have hc : Continuous (coordMap ∘ spat) :=
    coordMap.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have he' : (coordMap ∘ spat) z = v := rfl
  have ht : Tendsto (coordMap ∘ spat) (𝓝 z) (𝓝 v) := he' ▸ hc.continuousAt
  have hh : stat4 (inCoords W) a (inCoords (chartMetric g)) =ᶠ[𝓝 z]
      stat4 (inCoords N) a (inCoords (chartMetric g)) := by
    filter_upwards [ht.eventually he] with y hy
    exact congrArg (fun r => stationaryMetric4D r (a (spat y))
      (inCoords (chartMetric g) (spat y))) hy
  have hi := hh.mono fun y hy => congrArg Inv.inv hy
  rw [ricci_congr hh hi]
  exact h.ricci i j

def restrict (C : MetricConnection g)
    (hv : ∀ v, R < ‖v‖ → RawVacuumAt (chartMetric g) N a v) :
    ProductMetric (geometry R C) where
  norm x := N x.val
  shift _ := a
  vacuum _ v h := norm_congr (hv v h)
    ((place_near (R := R) (v := v) h).mono fun _ e => congrArg N e)
  change i j v h u := by
    obtain ⟨he,hd⟩ := atlas_change i j (show R < ‖v‖ from h.1)
    rw [he,hd]
    rfl

variable (P : Spacetime.Field g N (Punctured.shiftOf a))
  (hv : ∀ v, R < ‖v‖ → RawVacuumAt (chartMetric g) N a v)

lemma smooth_boundary : SmoothBoundary (restrict P.C hv) := by
  intro x _
  refine ⟨⟨Subtype.val,univ,mem_univ _,isOpen_univ,continuous_subtype_val.continuousOn,
    Subtype.val_injective.injOn,g,N,Punctured.shiftOf a,?_,?_⟩⟩
  · exact Eventually.of_forall fun y => ⟨P.C.smooth.contDiffAt,P.C.symm y,P.C.pos y,
      P.norm.contDiffAt,P.lapse y,P.shift.contDiffAt⟩
  refine ⟨?_,?_,fun _ _ _ => rfl,?_⟩
  · intro i y hy _
    have hh : R < ‖y‖ := hy
    refine ⟨?_,?_⟩
    · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hh)] with z hz
      change ContDiffAt ℝ ∞ (Subtype.val ∘ place R) z
      exact contDiffAt_id.congr_of_eventuallyEq (place_near hz)
    change (fderiv ℝ (Subtype.val ∘ place R) y).IsInvertible
    rw [place_derivative hh]
    exact ⟨ContinuousLinearEquiv.refl ℝ E3,rfl⟩
  · intro i y hy _
    have hh : R < ‖y‖ := hy
    change g y = pullForm g (Subtype.val ∘ place R) y
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
    rw [pullForm_apply,place_derivative hh,Function.comp_apply,place_val hh.le]
    rfl
  intro i y hy _ u
  have hh : R < ‖y‖ := hy
  change Punctured.shiftOf a y u = Punctured.shiftOf a (place R y).val
    (fderiv ℝ (Subtype.val ∘ place R) y u)
  rw [place_val hh.le,place_derivative hh]
  rfl

theorem complete_power (p : ℝ) :
    Complete ((restrict P.C hv).conformal p) ↔
      ADM.CompleteTowardInfinity (fun x => (N x)^(-p) • chartMetric g x) := by
  have he (v : E3) (h : R < ‖v‖) :
      ((restrict P.C hv).conformal p).form () v = Completeness.conformal g (logLapse N) p v := by
    change Real.exp (-p * (Real.log (N (place R v).val)/2)) ^ 2 • g v = _
    rw [place_val h.le]
    rfl
  exact (complete_iff_filled (rescaledConnection P.C (smooth_logLapse P.norm P.lapse) p) he).trans
    (exterior_rpow P.C P.norm P.lapse p)

end ClosedEnd

end StationaryEnds.Completeness.Full
