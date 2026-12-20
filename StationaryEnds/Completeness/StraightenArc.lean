module

public import StationaryEnds.Completeness.CurveCoordinates

/-!
# Straightening a short unit geodesic

Choose an orthogonal reflection followed by a dilation to send the
first coordinate vector to the velocity at a chosen time. Extending
the transverse coordinates linearly then gives a nonsingular chart
from a neighborhood of the time axis.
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


open Blowdown

def clock : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)

def axis (t : ℝ) := t • axes 0

@[simp] lemma clock_axis (t : ℝ) : clock (axis t) = t := by
  simp [clock,axis,axes]

lemma smooth_axis : ContDiff ℝ ∞ axis := contDiff_id.smul contDiff_const

lemma tangent_axis (t : ℝ) : HasDerivAt axis (axes 0) t := by
  simpa [axis] using! (hasDerivAt_id' t).smul_const (axes 0)

lemma tangent_frame (v : E3) (h : v ≠ 0) :
    ∃ L : E3 ≃L[ℝ] E3, L (axes 0) = v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr h
  obtain ⟨hu,he⟩ := RadialMap.unit_vector hn
  let u := ‖v‖⁻¹ • v
  have hh : ‖axes 0‖ = ‖u‖ := by
    rw [show ‖u‖ = 1 from hu]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _
  let P := (Submodule.reflection (Submodule.span ℝ ({axes 0 - u} : Set E3))ᗮ).toContinuousLinearEquiv
  let L := (LinearEquiv.smulOfNeZero ℝ E3 ‖v‖ hn.ne').toContinuousLinearEquiv
  refine ⟨P.trans L,?_⟩
  change ‖v‖ • P (axes 0) = v
  rw [show P (axes 0) = u from Submodule.reflection_sub hh]
  exact he

lemma straighten (hq : ContDiff ℝ ∞ q) {v : E3}
    (hd : HasDerivAt q v t) (hv : v ≠ 0) :
    ∃ f : E3 → E3, LocalChart f (axis t) ∧ ∀ s, f (axis s) = q s := by
  obtain ⟨L,hL⟩ := tangent_frame v hv
  let h := fun s => q s - L (axis s)
  have hh : ContDiff ℝ ∞ h := hq.sub (L.contDiff.comp smooth_axis)
  have hh' : HasDerivAt h 0 t := by
    have he := hd.sub (L.hasFDerivAt.comp_hasDerivAt t (tangent_axis t))
    rw [show L.toContinuousLinearMap (axes 0) = v from hL,sub_self] at he
    exact he
  let f := fun z => L z + h (clock z)
  have hf : ContDiff ℝ ∞ f := L.contDiff.add (hh.comp clock.contDiff)
  refine ⟨f,⟨Eventually.of_forall fun _ => hf.contDiffAt,?_⟩,fun s => ?_⟩
  · have he : HasDerivAt h 0 (clock (axis t)) := by rwa [clock_axis]
    have hd := (L.hasFDerivAt (x := axis t)).add (he.hasFDerivAt.comp (axis t) clock.hasFDerivAt)
    have hh : HasFDerivAt f L.toContinuousLinearMap (axis t) := by
      simpa [f,Function.comp_def] using! hd
    exact ⟨L,hh.fderiv.symm⟩
  simp [f,h]

def TubeAt (A : Atlas I X) (γ : ℝ → X) (F : E3 → X) (t : ℝ) :=
  Coordinates A F (axis t) ∧ F (axis t) = γ t

def TubeNear (A : Atlas I X) (γ : ℝ → X) (T S : Set ℝ) (F : E3 → X) :=
  ∀ t ∈ S, ∀ᶠ s in 𝓝[T] t, TubeAt A γ F s

variable {γ : ℝ → X} {F H : E3 → X} {T S : Set ℝ}

lemma TubeAt.congr (h : TubeAt A γ F t) (he : H =ᶠ[𝓝 (axis t)] F) : TubeAt A γ H t :=
  ⟨h.1.congr he,he.self_of_nhds.trans h.2⟩

lemma TubeNear.at_point (h : TubeNear A γ T S F) (ht : t ∈ S) (ht' : t ∈ T) :
    TubeAt A γ F t :=
  (h t ht).self_of_nhdsWithin ht'

variable [T2Space X] [PreconnectedSpace X] {D : Core A} {p : ℝ → Point G D}

lemma UnitArc.coordinates (h : UnitArc p (Icc a b)) (hab : a < b) (ht : t ∈ Icc a b)
    (hn : p t ≠ base G D) :
    ∃ F : E3 → X, ∀ᶠ s in 𝓝[Icc a b] t, TubeAt A (fun r => (p r).val) F s := by
  obtain ⟨i,hi⟩ := A.cover _ (D.outside ((outside_iff _).mpr hn))
  obtain ⟨g,C,hc,he⟩ := G.model ((A.patch i).map_target hi)
  obtain ⟨q,u,hl,hq⟩ := h.local_line hab ht hn hi C hc he
  have hu : u t ≠ 0 := by
    intro hz
    have hh := hl.unit t
    simp [hz] at hh
  obtain ⟨f,hf,hf'⟩ := straighten hl.smooth (hl.tangent t) hu
  let F := A.patch i ∘ f
  have hh : Coordinates A F (axis t) :=
    ⟨i,f,hf,by rw [hf']; exact (hq.self_of_nhdsWithin ht).1,EventuallyEq.rfl⟩
  refine ⟨F,?_⟩
  filter_upwards [hq,mem_nhdsWithin_of_mem_nhds
    (smooth_axis.continuous.continuousAt.eventually hh.nearby)] with s hs hs'
  exact ⟨hs',by rw [show F (axis s) = A.patch i (q s) from congrArg _ (hf' _)]; exact hs.2⟩

end StationaryEnds.Completeness.Full
