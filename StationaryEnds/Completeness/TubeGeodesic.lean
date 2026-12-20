module

public import StationaryEnds.Completeness.CoordinateIsometry

/-!
# The axis as a minimizing geodesic

The time axis is a genuine smooth unit geodesic of the pullback.
Every curve remaining inside the coordinate region costs at least
the projected distance between its endpoints.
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

open Geometry

variable [T2Space X] [PreconnectedSpace X] {D : Core A} {p : ℝ → Point G D}

structure Tube (F : E3 → X) (C : MetricConnection g) (p : ℝ → Point G D) (a b : ℝ) : Prop where
  increasing : a < b
  arc : UnitArc p (Icc a b)
  interior : ∀ t ∈ Icc a b, p t ≠ base G D
  agreement : ∀ t ∈ Icc a b, Matches G F g (axis t)
  central : ∀ t ∈ Icc a b, F (axis t) = (p t).val
  coercive : Coercive g

namespace Tube

lemma away (h : Tube F C p a b) (ht : t ∈ Icc a b) : F (axis t) ∉ D.carrier := by
  rw [h.central _ ht]
  exact (outside_iff _).mpr (h.interior _ ht)

lemma distance (h : Tube F C p a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    G.distance D (F (axis s)) (F (axis t)) = |s-t| := by
  rw [h.central _ hs,h.central _ ht]
  exact h.arc _ hs _ ht

lemma straight (h : Tube F C p a b) {r : ℝ} (hr : r ∈ Icc a b) :
    ∃ s t, s < t ∧ r ∈ Icc s t ∧ ∃ q u, Line C q u ∧ EqOn q axis (Icc s t) := by
  obtain ⟨V,hV,hv⟩ := (h.agreement r hr).local_distance C (h.away hr)
  obtain ⟨s,t,hst,hn,hs⟩ := subinterval h.increasing hr
    (mem_nhdsWithin_of_mem_nhds (show axis ⁻¹' V ∈ 𝓝 r from smooth_axis.continuous.continuousAt hV))
  refine ⟨s,t,hst,mem_of_mem_nhdsWithin hr hn,model_line C h.coercive hst ?_⟩
  intro x hx y hy
  exact (hv _ (hs hx).1 _ (hs hy).1).symm.trans (h.distance (hs hx).2 (hs hy).2)

lemma geodesic (h : Tube F C p a b) : C.UnitArc a b axis (fun _ => axes 0) := by
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      (-(C.Γ (axis r) (axes 0) (axes 0))) = 0 ∧ g (axis r) (axes 0) (axes 0) = 1 := by
    obtain ⟨s,t,hst,hr',q,u,hl,he⟩ := h.straight hr
    have hu : EqOn u (fun _ => axes 0) (Icc s t) := by
      intro x hx
      have hv : HasDerivWithinAt axis (u x) (Icc s t) x :=
        (hl.tangent x).hasDerivWithinAt.congr (fun _ h => (he h).symm) (he hx).symm
      have hd := uniqueDiffOn_Icc hst x hx
      exact (hv.derivWithin hd).symm.trans ((tangent_axis x).hasDerivWithinAt.derivWithin hd)
    have hw : HasDerivWithinAt (fun _ => axes 0) (-(C.Γ (q r) (u r) (u r))) (Icc s t) r :=
      (hl.motion r).hasDerivWithinAt.congr (fun _ h => (hu h).symm) (hu hr').symm
    have hd := uniqueDiffOn_Icc hst r hr'
    have hm := (hw.derivWithin hd).symm.trans
      ((hasDerivAt_const r (axes 0)).hasDerivWithinAt.derivWithin hd)
    have hn := hl.unit r
    rw [he hr',hu hr'] at hm hn
    exact ⟨hm,hn⟩
  refine ⟨⟨fun t _ => tangent_axis t,fun t ht => ?_⟩,fun t ht => (hd t ht).2⟩
  rw [(hd t ht).1]
  exact hasDerivAt_const _ _

end Tube

def regularRegion (G : Riemannian A) (D : Core A) (F : E3 → X) (g : E3 → Bil3) :=
  {v | Matches G F g v ∧ F v ∉ D.carrier}

omit [PreconnectedSpace X] in
lemma open_region (G : Riemannian A) (D : Core A) (F : E3 → X) (g : E3 → Bil3) :
    IsOpen (regularRegion G D F g) := by
  refine isOpen_iff_mem_nhds.mpr fun _ h => ?_
  exact inter_mem h.1.nearby (h.1.chart.continuous (D.compact.isClosed.isOpen_compl.mem_nhds h.2))

lemma dominates_path (C : MetricConnection g) (hab : a ≤ b) (hq : IndexForm.Admissible a b q u)
    (hm : MapsTo q (Icc a b) (regularRegion G D F g)) :
    G.distance D (F (q b)) (F (q a)) ≤ ∫ t in a..b, speed g q u t := by
  have hr (s t : ℝ) (hs : a ≤ s) (ht : t ≤ b) : IndexForm.Admissible s t q u :=
    let h := Icc_subset_Icc hs ht
    ⟨fun _ hx => hq.1 _ (h hx),hq.2.mono h⟩
  refine on_segment (P := fun s t => G.distance D (F (q t)) (F (q s)) ≤
    ∫ r in s..t, speed g q u r) hab ?_ ?_ ?_
  · simp
  · intro s t hs hst ht h₁ h₂
    have hl := speed_integrable C.smooth.continuous hs (hr _ _ le_rfl (hst.trans ht))
    have hv := speed_integrable C.smooth.continuous hst (hr _ _ hs ht)
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hv,add_comm]
    exact (G.triangle D _ _ _).trans (add_le_add h₂ h₁)
  intro r hr'
  obtain ⟨V,hV,hv⟩ := (hm hr').1.local_distance C (hm hr').2
  refine ⟨q ⁻¹' V,mem_nhdsWithin_of_mem_nhds ((hq.1 _ hr').continuousAt hV),?_⟩
  intro s t hs hst ht hu
  rw [hv _ (hu (right_mem_Icc.mpr hst)) _ (hu (left_mem_Icc.mpr hst))]
  exact (physical C).segment_length hst (hr _ _ hs ht)

end StationaryEnds.Completeness.Full
