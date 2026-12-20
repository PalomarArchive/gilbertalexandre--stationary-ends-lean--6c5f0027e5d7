module

public import StationaryEnds.RiemannianAppendix.LoopArclength

/-!
# Transport of periods along a cylinder

Lift the circle-valued map over the parameter square. A free homotopy
has equal increments along its two edges. On the iterated base each
of the first `k` subintervals contributes one copy of the original
winding and the closing chord contributes zero.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory


namespace Cut

variable {P : Type*} [MetricSpace P]

theorem square_mem {s t : ℝ} : (s,t) ∈ square ↔ s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 :=
  ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

theorem square_lift {g : Plane → Circle} (hg : ContinuousOn g square) :
    ∃ F : Plane → ℝ, Continuous F ∧ ∀ z ∈ square, (F z : Circle) = g z := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  let r := fun z : Plane => ((p z.1 : ℝ),(p z.2 : ℝ))
  have hp : Continuous p := continuous_projIcc
  have hr : Continuous r := by unfold r; fun_prop
  have hm : ∀ z, r z ∈ square := fun z => square_mem.mpr ⟨(p z.1).property,(p z.2).property⟩
  let f : C(Plane,Circle) := ⟨_,hg.comp_continuous hr hm⟩
  obtain ⟨e,he⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F,⟨-,h⟩,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f 0 e he
  refine ⟨F,F.continuous,?_⟩
  rintro ⟨s,t⟩ hz
  obtain ⟨hs,ht⟩ := square_mem.mp hz
  have hx : r (s,t) = (s,t) := by
    simp only [r,p,projIcc_of_mem _ hs,projIcc_of_mem _ ht]
  exact (congrFun h (s,t)).trans (congrArg g hx)

/-- A continuous free homotopy of closed paths. -/
structure Cylinder (P : Type*) [MetricSpace P] where
  H : Plane → P
  cont : ContinuousOn H square
  closed : ∀ t ∈ Icc (0:ℝ) 1, H (t,0) = H (t,1)

namespace Cylinder

variable (C : Cylinder P)

def bottom (t : ℝ) := C.H (0,t)
def top (t : ℝ) := C.H (1,t)

theorem top_cont : ContinuousOn C.top (Icc 0 1) :=
  C.cont.comp (show ContinuousOn (fun s : ℝ => ((1:ℝ),s)) (Icc 0 1) by fun_prop)
    (fun _ hs => square_mem.mpr ⟨right_mem_Icc.mpr zero_le_one,hs⟩)

theorem balanced (f : C(P,Circle)) :
    ∃ u v, Lift C.bottom f u 0 1 ∧ Lift C.top f v 0 1 ∧ u 1 - u 0 = v 1 - v 0 := by
  obtain ⟨F,hF,he⟩ := square_lift (f.continuous.comp_continuousOn C.cont)
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hs : Lift (fun t => C.H (t,0)) f (fun t => F (t,0)) 0 1 :=
    ⟨(show Continuous (fun t => F (t,0)) by fun_prop).continuousOn,
      fun _ ht => he _ (square_mem.mpr ⟨ht,h₀⟩)⟩
  have ht : Lift (fun t => C.H (t,0)) f (fun t => F (t,1)) 0 1 :=
    ⟨(show Continuous (fun t => F (t,1)) by fun_prop).continuousOn,
      fun t h => (he _ (square_mem.mpr ⟨h,h₁⟩)).trans (congrArg f (C.closed t h).symm)⟩
  refine ⟨fun t => F (0,t),fun t => F (1,t),⟨(show Continuous (fun t => F (0,t)) by
    fun_prop).continuousOn,fun _ h => he _ (square_mem.mpr ⟨h₀,h⟩)⟩,
    ⟨(show Continuous (fun t => F (1,t)) by fun_prop).continuousOn,
      fun _ h => he _ (square_mem.mpr ⟨h₁,h⟩)⟩,?_⟩
  linarith [hs.diff_eq ht zero_le_one]

theorem winding_same {γ β : RectLoop P} (hγ : EqOn C.bottom γ.path (Icc 0 1))
    (hβ : EqOn C.top β.path (Icc 0 1)) (f : C(P,Circle)) : winding f β = winding f γ := by
  obtain ⟨u,v,hu,hv,he⟩ := C.balanced f
  have ha : Lift γ.path f u 0 1 :=
    ⟨hu.cont,fun t ht => (hu.coe _ ht).trans (congrArg f (hγ ht))⟩
  have hb : Lift β.path f v 0 1 :=
    ⟨hv.cont,fun t ht => (hv.coe _ ht).trans (congrArg f (hβ ht))⟩
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ hb,winding_eq _ _ ha,he]

def slot (k j : ℕ) (t : ℝ) := (j+t)/(k+1:ℝ)

theorem slot_maps {k j : ℕ} (hj : j ≤ k) : MapsTo (slot k j) (Icc 0 1) (Icc 0 1) := by
  rintro t ⟨ht,ht'⟩
  unfold slot
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact add_le_add (by exact_mod_cast hj) ht'

/-- `k` copies of the loop and an extra subinterval spent closing the
tangent vector over its basepoint. -/
structure Iterates (γ : RectLoop P) (k : ℕ) : Prop where
  copies : ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1, C.bottom (slot k j t) = γ.path t
  chord : ∀ t ∈ Icc (0:ℝ) 1, C.bottom (slot k k t) = γ.path 0

variable {C} {γ : RectLoop P} {k : ℕ}

theorem Iterates.bottom_increment (h : C.Iterates γ k) {f : C(P,Circle)}
    {u : ℝ → ℝ} (hu : Lift C.bottom f u 0 1) :
    u 1 - u 0 = (k:ℝ) * winding f γ := by
  obtain ⟨v,hv⟩ := Lift.exists_lift γ.continuous f.continuous
  let a := fun j => u (slot k j 0)
  have he (j : ℕ) (hj : j < k) : a (j+1) - a j = (winding f γ : ℝ) := by
    have h₁ : Lift γ.path f (u ∘ slot k j) 0 1 :=
      ⟨hu.cont.comp (by unfold slot; fun_prop) (slot_maps hj.le),
        fun t ht => (hu.coe _ (slot_maps hj.le ht)).trans (congrArg f (h.copies j hj t ht))⟩
    rw [winding_eq _ _ hv,← h₁.diff_eq hv zero_le_one]
    simp [a,slot]
  have h₁ := Finset.sum_range_sub a k
  have h₂ := Finset.sum_congr (rfl : Finset.range k = Finset.range k) (fun j hj => he j (Finset.mem_range.mp hj))
  have h₃ : Lift (fun _ => γ.path 0) f (u ∘ slot k k) 0 1 :=
    ⟨hu.cont.comp (by unfold slot; fun_prop) (slot_maps le_rfl),
      fun t ht => (hu.coe _ (slot_maps le_rfl ht)).trans (congrArg f (h.chord t ht))⟩
  have h₄ : Lift (fun _ => γ.path 0) f (fun _ => v 0) 0 1 :=
    ⟨continuousOn_const,fun _ _ => hv.coe _ (left_mem_Icc.mpr zero_le_one)⟩
  have h₅ := h₃.diff_eq h₄ zero_le_one
  have h₆ : u 1 = a k := by
    have h₇ : slot k k 1 = 1 := div_self (by positivity)
    simp only [Function.comp_apply,h₇,sub_self,sub_eq_zero] at h₅
    exact h₅
  rw [h₁,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₂
  simpa [h₆,show a 0 = u 0 by simp [a,slot]] using h₂

theorem Iterates.top_winding (h : C.Iterates γ k) {β : RectLoop P}
    (he : β.path = C.top) (f : C(P,Circle)) : winding f β = (k:ℤ) * winding f γ := by
  obtain ⟨u,v,hu,hv,he'⟩ := C.balanced f
  rw [← he] at hv
  apply Int.cast_injective (α := ℝ)
  rw [winding_eq _ _ hv,← he',h.bottom_increment hu,Int.cast_mul,Int.cast_natCast]

end Cylinder

end Cut

end StationaryEnds.RiemannianAppendix
