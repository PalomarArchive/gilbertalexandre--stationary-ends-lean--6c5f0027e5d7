module

public import StationaryEnds.RiemannianAppendix.LoopCylinder

/-!
# Joining finitely many ribbons

Subdivide the cylinder parameter into copies of the unit interval.
The gluing uses closed strips and checks the common edges. Monotone
reparametrization and additivity of total variation bound the length
of the top loop by the sum of the individual bounds.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory


namespace Cut.Cylinder

variable {P : Type*} [MetricSpace P] {k : ℕ}

def time (k j : ℕ) := (j:ℝ)/(k+1:ℝ)

theorem time_zero (k : ℕ) : time k 0 = 0 := by simp [time]
theorem time_last (k : ℕ) : time k (k+1) = 1 := by
  unfold time
  push_cast
  exact div_self (by positivity)

theorem time_mono (k : ℕ) : Monotone (time k) := by
  intro i j hij
  unfold time
  gcongr

theorem slot_zero (k j : ℕ) : slot k j 0 = time k j := by simp [slot,time]
theorem slot_one (k j : ℕ) : slot k j 1 = time k (j+1) := by simp [slot,time]

theorem slot_mono (k j : ℕ) : Monotone (slot k j) := by
  intro x y hxy
  unfold slot
  gcongr

theorem slot_image (k j : ℕ) : slot k j '' Icc 0 1 = Icc (time k j) (time k (j+1)) := by
  rw [← slot_zero,← slot_one]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨slot_mono _ _ ht.1,slot_mono _ _ ht.2⟩
  exact intermediate_value_Icc zero_le_one (by unfold slot; fun_prop)

theorem slot_cover {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    ∃ j ≤ k, ∃ a ∈ Icc (0:ℝ) 1, slot k j a = s := by
  suffices ∀ n : ℕ, s ≤ time k (n+1) → ∃ j ≤ n, ∃ a ∈ Icc (0:ℝ) 1, slot k j a = s from
    this k (by rw [time_last]; exact hs.2)
  intro n hn
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    change s ∈ slot k 0 '' Icc 0 1
    rw [slot_image,time_zero]
    exact ⟨hs.1,hn⟩
  | succ n ih =>
    by_cases h : s ≤ time k (n+1)
    · obtain ⟨j,hj,ha⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ n),ha⟩
    refine ⟨n+1,le_rfl,?_⟩
    have hit : s ∈ slot k (n+1) '' Icc 0 1 := by
      rw [slot_image]
      exact ⟨(not_le.mp h).le,hn⟩
    exact hit

/-- Pieces of a continuous cylinder before gluing. -/
structure Ribbons (P : Type*) [MetricSpace P] (k : ℕ) where
  A : ℕ → Plane → P
  cont : ∀ j ≤ k, ContinuousOn (A j) square
  seam : ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1, A j (t,1) = A (j+1) (t,0)
  last : ∀ t ∈ Icc (0:ℝ) 1, A 0 (t,0) = A k (t,1)

namespace Ribbons

variable (R : Ribbons P k)

theorem compatible {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) {a b t : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (h : slot k i a = slot k j b) : R.A i (t,a) = R.A j (t,b) := by
  have he : (i:ℝ) + a = j + b := (div_left_inj₀ (by positivity : (k:ℝ)+1 ≠ 0)).mp h
  have aux {i j : ℕ} {a b : ℝ} (hj : j ≤ k) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
      (e : (i:ℝ) + a = j + b) (hij : i < j) : R.A i (t,a) = R.A j (t,b) := by
    have hu : (j:ℝ) ≤ i + 1 := by linarith [ha.2,hb.1]
    have hu' : j ≤ i + 1 := by exact_mod_cast hu
    have j' : j = i+1 := by omega
    subst j
    push_cast at e
    rw [show a = 1 by linarith [ha.2,hb.1],show b = 0 by linarith [ha.2,hb.1]]
    exact R.seam i hj t ht
  rcases lt_trichotomy i j with e | e | e
  · exact aux hj ha hb he e
  · subst j
    rw [add_left_cancel he]
  exact (aux hi hb ha he.symm e).symm

def Fits (H : Plane → P) : Prop :=
  ∀ j ≤ k, ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, H (t,slot k j a) = R.A j (t,a)

theorem exists_fit : ∃ H, R.Fits H := by
  choose! j hj ha using fun s (hs : s ∈ Icc (0:ℝ) 1) => slot_cover hs k
  choose! u hu he using ha
  refine ⟨fun z => R.A (j z.2) (z.1,u z.2),?_⟩
  intro l hl t ht a ha
  have hs := slot_maps hl ha
  exact R.compatible (hj _ hs) hl (hu _ hs) ha ht (he _ hs)

theorem continuous {H : Plane → P} (h : R.Fits H) : ContinuousOn H square := by
  let I := Icc (0:ℝ) 1
  have hc (j : ℕ) (hj : j ≤ k) : ContinuousOn H (I ×ˢ Icc (time k j) (time k (j+1))) := by
    let u := fun s : ℝ => s * (k+1) - j
    let p := fun z : Plane => (z.1,u z.2)
    have hu (a : ℝ) : u (slot k j a) = a := by
      unfold u slot
      field_simp
      ring
    have hm : MapsTo p (I ×ˢ Icc (time k j) (time k (j+1))) square := by
      rintro ⟨t,s⟩ ⟨ht,hs⟩
      change s ∈ Icc _ _ at hs
      rw [← slot_image] at hs
      obtain ⟨a,ha,rfl⟩ := hs
      exact square_mem.mpr ⟨ht,by rw [hu]; exact ha⟩
    refine ((R.cont j hj).comp (by unfold p u; fun_prop) hm).congr ?_
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    change s ∈ Icc _ _ at hs
    rw [← slot_image] at hs
    obtain ⟨a,ha,rfl⟩ := hs
    simp only [Function.comp_apply,p,hu]
    exact h j hj t ht a ha
  have hi (j : ℕ) (hj : j ≤ k) : ContinuousOn H (I ×ˢ Icc 0 (time k (j+1))) := by
    induction j with
    | zero => simpa only [time_zero] using hc 0 (Nat.zero_le _)
    | succ j ih =>
      have ht : 0 ≤ time k (j+1) := by unfold time; positivity
      rw [← Icc_union_Icc_eq_Icc ht (time_mono k (Nat.le_succ _)), prod_union]
      exact (ih (by omega)).union_of_isClosed (hc _ hj) (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
  have hh := hi k le_rfl
  rw [time_last] at hh
  exact hh.mono (fun _ hz => square_mem.mp hz)

theorem glue : ∃ C : Cylinder P, R.Fits C.H := by
  obtain ⟨H,h⟩ := R.exists_fit
  refine ⟨⟨H,R.continuous h,fun t ht => ?_⟩,h⟩
  have he := h 0 (Nat.zero_le k) t ht 0 (left_mem_Icc.mpr zero_le_one)
  have he' := h k le_rfl t ht 1 (right_mem_Icc.mpr zero_le_one)
  rw [slot_zero,time_zero] at he
  rw [slot_one,time_last] at he'
  rw [he,he',R.last t ht]

theorem variation {C : Cylinder P} (h : R.Fits C.H)
    {L : ℕ → ℝ} (hl : ∀ j ≤ k, 0 ≤ L j)
    (hbound : ∀ j ≤ k, eVariationOn (fun t => R.A j (1,t)) (Icc 0 1) ≤ ENNReal.ofReal (L j)) :
    eVariationOn C.top (Icc 0 1) ≤ ENNReal.ofReal (∑ j ∈ Finset.range (k+1), L j) := by
  have he := eVariationOn.sum' C.top (time_mono k) (n := k+1)
  rw [time_zero,time_last] at he
  rw [← he,ENNReal.ofReal_sum_of_nonneg (fun j hj => hl j (Nat.le_of_lt_succ
    (Finset.mem_range.mp hj)))]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h₁ : EqOn (C.top ∘ slot k j) (fun t => R.A j (1,t)) (Icc 0 1) :=
    fun t ht => h _ hj' 1 (right_mem_Icc.mpr zero_le_one) t ht
  rw [← slot_image,← eVariationOn.comp_eq_of_monotoneOn _ _ ((slot_mono k j).monotoneOn _),
    eVariationOn.congr h₁]
  exact hbound _ hj'


end Ribbons

end Cut.Cylinder

end StationaryEnds.RiemannianAppendix
