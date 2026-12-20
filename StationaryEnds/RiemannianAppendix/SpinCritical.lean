module

public import StationaryEnds.NutObstruction
public import StationaryEnds.RiemannianAppendix.PlanarPeriods
public import StationaryEnds.RiemannianAppendix.ScalarSard
public import StationaryEnds.RiemannianAppendix.LoopPeriods

/-!
# Regular circle values on compact regions

Apply scalar Sard to local lifts. Integer translations then account
for every representative, including the discontinuity of the
fractional part at the integer cut.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {S : Set E3} {f : E3 → ℝ} {D : E3 → E3 →L[ℝ] ℝ}

/-- Local representatives of a circle phase with prescribed differential. -/
def SmoothPhase (S : Set E3) (f : E3 → ℝ) (D : E3 → E3 →L[ℝ] ℝ) : Prop :=
  ∀ x ∈ S, ∃ u : E3 → ℝ, ContDiffAt ℝ ∞ u x ∧
    ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle) ∧ fderiv ℝ u y = D y

theorem SmoothPhase.continuous (hf : SmoothPhase S f D) :
    ContinuousOn (fun x => (f x : Circle)) S := by
  intro x hx
  obtain ⟨u,hu,he⟩ := hf x hx
  have hc : ContinuousAt (fun y => (u y : Circle)) x :=
    (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hu.continuousAt
  exact (hc.congr (he.mono fun _ h => h.1.symm)).continuousWithinAt

/-- Representatives of critical values, including both ends of the period. -/
def exceptional (S : Set E3) (f : E3 → ℝ) (D : E3 → E3 →L[ℝ] ℝ) : Set ℝ :=
  Icc 0 1 ∩ (fun t : ℝ => (t : Circle)) ⁻¹'
    ((fun x => (f x : Circle)) '' (S ∩ D ⁻¹' {0}))

theorem SmoothPhase.compact_exceptional (hf : SmoothPhase S f D) (hS : IsCompact S)
    (hd : ContinuousOn D S) : IsCompact (exceptional S f D) := by
  have ht : IsCompact (S ∩ D ⁻¹' {0}) :=
    hS.of_isClosed_subset
      (hd.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left
  have hi := ht.image_of_continuousOn (hf.continuous.mono inter_subset_left)
  exact isCompact_Icc.inter_right (hi.isClosed.preimage (AddCircle.continuous_mk' (1:ℝ)))

theorem SmoothPhase.null_exceptional (hf : SmoothPhase S f D) (hS : IsCompact S) :
    volume (exceptional S f D) = 0 := by
  let m := Sard.order (Module.finrank ℝ E3)
  let N (u : E3 → ℝ) :=
    {y | ContDiffAt ℝ m u y ∧ (f y : Circle) = (u y : Circle) ∧ fderiv ℝ u y = D y}
  have he (x : E3) (hx : x ∈ S) : ∃ u, N u ∈ 𝓝 x := by
    obtain ⟨u,hu,hu'⟩ := hf x hx
    exact ⟨u, ((hu.of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).and hu'⟩
  choose! u hu using he
  obtain ⟨s,_,hs⟩ := hS.elim_nhds_subcover (fun x => N (u x)) hu
  let A (i : s) := u i '' {x | x ∈ N (u i) ∧ fderiv ℝ (u i) x = 0}
  have ha (i : s) : volume (A i) = 0 := Sard.sard (fun _ hx => hx.1)
  refine measure_mono_null (t := ⋃ i : s, ⋃ k : ℤ, (fun t : ℝ => t + k) ⁻¹' A i) ?_ ?_
  · rintro t ⟨_,x,⟨hx,hd⟩,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hik,hxi⟩ := mem_iUnion.mp hi
    have heq : ((u i x - t : ℝ) : Circle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (hxi.2.1.symm.trans hx')
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp heq
    rw [zsmul_eq_mul, mul_one] at hk
    exact mem_iUnion.mpr ⟨⟨i,hik⟩,mem_iUnion.mpr ⟨k,x,⟨hxi,hxi.2.2.trans hd⟩,
      show u i x = t + (k:ℝ) by linarith⟩⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null fun k => by
      rw [measure_preimage_add_right, ha]

theorem measurable_strip {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {v : E → ℝ} (ht : IsClosed T)
    (hv : ContinuousOn (fun x => (v x : Circle)) T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasurableSet (T ∩ {x | Int.fract (v x) ∈ Ioo a b}) := by
  let V := (fun t : ℝ => (t : Circle)) '' Ioo a b
  have hV : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hi (x : E) : (v x : Circle) ∈ V ↔ Int.fract (v x) ∈ Ioo a b := by
    constructor
    · rintro ⟨t,ht',he⟩
      have h1 : t ∈ Ico 0 (0+(1:ℝ)) := ⟨ha.trans ht'.1.le, by simpa using ht'.2.trans_le hb⟩
      have h2 : Int.fract (v x) ∈ Ico 0 (0+(1:ℝ)) :=
        ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one (v x)⟩
      rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp
        (he.trans (AddCircle.coe_fract (v x)).symm)]
    · exact fun h => ⟨_,h,AddCircle.coe_fract _⟩
  have he : T ∩ {x | Int.fract (v x) ∈ Ioo a b} =
      T \ (T ∩ (fun x => (v x : Circle)) ⁻¹' Vᶜ) := by
    ext x
    simp [hi]
  rw [he]
  exact ht.measurableSet.diff (hv.preimage_isClosed_of_isClosed ht hV.isClosed_compl).measurableSet

end StationaryEnds.RiemannianAppendix.Cut.Spin
