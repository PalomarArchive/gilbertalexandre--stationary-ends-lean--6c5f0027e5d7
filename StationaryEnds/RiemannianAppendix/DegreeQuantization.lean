module

public import StationaryEnds.RiemannianAppendix.DegreeEuclidean

/-!
# Quantization on closed signed chains
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

/-- A regular direction in the upper hemisphere can be chosen with
arbitrary projected coordinate in a set of full measure. -/
theorem upper_pole {P : E2 → Prop} (h : ∀ᵐ v : E2, P v) :
    ∃ d : E3, ‖d‖ = 1 ∧ 0 < d 2 ∧ P (plane d) := by
  obtain ⟨v,hv,hp⟩ := point_of_ae h
  have h' : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  refine ⟨join2 v (√(1-‖v‖^2)),?_,Real.sqrt_pos.mpr h',?_⟩
  · have he := join_norm v (√(1-‖v‖^2))
    rw [Real.sq_sqrt h'.le] at he
    nlinarith [norm_nonneg (join2 v (√(1-‖v‖^2)))]
  · rwa [plane_join]

theorem upper_quaternion {P : E3 → Prop} (h : ∀ᵐ v : E3, P v) :
    ∃ d : Quat, unit d ∧ 0 < d.1 ∧ P d.2 := by
  obtain ⟨v,hv,hp⟩ := point_of_ae h
  have h' : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  refine ⟨(√(1-‖v‖^2),v),?_,Real.sqrt_pos.mpr h',hp⟩
  simp [unit,Real.sq_sqrt h'.le]

theorem choose_cap {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝[<] (1:ℝ), P a) :
    ∃ a, 0 < a ∧ a < 1 ∧ P a := by
  apply Eventually.exists (f := 𝓝[<] (1:ℝ))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin,h] with a ha ha' he using ⟨ha,ha',he⟩

theorem degree2 {S : Set E2} {U : E2 → E3} (hS : IsCompact S)
    (hf : volume (frontier S) = 0)
    (hU : ∀ x ∈ S, ContDiffAt ℝ 1 U x ∧ ‖U x‖ = 1)
    (hs : ∀ d : E3, ‖d‖ = 1 → ∀ b : ℝ → ℝ, ContDiff ℝ 1 b →
      (∫ x in S, multiplier 2 b (height2 d (U x)) * chartJac2 U x) = 0) :
    ∃ m : ℤ, (∫ x in S, chartJac2 U x) = (m:ℝ) * (4 * π) := by
  obtain ⟨d,hd,hd',h⟩ := upper_pole (proj2_mass hS hf hU)
  obtain ⟨m,hm⟩ := h d hd hd' rfl
  obtain ⟨a,ha,ha',he⟩ := choose_cap hm
  have hz : ContinuousOn (height2 d ∘ U) S :=
    (innerSL ℝ d).continuous.comp_continuousOn
      (fun x hx => (hU x hx).1.continuousAt.continuousWithinAt)
  have hi := add_weight (μ := volume) hS hz
    (fun x hx => (chartJac2_cont (hU x hx).1).continuousWithinAt)
  exact ⟨m,by simpa using quantized_two hi (hs d hd) ha ha' he⟩

/-- The signs can be arbitrary integer multiplicities. Boundary
cancellation enters only in the scalar Stokes identity. -/
theorem degree3 {ι : Type} [Fintype ι] {S : ι → Set E3} {U : ι → E3 → Quat}
    (sign : ι → ℤ) (hS : ∀ i, IsCompact (S i))
    (hf : ∀ i, volume (frontier (S i)) = 0)
    (hU : ∀ i, ∀ x ∈ S i, ContDiffAt ℝ 1 (U i) x ∧ unit (U i x))
    (hs : ∀ d : Quat, unit d → ∀ b : ℝ → ℝ, ContDiff ℝ 1 b →
      (∑ i : ι, (sign i : ℝ) *
        ∫ x in S i, multiplier 3 b (height3 d (U i x)) * chartJac3 (U i) x) = 0) :
    ∃ m : ℤ, (∑ i : ι, (sign i : ℝ) * ∫ x in S i, chartJac3 (U i) x) =
      (m:ℝ) * (2 * π^2) := by
  obtain ⟨d,hd,hd',h⟩ := upper_quaternion
    (eventually_all.mpr fun i => proj3_mass (hS i) (hf i) (hU i))
  choose m hm using fun i => h i d hd hd' rfl
  have hcap := eventually_all.mpr hm
  obtain ⟨a,ha,ha',he⟩ := choose_cap hcap
  let I (i : ι) (B : ℝ → ℝ) := ∫ x in S i, B (height3 d (U i x)) * chartJac3 (U i) x
  let A (B : ℝ → ℝ) := ∑ i : ι, (sign i : ℝ) * I i B
  have hi (i : ι) : AddWeight (I i) := by
    have hz : ContinuousOn (height3 d ∘ U i) (S i) :=
      (height3L d).continuous.comp_continuousOn
        (fun x hx => (hU i x hx).1.continuousAt.continuousWithinAt)
    exact add_weight (hS i) hz (fun x hx => (chartJac3_cont (hU i x hx).1).continuousWithinAt)
  have hA : AddWeight A := by
    intro e c
    unfold A
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hi i e c]
    ring
  let M := ∑ i : ι, sign i * m i
  have hM : A (weight a) = (M:ℝ) * moment E3 (√(1-a^2)) := by
    unfold A M
    rw [Int.cast_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold I
    rw [he,Int.cast_mul,mul_assoc]
  exact ⟨M,by simpa [A,I] using quantized_three hA (hs d hd) ha ha' hM⟩

end StationaryEnds.RiemannianAppendix.Cut.Degree
