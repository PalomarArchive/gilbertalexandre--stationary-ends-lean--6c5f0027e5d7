module

public import StationaryEnds.RiemannianAppendix.MinimizingReach

/-!
# Smooth minimizing segments in physical coordinates

The parameter interval has length one. The ambient distance of
the endpoints therefore equals the constant speed, including the
degenerate case of identical endpoints.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {x y : X}

structure Segment (Φ : E3 ≃ₜ X) (g : E3 → Bil3) (x y : X) where
  γ : ℝ → E3
  smooth : ContDiff ℝ ∞ γ
  start : Φ (γ 0) = x
  finish : Φ (γ 1) = y
  speed : ∀ t, normAt g (γ t,deriv γ t) = dist x y
  lip : ∀ s t, dist (Φ (γ s)) (Φ (γ t)) ≤ dist x y * |s-t|

namespace Segment

variable (p : Segment Φ g x y)

theorem near {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (Φ (p.γ t)) x ≤ dist x y := by
  have h := p.lip t 0
  rw [p.start,sub_zero,abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_of_le_one_right dist_nonneg ht.2)

theorem cont : Continuous (Φ ∘ p.γ) := Φ.continuous.comp p.smooth.continuous

variable [MeasurableSpace X] {μ : Measure X}

theorem of_exp (h : Physical μ Φ g) (A : C.Exponential Φ x) (ha : A.Reaches) (y : X) :
    Nonempty (Segment Φ g x y) := by
  obtain ⟨v,hv,hd⟩ := ha y
  rw [dist_comm] at hd
  refine ⟨⟨A.ray v,A.smooth.comp (contDiff_id.smul contDiff_const),?_,?_,?_,?_⟩⟩
  · simp [Exponential.ray,A.base]
  · simp [Exponential.ray,hv]
  · intro t
    rw [normAt,(A.tangent v t).deriv,A.speed,Real.sqrt_sq (norm_nonneg _),hd]
  intro s t
  wlog hst : t ≤ s generalizing s t
  · rw [dist_comm,abs_sub_comm]
    exact this _ _ (le_of_not_ge hst)
  have he := h.segment_length hst (A.geodesic v t s).admissible
  simp only [A.speed,Real.sqrt_sq (norm_nonneg _),intervalIntegral.integral_const,smul_eq_mul] at he
  rw [hd,abs_of_nonneg (sub_nonneg.mpr hst),mul_comm]
  exact he

theorem exists_of_length [ProperSpace X] (C : MetricConnection g)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (x y : X) : Nonempty (Segment Φ g x y) := by
  obtain ⟨A⟩ := Exponential.nonempty h C x
  exact of_exp h A (A.reaches h ha) y

omit [MeasurableSpace X] in
theorem crosses (p : Segment Φ g x y) {S : Set X} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ t ∈ Icc (0:ℝ) 1, Φ (p.γ t) ∈ frontier S := by
  have hc := isPreconnected_Icc.image (s := Icc (0:ℝ) 1) _ p.cont.continuousOn
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := isPreconnected_closed_iff.mp hc
    (closure S) (closure Sᶜ) isClosed_closure isClosed_closure
    (fun z _ => by
      by_cases hz : z ∈ S
      · exact Or.inl (subset_closure hz)
      exact Or.inr (subset_closure (show z ∈ Sᶜ from hz)))
    ⟨x,⟨0,left_mem_Icc.mpr zero_le_one,p.start⟩,subset_closure hx⟩
    ⟨y,⟨1,right_mem_Icc.mpr zero_le_one,p.finish⟩,subset_closure (show y ∈ Sᶜ from hy)⟩
  exact ⟨t,ht,by rw [frontier_eq_closure_inter_closure]; exact he⟩

theorem barrier {f : ℝ → ℝ} (hc : Continuous f) {b M : ℝ} (hm : 0 ≤ M)
    (h0 : |f 0| + M < b)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, |f s| ≤ b → DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ M) :
    ∀ t ∈ Icc (0:ℝ) 1, |f t| < b := by
  intro t ht
  by_contra! hn
  let S := {s : ℝ | |f s| = b}
  have hk : IsCompact (Icc (0:ℝ) 1 ∩ S) :=
    isCompact_Icc.inter_right (isClosed_eq hc.abs continuous_const)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1 hc.abs.continuousOn
    (show b ∈ Icc |f 0| |f t| from ⟨by linarith,hn⟩)
  obtain ⟨u,⟨hu,hue⟩,hu'⟩ := hk.exists_isLeast ⟨s,⟨hs.1,hs.2.trans ht.2⟩,he⟩
  have h (v : ℝ) (hv : v ∈ Icc 0 u) : DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ M := by
    refine hd _ ⟨hv.1,hv.2.trans hu.2⟩ ?_
    by_contra! he'
    obtain ⟨r,hr,hre⟩ := intermediate_value_Icc hv.1 hc.abs.continuousOn
      (show b ∈ Icc |f 0| |f v| from ⟨by linarith,he'.le⟩)
    have hur := hu' (show r ∈ Icc (0:ℝ) 1 ∩ S from ⟨⟨hr.1,hr.2.trans (hv.2.trans hu.2)⟩,hre⟩)
    exact he'.ne' ((congrArg (fun r => |f r|) (le_antisymm hr.2 (hv.2.trans hur))).symm.trans hre)
  have hb := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (h v hv).1) (fun v hv => (h v hv).2) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hu.1] at hb
  have he' : |f u| = b := hue
  linarith [abs_sub_abs_le_abs_sub (f u) (f 0),mul_le_of_le_one_right hm hu.2]

end Segment

end Cut

end StationaryEnds.RiemannianAppendix
