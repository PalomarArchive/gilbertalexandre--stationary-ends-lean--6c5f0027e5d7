module

public import StationaryEnds.RiemannianAppendix.CalibrationGeodesic

/-!
# Quadratic supports on ambient geodesics

The Riemannian Hessian controls the second derivative along a unit
geodesic, including each endpoint. This gives a support estimate
at every time on the segment.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection

variable {g : E3 → Bil3} {C : MetricConnection g} {a b s t K : ℝ}
    {q v : ℝ → E3} {f : E3 → ℝ}

theorem support_line {u w z : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (w x) x)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (z x) x)
    (hK : 0 ≤ K) (hz : ∀ x ∈ Icc a b, z x ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    u t ≤ u s + w s * (t-s) + K*(t-s)^2 := by
  have hc : ContinuousOn u (Icc a b) := fun x hx => (hu _ hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn w (Icc a b) := fun x hx => (hw _ hx).continuousAt.continuousWithinAt
  have he (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      w y - w x ≤ K*(y-x) := by
    have hi := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope w z hxy (hd.mono hi)
      (fun _ h => hw _ (hi (Ioo_subset_Icc_self h)))
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp (he ▸ hz c (hi (Ioo_subset_Icc_self hc)))
  rcases lt_trichotomy s t with h|rfl|h
  · have hi := Icc_subset_Icc hs.1 ht.2
    obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope u w h (hc.mono hi)
      (fun _ h => hu _ (hi (Ioo_subset_Icc_self h)))
    have hle := he _ _ hs (hi (Ioo_subset_Icc_self hc)) hc.1
    rw [eq_div_iff (sub_pos.mpr h).ne'] at heq
    have hw : w c ≤ w s + K*(t-s) := by nlinarith [hc.2]
    linarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h.le)]
  · simp
  have hi := Icc_subset_Icc ht.1 hs.2
  obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope u w h (hc.mono hi)
    (fun _ h => hu _ (hi (Ioo_subset_Icc_self h)))
  have hle := he _ _ (hi (Ioo_subset_Icc_self hc)) hs hc.2
  rw [eq_div_iff (sub_pos.mpr h).ne'] at heq
  have hw : w s ≤ w c + K*(s-t) := by nlinarith [hc.1]
  linarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h.le)]

theorem support_arc (A : C.UnitArc a b q v)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f (q x))
    (hK : 0 ≤ K) (hz : ∀ x ∈ Icc a b, C.hessian f (q x) (v x) (v x) ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f (q t) ≤ f (q s) + fderiv ℝ f (q s) (v s) * (t-s) + K*(t-s)^2 := by
  refine support_line (u := f ∘ q) (w := fun z => fderiv ℝ f (q z) (v z))
    ?_ ?_ hK hz hs ht
  · exact fun x hx => ((hf x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (A.tangent x hx)
  intro x hx
  have hd := (((hf x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    |>.hasFDerivAt.comp_hasDerivAt x (A.tangent x hx)
  rw [C.hessian_eq (hf x hx)]
  simpa [sub_eq_add_neg] using hd.clm_apply (A.motion x hx)

theorem support_lower (A : C.UnitArc 0 b q v)
    (hf : ∀ x ∈ Icc 0 b, ContDiffAt ℝ ∞ f (q x))
    (hK : 0 ≤ K) (hz : ∀ x ∈ Icc 0 b, C.hessian f (q x) (v x) (v x) ≤ K)
    (hb : 0 < b) (ht : t ∈ Icc 0 b)
    (h₀ : 0 ≤ f (q 0)) (h₁ : 0 ≤ f (q b))
    (h : K*b^2 ≤ f (q 0) ∨ K*b^2 ≤ f (q b)) : 0 ≤ f (q t) := by
  have h₃ := support_arc A hf hK hz ht (left_mem_Icc.mpr hb.le)
  have h₄ := support_arc A hf hK hz ht (right_mem_Icc.mpr hb.le)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht.2)
  have h₆ := mul_le_mul_of_nonneg_left h₄ ht.1
  apply nonneg_of_mul_nonneg_right _ hb
  rcases h with h|h
  · have hl : K*b*t ≤ f (q 0) := le_trans (by rw [sq,← mul_assoc]; gcongr; exact ht.2) h
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),mul_nonneg h₁ ht.1]
  have hl : K*b*(b-t) ≤ f (q b) :=
    le_trans (by rw [sq,← mul_assoc]; gcongr; linarith [ht.1]) h
  linarith [mul_le_mul_of_nonneg_left hl ht.1,mul_nonneg h₀ (sub_nonneg.mpr ht.2)]

open Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}

theorem unit_path (h : Physical μ Φ g) (A : C.UnitArc a b q v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    dist (Φ (q t)) (Φ (q s)) ≤ t-s := by
  have hi := Icc_subset_Icc hs.1 ht.2
  have B : C.UnitArc s t q v :=
    ⟨⟨fun _ h => A.tangent _ (hi h),fun _ h => A.motion _ (hi h)⟩,
      fun _ h => A.unit _ (hi h)⟩
  have he := varied_energy h hst B.admissible B.admissible 0
  rw [B.kinetic_zero hst,zero_smul,zero_smul,add_zero,add_zero,add_halves] at he
  exact he

theorem unit_variation (h : Physical μ Φ g) (A : C.UnitArc 0 b q v) (hb : 0 ≤ b) :
    ContinuousOn (fun t => Φ (q (t*b))) (Icc (0:ℝ) 1) ∧
      eVariationOn (fun t => Φ (q (t*b))) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal b := by
  have hm : MapsTo (fun t => t*b) (Icc (0:ℝ) 1) (Icc 0 b) :=
    fun _ ht => ⟨mul_nonneg ht.1 hb,mul_le_of_le_one_left hb ht.2⟩
  have hq : ContinuousOn q (Icc 0 b) := fun t ht =>
    (A.tangent _ ht).continuousAt.continuousWithinAt
  refine ⟨Φ.continuous.comp_continuousOn (hq.comp (by fun_prop) hm),?_⟩
  simpa using variation_bound (p := fun t => Φ (q (t*b))) (u := fun t => t*b)
    (fun _ hs _ ht hst => unit_path h A (hm hs) (hm ht) (mul_le_mul_of_nonneg_right hst hb))

end StationaryEnds.RiemannianAppendix.Cut.Calibration
