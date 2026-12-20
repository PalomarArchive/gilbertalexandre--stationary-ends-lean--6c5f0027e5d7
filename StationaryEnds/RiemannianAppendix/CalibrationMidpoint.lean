module

public import StationaryEnds.RiemannianAppendix.CalibrationTaylor
public import StationaryEnds.RiemannianAppendix.CalibrationHeights

/-!
# Midpoint inequality at a reflecting boundary

A high endpoint forces the ambient chord to stay on the allowed
side of the boundary. For such a triple the two half chords form a
minimizing join with no corner. If both endpoints are low, the
midpoint bound follows from the sign of the height alone.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection Blowdown

variable {P X : Type*} [MetricSpace X] [MetricSpace P] {g : E3 → Bil3}
    {Φ : E3 ≃ₜ X} {C : MetricConnection g} {B : Domain P X}
    {x : P} {T K : ℝ} {f : X → ℝ}

structure Height (B : Domain P X) (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (f : X → ℝ) (x : P) (T K : ℝ) : Prop where
  nonneg : 0 ≤ K
  sides : ∀ y, dist (B.i x) y ≤ 3*T → (y ∈ range B.i ↔ 0 ≤ f y)
  smooth : ∀ z, dist (B.i x) (Φ z) ≤ 3*T → ContDiffAt ℝ ∞ (f ∘ Φ) z
  hessian : ∀ z, dist (B.i x) (Φ z) ≤ 3*T → ∀ v, g z v v = 1 →
    C.hessian (f ∘ Φ) z v v ≤ K

namespace Height

variable [MeasurableSpace X] [ProperSpace X] {μ : Measure X}
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (H : Height B C Φ f x T K)
include h ha H

theorem ambient {y z : P} (hy : dist x y ≤ T) (hz : dist x z ≤ T)
    (hhigh : K * dist y z ^ 2 ≤ f (B.i y) ∨ K * dist y z ^ 2 ≤ f (B.i z)) :
    dist (B.i y) (B.i z) = dist y z := by
  by_cases he : y = z
  · simp [he]
  let L := dist (B.i y) (B.i z)
  have hp : 0 < L := dist_pos.mpr (B.left.injective.ne he)
  have hd : L ≤ dist y z := B.inclusion _ _
  have hu : L ≤ 2*T := by linarith [dist_triangle_left y z x]
  obtain ⟨q,v,A,h₀,h₁⟩ := chord h ha C hp (show dist (B.i z) (B.i y) = L-0 by
    rw [dist_comm,sub_zero])
  have hm (t : ℝ) (ht : t ∈ Icc 0 L) : dist (B.i x) (Φ (q t)) ≤ 3*T := by
    have hv := unit_path h A (left_mem_Icc.mpr hp.le) ht ht.1
    rw [h₀,dist_comm,sub_zero] at hv
    linarith [dist_triangle (B.i x) (B.i y) (Φ (q t)),B.inclusion x y,ht.2]
  have hl (t : ℝ) (ht : t ∈ Icc 0 L) : Φ (q t) ∈ range B.i := by
    rw [H.sides _ (hm t ht)]
    apply support_lower (f := f ∘ Φ) A (fun _ hs => H.smooth _ (hm _ hs)) H.nonneg
      (fun _ hs => H.hessian _ (hm _ hs) _ (A.unit _ hs)) hp ht
    · exact (H.sides _ (hm _ (left_mem_Icc.mpr hp.le))).mp ⟨_,h₀.symm⟩
    · exact (H.sides _ (hm _ (right_mem_Icc.mpr hp.le))).mp ⟨_,h₁.symm⟩
    have hle : K * L^2 ≤ K * dist y z ^ 2 := by have := H.nonneg; gcongr
    simp only [Function.comp_apply,h₀,h₁]
    exact hhigh.imp hle.trans hle.trans
  obtain ⟨hc,hv⟩ := unit_variation h A hp.le
  have hj := B.paths _ hc (fun t ht =>
    hl _ ⟨mul_nonneg ht.1 hp.le,mul_le_of_le_one_left hp.le ht.2⟩)
  have hh := (eVariationOn.edist_le _ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).trans (hj.trans hv)
  rw [Function.comp_apply,zero_mul,h₀,B.left y,Function.comp_apply,one_mul,h₁,B.left z,
    edist_dist] at hh
  exact le_antisymm hd ((ENNReal.ofReal_le_ofReal_iff hp.le).mp hh)

theorem midpoint : MidHeight (f ∘ B.i) x T (8*K) := by
  intro a b c ha' hb' hc' d hd hab hbc hac
  simp only [Function.comp_apply]
  have hk := H.nonneg
  have hl : 0 ≤ f (B.i b) := (H.sides _ (show dist (B.i x) (B.i b) ≤ 3*T by
    linarith [B.inclusion x b,dist_nonneg (x := x) (y := b)])).mp (mem_range_self b)
  by_cases hhigh : K * dist a c^2 ≤ f (B.i a) ∨ K * dist a c^2 ≤ f (B.i c)
  · have he := (ambient h ha H ha' hc' hhigh).trans hac
    have h₀ : dist (B.i b) (B.i a) = d := by
      rw [dist_comm]
      linarith [dist_triangle (B.i a) (B.i b) (B.i c), B.inclusion a b,B.inclusion b c]
    have h₁ : dist (B.i c) (B.i b) = 2*d-d := by
      rw [dist_comm]
      linarith [dist_triangle (B.i a) (B.i b) (B.i c), B.inclusion a b,B.inclusion b c]
    obtain ⟨q,v,A,hq,hq'⟩ := chord h ha C hd (show dist (B.i b) (B.i a) = d-0 by rw [h₀,sub_zero])
    obtain ⟨p,u,D,hp,hp'⟩ := chord h ha C (show d < 2*d by linarith) h₁
    have hj : C.MinimizingJoin Φ 0 d (2*d) q v p u :=
      ⟨A,D,⟨hd,by linarith⟩,Φ.injective (hq'.trans hp.symm),
        by rw [hq,hp',dist_comm,he,sub_zero]⟩
    have hd' : d ≤ T := by linarith [dist_triangle_left a c x]
    have hm (t : ℝ) (ht : t ∈ Icc 0 d) : dist (B.i x) (Φ (q t)) ≤ 3*T := by
      have hv := unit_path h A (left_mem_Icc.mpr hd.le) ht ht.1
      rw [hq,dist_comm,sub_zero] at hv
      linarith [dist_triangle (B.i x) (B.i a) (Φ (q t)),B.inclusion x a,ht.2]
    have hn (t : ℝ) (ht : t ∈ Icc d (2*d)) : dist (B.i x) (Φ (p t)) ≤ 3*T := by
      have hv := unit_path h D (left_mem_Icc.mpr hj.inner.2.le) ht ht.1
      rw [hp,dist_comm] at hv
      linarith [dist_triangle (B.i x) (B.i b) (Φ (p t)),B.inclusion x b,ht.2]
    have h₃ := support_arc (f := f ∘ Φ) A (fun _ hs => H.smooth _ (hm _ hs))
      hk (fun _ hs => H.hessian _ (hm _ hs) _ (A.unit _ hs))
      (right_mem_Icc.mpr hd.le) (left_mem_Icc.mpr hd.le)
    have h₄ := support_arc (f := f ∘ Φ) D (fun _ hs => H.smooth _ (hn _ hs))
      hk (fun _ hs => H.hessian _ (hn _ hs) _ (D.unit _ hs))
      (left_mem_Icc.mpr hj.inner.2.le) (right_mem_Icc.mpr hj.inner.2.le)
    simp only [Function.comp_apply,hq,hq',hp,hp'] at h₃ h₄
    rw [hj.join,hj.no_corner h] at h₃
    linarith [mul_nonneg hk (sq_nonneg d)]
  rw [hac] at hhigh
  push Not at hhigh
  linarith

end Height

end StationaryEnds.RiemannianAppendix.Cut.Calibration
