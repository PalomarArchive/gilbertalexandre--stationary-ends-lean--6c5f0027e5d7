module

public import StationaryEnds.RiemannianAppendix.FrameMaximum
public import StationaryEnds.Completeness.CalabiSupport

/-!
# Interior estimates without an injectivity-radius assumption

A Calabi upper support replaces squared distance at the maximum of
the weighted energy. The argument applies at cut points and at the
center itself.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MeasureTheory Completeness

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f : Field} {z : State} {r c d : ℝ} {x : E3}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X}

def cut (Φ : E3 ≃ₜ X) (x : E3) (r : ℝ) (z : State) :=
  r^2 - dist (Φ z.1) (Φ x)^2

def domain (Φ : E3 ≃ₜ X) (x : E3) (r : ℝ) :=
  {y : E3 | dist (Φ y) (Φ x) ≤ r}

omit [MeasurableSpace X] in
theorem compact_domain (Φ : E3 ≃ₜ X) (x : E3) (r : ℝ) :
    IsCompact (domain Φ x r) :=
  Φ.isCompact_preimage.mpr (isCompact_closedBall _ _)

omit [MeasurableSpace X] [ProperSpace X] in
theorem continuous_cut (Φ : E3 ≃ₜ X) (x : E3) (r : ℝ) :
    Continuous (cut Φ x r) :=
  continuous_const.sub (((Φ.continuous.comp continuous_fst).dist continuous_const).pow 2)

theorem cut_maximum (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 ≤ d)
    (hn : ∀ y ∈ domain Φ x r, ∀ v, 0 ≤ C.ricci y v)
    (hf : ∀ y ∈ frames g (domain Φ x r), ContDiffAt ℝ ∞ f y)
    (hu : ∀ y ∈ frames g (domain Φ x r), 0 ≤ f y)
    (hl : ∀ y ∈ frames g (domain Φ x r), c*(f y)^2 ≤ r^2*L C f y + d)
    (hz : z ∈ frames g (domain Φ x r))
    (hm : ∀ y ∈ frames g (domain Φ x r), (cut Φ x r y)^2*f y ≤ (cut Φ x r z)^2*f z) :
    (cut Φ x r z)^2*f z ≤ r^4*calabiBound c d := by
  have hdist : dist (Φ z.1) (Φ x) ≤ r := hz.1
  rcases hdist.eq_or_lt with he|he
  · rw [cut,he,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  obtain ⟨T,ht,ht',heq,hg,hl'⟩ := calabi h ha C x z.1
    (fun y hy => hn y (hy.trans he.le))
  have hb : barrier r T z = cut Φ x r z := by
    simp [barrier,base,cut,heq,sub_eq_add_neg]
  have ht₀ : 0 ≤ T z.1 := by rw [heq]; positivity
  have ht₁ : T z.1 < r^2 := by rw [heq]; exact pow_lt_pow_left₀ he dist_nonneg (by decide)
  have hc₀ : Continuous (barrier r T) :=
    continuous_const.add (continuous_const.mul (ht.continuous.comp continuous_fst))
  have hh : 0 < barrier r T z := by unfold barrier base; linarith
  have hs : ∀ᶠ y in 𝓝 z, regular g y →
      (barrier r T y)^2*f y ≤ (barrier r T z)^2*f z := by
    rw [hb]
    filter_upwards [hc₀.continuousAt.eventually (lt_mem_nhds hh)] with y hy hy'
    have he' : barrier r T y ≤ cut Φ x r y := by
      unfold barrier base cut
      linarith [ht' y.1]
    have hv : 0 < cut Φ x r y := lt_of_lt_of_le hy he'
    have hy'' : y ∈ frames g (domain Φ x r) := by
      refine ⟨?_,hy'⟩
      change dist (Φ y.1) (Φ x) ≤ r
      unfold cut at hv
      nlinarith
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (le_of_lt hy) he' 2) (hu _ hy'')).trans (hm _ hy'')
  have hmax := barrier_maximum C (hf z hz) hz.2 (hu z hz) ht.contDiffAt ht₀ ht₁
    (by rw [hg,← heq]; linarith) hl' hs
  rw [← hb]
  exact maximum_algebra hr hc hd hh.le (by unfold barrier base; linarith) (hl z hz) hmax

theorem interior_estimate (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 ≤ d)
    (hn : ∀ y ∈ domain Φ x r, ∀ v, 0 ≤ C.ricci y v)
    (hf : ∀ y ∈ frames g (domain Φ x r), ContDiffAt ℝ ∞ f y)
    (hu : ∀ y ∈ frames g (domain Φ x r), 0 ≤ f y)
    (hl : ∀ y ∈ frames g (domain Φ x r), c*(f y)^2 ≤ r^2*L C f y + d)
    {W : Frame} (hw : OrthonormalAt (g x) W) : f (x,W) ≤ calabiBound c d := by
  have hx : (x,W) ∈ frames g (domain Φ x r) := ⟨by simp [domain,hr.le], hw⟩
  have he : ContinuousOn (fun z => (cut Φ x r z)^2*f z) (frames g (domain Φ x r)) :=
    ((continuous_cut Φ x r).pow 2).continuousOn.mul fun y hy =>
      (hf y hy).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (compact_frames C (compact_domain Φ x r)).exists_isMaxOn
    ⟨_,hx⟩ he
  have ht := (hm hx).trans (cut_maximum C h ha hr hc hd hn hf hu hl hz
    (fun _ hy => hm hy))
  apply le_of_mul_le_mul_left _ (show 0 < r^4 by positivity)
  simpa [cut,← pow_mul] using ht

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
