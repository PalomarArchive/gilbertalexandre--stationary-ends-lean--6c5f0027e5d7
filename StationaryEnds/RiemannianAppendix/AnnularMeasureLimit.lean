module

public import StationaryEnds.RiemannianAppendix.AnnularLimits

/-!
# Euclidean normalized volumes on the closed model annulus
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {e : ℕ → ShellChart}

omit [MeasurableSpace X] in
theorem SmoothAnnularLimit.density (h : SmoothAnnularLimit Φ o g S e)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ z ∈ standardAnnulus,
    |Blowdown.density (scaledPullback g (S j) (e j).F z) - 1| < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (density_continuous.continuousAt (x := flatMetric)) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.derivatives 0) δ hδ] with n hn z hz
  have hh := hn z hz
  rw [dist_zero_left,norm_iteratedFDeriv_zero,Pi.sub_apply,← dist_eq_norm] at hh
  have ht := hd hh
  rwa [density_flat,Real.dist_eq] at ht

theorem SmoothAnnularLimit.volume (h : SmoothAnnularLimit Φ o g S e)
    (hS : ∀ j, 0 < S j) (hg : Physical μ Φ g) {K : Set E3} (hk : IsCompact K)
    (hK : K ⊆ standardAnnulus) :
    Tendsto (fun j => μ.real ((Φ ∘ (e j).F) '' K) / S j^3) atTop
      (𝓝 (MeasureTheory.volume.real K)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (MeasureTheory.volume.real K + 1)
  have hm : 0 ≤ MeasureTheory.volume.real K := measureReal_nonneg
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * MeasureTheory.volume.real K < ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [h.density hδ] with j hj
  let f (z : E3) := Blowdown.density (scaledPullback g (S j) (e j).F z)
  have hs := hK.trans (h.smooth j).domain
  have hfc : ContinuousOn f K := density_continuous.comp_continuousOn
    (fun z hz => (smooth_pullback hg.smooth
      ((h.smooth j).forward _ (hs hz))).continuousAt.continuousWithinAt)
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun x => f x - 1) (μ := MeasureTheory.volume) (C := δ) hk.measure_lt_top
    (fun x hx => by rw [Real.norm_eq_abs]; exact (hj _ (hK hx)).le)
  rw [integral_sub (hfc.integrableOn_compact hk) (continuousOn_const.integrableOn_compact hk),
    setIntegral_const,smul_eq_mul,mul_one,Real.norm_eq_abs] at hb
  rw [hg.volume_pull (hS j) (e j).F (h.smooth j).forward hs hk,
    integral_const_mul,mul_div_cancel_left₀ _ (pow_pos (hS j) 3).ne',Real.dist_eq]
  exact hb.trans_lt he

end Blowdown

end StationaryEnds.RiemannianAppendix
