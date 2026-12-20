module

public import StationaryEnds.RiemannianAppendix.BlowdownPotential

/-!
# The local energy estimate before passing to a limit

Test in the full physical end and compare the resulting integral with
the volume of any compact region where the lapse stays within a factor
two of its value at the center. This avoids a choice of target gauges
or compactness assumptions on the normalized potentials.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Evolutions MetricConnection Completion.Coupled.Ernst

variable {g : E3 → Bil3} (C : MetricConnection g)
    {v w f : E3 → ℝ} {a b c : ℝ} {A K : Set E3}

lemma weight_lower {t : ℝ} (ha : 0 < a) (hl : a/2 ≤ t) (hu : t ≤ 2*a) :
    1/18 ≤ a * t / (a+t)^2 := by
  have ht : 0 < t := (half_pos ha).trans_le hl
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_le_sq₀ (add_pos ha ht).le (show 0 ≤ 3*a by positivity) |>.mpr
    (show a+t ≤ 3*a by linarith)]

def charge (g : E3 → Bil3) (c : ℝ) (A : Set E3) :=
  A.indicator (fun x => c * density (g x))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

lemma charge_volume (h : Physical μ Φ g) (hc : IsCompact A) (c : ℝ) :
    Integrable (charge g c A) ∧ (∫ x, charge g c A x) = c * μ.real (Φ '' A) := by
  have hc' : Continuous (fun x => c * density (g x)) :=
    continuous_const.mul (density_continuous.comp h.smooth.continuous)
  refine ⟨(hc'.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet,?_⟩
  rw [charge,integral_indicator hc.measurableSet,integral_const_mul,h.vol _ hc]

lemma charge_lower (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hn : 0 ≤ f) (hs : tsupport f ⊆ K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y)
    (hr : ∀ x ∈ K, C.ricci x (C.gradient f x) ≤ b^2)
    (hA : A ⊆ K) (he : ∀ x ∈ A, f x = 1 ∧ a/2 ≤ v x ∧ v x ≤ 2*a ∧
      c ≤ C.ernstEnergy v w x) (x : E3) :
    charge g (c/18) A x - charge g b K x ≤
      density (g x) * metricDiv C (tested C a v f) x := by
  have hd := FullFlow.density_pos C x
  by_cases hx : x ∈ K
  · have hl := mul_le_mul_of_nonneg_left
      (test_lower C ha hb (h x hx) hf (hn x) (hr x hx)) hd.le
    refine le_trans ?_ hl
    rw [charge,charge,indicator_of_mem hx]
    by_cases hz : x ∈ A
    · obtain ⟨h₀,h₁,h₂,h₃⟩ := he x hz
      rw [indicator_of_mem hz,h₀,one_mul]
      have ht := mul_le_mul_of_nonneg_right (weight_lower ha h₁ h₂)
        (C.ernstEnergy_nonneg v w x)
      have hh : c/18 ≤ a * v x / (a+v x)^2 * C.ernstEnergy v w x := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hh hd.le]
    rw [indicator_of_notMem hz]
    have hn' := hn x
    have he' := C.ernstEnergy_nonneg v w x
    have hv := (h _ hx).self_of_nhds.lapse
    rw [zero_sub,mul_sub,mul_comm b]
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (mul_nonneg hd.le (mul_nonneg hn' (mul_nonneg
      (div_nonneg (mul_nonneg ha.le hv.le) (sq_nonneg _)) he')))
  rw [charge,charge,indicator_of_notMem hx,indicator_of_notMem (mt (@hA x) hx),
    tested_zero C (mt (@hs x) hx),mul_zero,sub_zero]

theorem physical_energy (hp : Physical μ Φ g) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hn : 0 ≤ f) (hs : tsupport f ⊆ K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y)
    (hr : ∀ x ∈ K, C.ricci x (C.gradient f x) ≤ b^2)
    (hk : IsCompact K) (hc : IsCompact A)
    (hA : A ⊆ K) (he : ∀ x ∈ A, f x = 1 ∧ a/2 ≤ v x ∧ v x ≤ 2*a ∧
      c ≤ C.ernstEnergy v w x) :
    c/18 * μ.real (Φ '' A) ≤ b * μ.real (Φ '' K) := by
  have hf' : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) hs
  have hv := tested_smooth C ha hf (fun x hx => (h _ (hs hx)).self_of_nhds)
  obtain ⟨hi,hz⟩ := divergence_zero C hv (tested_compact C v a hf')
  obtain ⟨h₁,h₁'⟩ := charge_volume hp hc (c/18)
  obtain ⟨h₂,h₂'⟩ := charge_volume hp hk b
  have hh := integral_mono (h₁.sub h₂) hi (charge_lower C ha hb hf hn hs h hr hA he)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub h₁ h₂,h₁',h₂',hz] at hh
  exact sub_nonpos.mp hh

theorem scaled_energy (hp : Physical μ Φ g) (ha : 0 < a) (hb : 0 ≤ b)
    {S : ℝ} (hS : 0 < S)
    (hf : ContDiff ℝ ∞ f) (hn : 0 ≤ f) (hs : tsupport f ⊆ K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y)
    (hr : ∀ x ∈ K, S^4 * C.ricci x (C.gradient f x) ≤ b^2)
    (hk : IsCompact K) (hc : IsCompact A)
    (hA : A ⊆ K) (he : ∀ x ∈ A, f x = 1 ∧ a/2 ≤ v x ∧ v x ≤ 2*a ∧
      c ≤ S^2 * C.ernstEnergy v w x) :
    c/18 * (μ.real (Φ '' A) / S^3) ≤ b * (μ.real (Φ '' K) / S^3) := by
  have hr' (x) (hx : x ∈ K) : C.ricci x (C.gradient f x) ≤ (b/S^2)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    rw [← pow_mul,mul_comm]
    exact hr x hx
  have hh := physical_energy C (c := c/S^2) hp ha (by positivity) hf hn hs h hr' hk hc hA
    (fun x hx => ⟨(he _ hx).1,(he _ hx).2.1,(he _ hx).2.2.1,
      (div_le_iff₀' (by positivity)).mpr (he _ hx).2.2.2⟩)
  field_simp at hh ⊢
  exact hh

end StationaryEnds.RiemannianAppendix.Blowdown
