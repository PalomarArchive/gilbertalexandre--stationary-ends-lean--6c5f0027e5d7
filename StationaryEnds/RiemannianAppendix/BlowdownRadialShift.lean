module

public import StationaryEnds.RiemannianAppendix.BlowdownShape

/-!
# The same angular disk seen at shifted radii

Transverse lines on the physical cylinder agree in neighboring radial
charts. Their derivatives give exact compatibility of the limit metrics
on the common angular directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Chart

variable {X Y : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {t d : ℝ} {y : Y}

lemma parallel_lines {e : Plane → Y} {a : E3} (ha : dual 0 a = 0)
    (t d s : ℝ) :
    normalMap t e (d • base 0 + s • a) = normalMap (t * (1+d)) e (s • a) := by
  rw [dual_zero] at ha
  simp [normalMap,ha]

lemma parallel_deriv {e : Plane → Y} {a : E3} (ha : dual 0 a = 0)
    {V : ℝ × Y → E3} (h₁ : DifferentiableAt ℝ (V ∘ normalMap t e) (d • base 0))
    (h₂ : DifferentiableAt ℝ (V ∘ normalMap (t * (1+d)) e) 0) :
    fderiv ℝ (V ∘ normalMap t e) (d • base 0) a =
      fderiv ℝ (V ∘ normalMap (t * (1+d)) e) 0 a := by
  apply (along_at h₁ a).unique
  exact (along_at h₂ a).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp only [zero_add,Function.comp_apply,parallel_lines ha])

namespace Column

variable [MetricSpace Y] (A : Column Φ o g S U y)

lemma shift {a b : E3} (ha : dual 0 a = 0) (hb : dual 0 b = 0)
    (ht : t ∈ band) (h : t * (1+d) ∈ band)
    (hd : d • base 0 ∈ (A.slice t ht).param.K) :
    A.H t (d • base 0) a b = A.H (t*(1+d)) 0 a b := by
  let P := (A.slice t ht).param
  let P' := (A.slice _ h).param
  have hu := mem_of_mem_nhds P'.center
  have hc : Continuous (fun B : Bil3 => B a b) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp (P.metric.tendsto_at hd))
    ((hc.tendsto _).comp (P'.metric.tendsto_at hu)) ?_
  filter_upwards [P.maps,P'.maps] with n hn hn'
  have h₁ := (hn _ hd).differentiableAt (by simp)
  have h₂ := (hn' _ hu).differentiableAt (by simp)
  have he : normalMap t A.e (d • base 0) = normalMap (t*(1+d)) A.e 0 := by simp [normalMap]
  simp only [Function.comp_apply,scaledPullback_apply,parallel_deriv ha h₁ h₂,
    parallel_deriv hb h₁ h₂,he]

lemma radial_domain (ht : t ∈ band) :
    ∀ᶠ d in 𝓝 (0:ℝ), t * (1+d) ∈ band ∧ d • base 0 ∈ (A.slice t ht).param.K := by
  have h₁ : Continuous (fun d : ℝ => t * (1+d)) := by fun_prop
  have h₂ : Continuous (fun d : ℝ => d • base 0) := by fun_prop
  exact ((h₁.tendsto 0).eventually (band_open.mem_nhds (by simpa using ht))).and
    ((h₂.tendsto 0).eventually (show ∀ᶠ u in 𝓝 ((0:ℝ) • base 0),
      u ∈ (A.slice t ht).param.K by rw [zero_smul]; exact (A.slice t ht).param.center))

def Saturated : Prop := ∀ t ∈ band, density (A.H t 0) = t^3

lemma minor_shift (C : MetricConnection g) (hs : A.Saturated) (ht : t ∈ band) :
    ∀ᶠ d in 𝓝 (0:ℝ), minor (A.H t (d • base 0)) = (t * (1+d))^4 := by
  filter_upwards [A.radial_domain ht] with d hd
  have h₁ : dual 0 (base 1) = 0 := by simp
  have h₂ : dual 0 (base 2) = 0 := by simp
  rw [← (A.slice _ hd.1).angular_det C (band_pos hd.1) (hs _ hd.1),minor,minor,
    A.shift h₁ h₁ ht hd.1 hd.2,A.shift h₂ h₂ ht hd.1 hd.2,A.shift h₁ h₂ ht hd.1 hd.2]

lemma mean (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (hs : A.Saturated) (ht : t ∈ band) :
    ∀ᶠ d in 𝓝 (0:ℝ), P (A.H t) (d • base 0) 1 1 + P (A.H t) (d • base 0) 2 2 =
      2 / (1+d) := by
  have hh : Tendsto (fun d : ℝ => d • base 0) (𝓝 (0:ℝ)) (𝓝 (0:E3)) := by
    have hc : Continuous (fun d : ℝ => d • base 0) := by fun_prop
    simpa only [zero_smul] using hc.tendsto 0
  have h₀ : ∀ᶠ d in 𝓝 (0:ℝ), 0 < 1+d := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with d hd
    linarith
  filter_upwards [hh.eventually ((A.slice _ ht).radial C (band_pos ht) hS),
    (A.minor_shift C hs ht).eventually_nhds,h₀] with d hd hh' hp
  have h₁ := hd.minor_deriv
  have h₂ := ((((hasDerivAt_id' (0:ℝ)).const_add d).const_add 1).const_mul t).pow 4
  have h₃ : Tendsto (fun s : ℝ => d + s) (𝓝 0) (𝓝 d) := by
    have hc : Continuous (fun s : ℝ => d+s) := by fun_prop
    simpa only [add_zero] using hc.tendsto 0
  have he := h₁.unique (h₂.congr_of_eventuallyEq ((h₃.eventually hh').mono
    fun s h => by simpa only [add_smul,Pi.pow_apply] using h))
  rw [hh'.self_of_nhds] at he
  have htp := band_pos ht
  norm_num at he
  field_simp at he ⊢
  linarith

end Column

end StationaryEnds.RiemannianAppendix.Blowdown
