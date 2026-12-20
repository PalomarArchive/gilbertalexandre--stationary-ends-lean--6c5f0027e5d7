module

public import StationaryEnds.RiemannianAppendix.DegreeProjection
public import StationaryEnds.RiemannianAppendix.DegreeRegular

/-!
# Regular poles for signed Euclidean chains
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

theorem CapChart.mono {Y E : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [NormedAddCommGroup E] [MeasureSpace E] {μ : Measure Y} {z J : Y → ℝ} {F : Y → E}
    {T S : Set Y} {p : Y} (h : CapChart T μ z J F p) (ht : T ⊆ S) :
    CapChart S μ z J F p := by
  obtain ⟨ho,V,hV,hVT,hi,he⟩ := h
  exact ⟨ho,V,hV,hVT.trans ht,hi,he⟩

theorem add_weight {Y : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {z J : Y → ℝ} {S : Set Y} (hS : IsCompact S) (hz : ContinuousOn z S)
    (hJ : ContinuousOn J S) :
    AddWeight (fun H => ∫ y in S, H (z y) * J y ∂μ) := by
  intro a c
  have hi : IntegrableOn (fun y => weight a (z y) * J y) S μ :=
    ((continuous_weight a).comp_continuousOn hz |>.mul hJ).integrableOn_compact hS
  simp only [add_mul,one_mul,mul_assoc]
  rw [integral_add (hJ.integrableOn_compact hS) (hi.const_mul _),integral_const_mul]

theorem chartJac2_cont {U : E2 → E3} {x : E2}
    (h : ContDiffAt ℝ 1 U x) : ContinuousAt (chartJac2 U) x := by
  have hc := h.continuousAt
  have hd := h.continuousAt_fderiv one_ne_zero
  unfold chartJac2 triple
  fun_prop

theorem chartJac3_cont {U : E3 → Quat} {x : E3}
    (h : ContDiffAt ℝ 1 U x) : ContinuousAt (chartJac3 U) x := by
  have hc := h.continuousAt
  have hd := h.continuousAt_fderiv one_ne_zero
  unfold chartJac3 jac3 triple
  fun_prop

theorem proj2_regular {d : E3} (hd : ‖d‖ = 1) (hd' : 0 < d 2)
    {U : E2 → E3} {x : E2} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1) (hx : height2 d (U x) = 1)
    (hr : (fderiv ℝ (planeL ∘ U) x).det ≠ 0) :
    (fderiv ℝ (proj2 d ∘ U) x).det ≠ 0 := by
  rw [← proj2_det hd hd' hU h,hx,one_mul]
  rw [← plane_det hU h] at hr
  exact right_ne_zero_of_mul hr

theorem proj3_regular {d : Quat} (hd : unit d) (hd' : 0 < d.1)
    {U : E3 → Quat} {x : E3} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, unit (U y)) (hx : height3 d (U x) = 1)
    (hr : (fderiv ℝ (Prod.snd ∘ U) x).det ≠ 0) :
    (fderiv ℝ (proj3 d ∘ U) x).det ≠ 0 := by
  rw [← proj3_det hd hd' hU h,hx,one_mul]
  rw [← snd_det hU h] at hr
  exact right_ne_zero_of_mul hr

theorem proj2_mass {S : Set E2} {U : E2 → E3} (hS : IsCompact S)
    (hf : volume (frontier S) = 0)
    (hU : ∀ x ∈ S, ContDiffAt ℝ 1 U x ∧ ‖U x‖ = 1) :
    ∀ᵐ v : E2, ∀ d : E3, ‖d‖ = 1 → 0 < d 2 → plane d = v → ∃ m : ℤ,
      ∀ᶠ a : ℝ in 𝓝[<] 1, (∫ y in S, weight a (height2 d (U y)) * chartJac2 U y) =
        (m:ℝ) * moment E2 (√(1-a^2)) := by
  have hc (x : E2) (hx : x ∈ S) : DifferentiableAt ℝ (planeL ∘ U) x :=
    planeL.differentiableAt.comp x ((hU x hx).1.differentiableAt one_ne_zero)
  filter_upwards [regular_interior_ae hc hf] with v hv d hd hd' hv'
  have hz : ContinuousOn (height2 d ∘ U) S :=
    continuous_const.inner (𝕜 := ℝ) continuous_id |>.comp_continuousOn
      (fun x hx => (hU x hx).1.continuousAt.continuousWithinAt)
  have hnorm (x : E2) (hx : x ∈ S) :
      ((height2 d ∘ U) x)^2 + ‖(proj2 d ∘ U) x‖^2 = 1 := by
    rw [Function.comp_apply,Function.comp_apply,proj2_norm hd hd',(hU x hx).2,one_pow]
  apply cap_count hS hz (fun x hx => (chartJac2_cont (hU x hx).1).continuousWithinAt) hnorm
  intro p hp h
  change height2 d (U p) = 1 at h
  have he := pole2_eq hd (hU p hp).2 h
  obtain ⟨hi,hr⟩ := hv p hp (by rw [Function.comp_apply,planeL_apply,he,hv'])
  have hu : ∀ x ∈ interior S, ∀ᶠ y in 𝓝 x, ‖U y‖ = 1 := fun x hx =>
    Eventually.mono (mem_interior_iff_mem_nhds.mp hx) (fun y hy => (hU y hy).2)
  have h₀ : (proj2 d ∘ U) p = 0 := by
    have hn := hnorm p hp
    rw [Function.comp_apply,h] at hn
    exact norm_eq_zero.mp (by nlinarith)
  exact (cap_of_det (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hi)) h₀
    ((proj2 d).contDiff.contDiffAt.comp p (hU p hp).1)
    (proj2_regular hd hd' ((hU p hp).1.differentiableAt one_ne_zero)
      (hu _ (mem_interior_iff_mem_nhds.mpr hi)) h hr)
    (y := height2 d ∘ U) (D := chartJac2 U) (fun x hx =>
      proj2_det hd hd' ((hU x (interior_subset hx)).1.differentiableAt one_ne_zero)
        (hu x hx))).mono interior_subset

theorem proj3_mass {S : Set E3} {U : E3 → Quat} (hS : IsCompact S)
    (hf : volume (frontier S) = 0)
    (hU : ∀ x ∈ S, ContDiffAt ℝ 1 U x ∧ unit (U x)) :
    ∀ᵐ v : E3, ∀ d : Quat, unit d → 0 < d.1 → d.2 = v → ∃ m : ℤ,
      ∀ᶠ a : ℝ in 𝓝[<] 1, (∫ y in S, weight a (height3 d (U y)) * chartJac3 U y) =
        (m:ℝ) * moment E3 (√(1-a^2)) := by
  have hc (x : E3) (hx : x ∈ S) : DifferentiableAt ℝ (Prod.snd ∘ U) x :=
    ((hU x hx).1.differentiableAt one_ne_zero).snd
  filter_upwards [regular_interior_ae hc hf] with v hv d hd hd' hv'
  have hz : ContinuousOn (height3 d ∘ U) S := (height3L d).continuous.comp_continuousOn
    (fun x hx => (hU x hx).1.continuousAt.continuousWithinAt)
  have hnorm (x : E3) (hx : x ∈ S) :
      ((height3 d ∘ U) x)^2 + ‖(proj3 d ∘ U) x‖^2 = 1 := by
    rw [Function.comp_apply,Function.comp_apply,proj3_norm hd hd']
    exact (hU x hx).2
  apply cap_count hS hz (fun x hx => (chartJac3_cont (hU x hx).1).continuousWithinAt) hnorm
  intro p hp h
  change height3 d (U p) = 1 at h
  have he := pole3_eq hd (hU p hp).2 h
  obtain ⟨hi,hr⟩ := hv p hp (by rw [Function.comp_apply,he,hv'])
  have hu : ∀ x ∈ interior S, ∀ᶠ y in 𝓝 x, unit (U y) := fun x hx =>
    Eventually.mono (mem_interior_iff_mem_nhds.mp hx) (fun y hy => (hU y hy).2)
  have h₀ : (proj3 d ∘ U) p = 0 := by
    have hn := hnorm p hp
    rw [Function.comp_apply,h] at hn
    exact norm_eq_zero.mp (by nlinarith)
  exact (cap_of_det (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hi)) h₀
    ((proj3 d).contDiff.contDiffAt.comp p (hU p hp).1)
    (proj3_regular hd hd' ((hU p hp).1.differentiableAt one_ne_zero)
      (hu _ (mem_interior_iff_mem_nhds.mpr hi)) h hr)
    (y := height3 d ∘ U) (D := chartJac3 U) (fun x hx =>
      proj3_det hd hd' ((hU x (interior_subset hx)).1.differentiableAt one_ne_zero)
        (hu x hx))).mono interior_subset

end StationaryEnds.RiemannianAppendix.Cut.Degree
