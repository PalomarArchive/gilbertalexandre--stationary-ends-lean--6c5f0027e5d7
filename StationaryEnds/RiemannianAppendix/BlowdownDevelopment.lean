module

public import StationaryEnds.RiemannianAppendix.BlowdownSpherical

/-!
# Metric rigidity of the developed annulus

Write a smooth limiting metric in spherical coordinates obtained from
the radial flow and the angular exponential map. Gauss' lemma and first
variation specify the metric away from the angular cut. The preceding
rigidity results identify it everywhere, including both polar axes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def model : Set E3 := {x | ‖x‖ ∈ band}

lemma model_open : IsOpen model := band_open.preimage continuous_norm

lemma mem_model_sph {t : ℝ} (ht : t ∈ band) (θ φ : ℝ) : sph t θ φ ∈ model := by
  change ‖sph t θ φ‖ ∈ band
  rwa [norm_sph (band_pos ht)]

/-- The image of the angular tangent vector `b∂θ + c∂φ` in polar
coordinates on the Euclidean parameter domain. -/
def angular (θ φ b c t : ℝ) := b • sphT t θ φ + c • sphP t θ φ

lemma angular_scale (θ φ b c t : ℝ) : angular θ φ b c t = t • angular θ φ b c 1 := by
  ext i
  fin_cases i <;> simp [angular,sphT,sphP] <;> ring

variable {Y : Type*} [MeasurableSpace Y] {M : ErnstBand Y}

/-- Gauss' lemma in the radial and angular exponential maps and
the first variation of the transverse metric. These identities make
sense before knowing the curvature, the cut times or the metric. -/
structure Developed (M : ErnstBand Y) (L : PolarLink Y M.K) (G : E3 → Bil3) : Prop where
  continuous : ContinuousOn G model
  symm : ∀ x ∈ model, ∀ v w, G x v w = G x w v
  radial : ∀ φ ∈ Icc 0 (2*π), ∀ θ ∈ Ioo 0 (L.cut φ), ∀ t ∈ band,
    G (sph t θ φ) (sph 1 θ φ) (sph 1 θ φ) = 1 ∧
    G (sph t θ φ) (sph 1 θ φ) (sphT 1 θ φ) = 0 ∧
    G (sph t θ φ) (sph 1 θ φ) (sphP 1 θ φ) = 0
  link : ∀ φ ∈ Icc 0 (2*π), ∀ θ ∈ Ioo 0 (L.cut φ),
    G (sph 1 θ φ) (sphT 1 θ φ) (sphT 1 θ φ) = 1 ∧
    G (sph 1 θ φ) (sphT 1 θ φ) (sphP 1 θ φ) = 0 ∧
    G (sph 1 θ φ) (sphP 1 θ φ) (sphP 1 θ φ) = L.J φ θ ^ 2
  variation : ∀ φ ∈ Icc 0 (2*π), ∀ θ ∈ Ioo 0 (L.cut φ), ∀ b c : ℝ,
    (M.D (L.exp θ φ)).Variation (fun t =>
      G (sph t θ φ) (angular θ φ b c t) (angular θ φ b c t))

namespace Developed

variable {L : PolarLink Y M.K} {G : E3 → Bil3}

theorem transverse (h : Developed M L G) (hq : ∀ y, (M.D y).Quadratic)
    (hK : ∀ y, M.K y = 1) {φ θ t : ℝ} (hφ : φ ∈ Icc 0 (2*π)) (hθ : θ ∈ Ioo 0 π)
    (ht : t ∈ band) (b c : ℝ) :
    G (sph t θ φ) (angular θ φ b c 1) (angular θ φ b c 1) =
      b^2 + (c * sin θ)^2 := by
  have hθ' : θ ∈ Ioo 0 (L.cut φ) := by rwa [L.cut_eq_pi hK hφ]
  obtain ⟨hTT,hTP,hPP⟩ := h.link φ hφ θ hθ'
  have hPT := (h.symm _ (mem_model_sph band_one θ φ) _ _).trans hTP
  rw [L.sine hK hθ'.1.le hθ'.2] at hPP
  have hunit : G (sph 1 θ φ) (angular θ φ b c 1) (angular θ φ b c 1) =
      b^2 + (c * sin θ)^2 := by
    simp only [angular,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul,hTT,hTP,hPT,hPP]
    ring
  have hcone := (hq _).cone (h.variation φ hφ θ hθ' b c) ht
  rw [angular_scale θ φ b c t,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,hunit, ← mul_assoc, ← sq] at hcone
  exact mul_left_cancel₀ (pow_ne_zero 2 (band_pos ht).ne') hcone

theorem norm_identity (h : Developed M L G) (hq : ∀ y, (M.D y).Quadratic)
    (hK : ∀ y, M.K y = 1) {φ θ t : ℝ} (hφ : φ ∈ Icc 0 (2*π)) (hθ : θ ∈ Ioo 0 π)
    (ht : t ∈ band) (v : E3) : G (sph t θ φ) v v = ‖v‖ ^ 2 := by
  have hθ' : θ ∈ Ioo 0 (L.cut φ) := by rwa [L.cut_eq_pi hK hφ]
  obtain ⟨a,b,c,rfl⟩ := frame_surjective hθ φ v
  obtain ⟨hn,hT,hP⟩ := h.radial φ hφ θ hθ' t ht
  have hA : G (sph t θ φ) (sph 1 θ φ) (angular θ φ b c 1) = 0 := by
    simp [angular,hT,hP]
  have hA' := (h.symm _ (mem_model_sph ht θ φ) _ _).trans hA
  have he : frame θ φ a b c = a • sph 1 θ φ + angular θ φ b c 1 := add_assoc _ _ _
  rw [norm_frame,he]
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,hn,hA,hA',h.transverse hq hK hφ hθ ht]
  ring

theorem flat_on_model (h : Developed M L G) (hq : ∀ y, (M.D y).Quadratic)
    (hK : ∀ y, M.K y = 1) : EqOn G (fun _ => flatMetric) model := by
  intro x hx
  have hr : ‖x‖ ∈ band := hx
  obtain ⟨θ,hθ,φ,hφ,hx'⟩ := spherical_representation x (band_pos hr)
  have hnorm (v : E3) : G x v v = flatMetric v v := by
    rw [flatMetric_apply, real_inner_self_eq_norm_sq]
    have hc : Continuous (fun a : ℝ => sph ‖x‖ a φ) :=
      continuous_iff_continuousAt.mpr fun a =>
        (hasDerivAt_sph_theta (R := ‖x‖) a φ).continuousAt
    have hg := h.continuous.comp_continuous hc (fun a => mem_model_sph hr a φ)
    have he : EqOn (fun a : ℝ => G (sph ‖x‖ a φ) v v) (fun _ => ‖v‖^2) (Ioo 0 π) :=
      fun _ ha => h.norm_identity hq hK hφ ha hr v
    have hcl := he.closure ((hg.clm_apply (continuous_const (y := v))).clm_apply (continuous_const (y := v)))
      continuous_const
    rw [closure_Ioo pi_pos.ne] at hcl
    exact (congrArg (fun y => G y v v) hx').trans (hcl hθ)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hs : flatMetric w v = flatMetric v w := real_inner_comm v w
  have hz := hnorm (v+w)
  simp only [map_add,add_apply,hnorm,h.symm x hx w v,hs] at hz
  change G x v w = flatMetric v w
  linarith

/-- On any smooth pointed limit, saturation in the measured normal
directions identifies the entire developed metric with the Euclidean one. -/
theorem rigidity [TopologicalSpace Y] (h : Developed M L G)
    (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic) :
    EqOn G (fun _ => flatMetric) model ∧
    (∀ p v w, M.ricci p v w = 0) ∧ L.genus = 0 ∧ L.area = 4*π :=
  ⟨h.flat_on_model hq (he.curvature hq), he.ricci_flat hq,
    L.link_area (he.curvature hq)⟩

end Developed

end StationaryEnds.RiemannianAppendix.Blowdown
