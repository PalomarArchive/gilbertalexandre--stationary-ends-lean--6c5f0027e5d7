module

public import StationaryEnds.RiemannianAppendix.FrameDifference
public import StationaryEnds.RiemannianAppendix.SurfaceFrameCurvature

/-!
# Pointwise transgression of Gaussian curvature

Subtract the two tangent connection forms in orthonormal frames
related by the positive isometry. Their curl is the difference
of the Gaussian curvature densities, in Euclidean area units.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection Blowdown

namespace Cut.Surface

variable {x : E3} {S : Set E3} {N : E3 → E3} {Q : Frame}

theorem flat_deriv_pair {A : E3 → E3} (ha : ContDiffAt ℝ ∞ A x)
    (hn : ContDiffAt ℝ ∞ N x) (he : ∀ᶠ y in 𝓝 x, ⟪N y,A y⟫ = 0) (v : E3) :
    flatMetric (N x) (Round.flatConn.covD A x v) = -⟪A x,fderiv ℝ N x v⟫ := by
  have hh := perpendicular_pair Round.flatConn (ha.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) (c := 0)
    (he.mono fun y h => by change ⟪A y,N y⟫ = 0; rw [real_inner_comm,h]) v
  have hd : Round.flatConn.covD N x v = fderiv ℝ N x v := by simp [covD,Round.flatConn]
  rw [hd] at hh
  exact hh

theorem Embedded.flat_curvature (B : Embedded S N) (hx : x ∈ S)
    (hq : ContDiffAt ℝ ∞ Q x) (hr : ∀ᶠ y in 𝓝 x, Reference (N y) (Q y)) :
    curl N (connection Round.flatConn Q) x = gauss N x := by
  have h := hr.self_of_nhds
  have ha : ∀ᶠ y in 𝓝 x, ⟪N y,first Q y⟫ = 0 := hr.mono fun _ hy => hy.first
  have hb : ∀ᶠ y in 𝓝 x, ⟪N y,second Q y⟫ = 0 := hr.mono fun _ hy => hy.second
  have haa : ContDiffAt ℝ ∞ (first Q) x := hq.fst
  have hbb : ContDiffAt ℝ ∞ (second Q) x := hq.snd
  have hm : flatMetric (N x) (N x) = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by rw [h.unit,one_pow])
  have he := frame_curvature Round.flatConn hq (hr.mono fun _ hy => hy.toOrtho)
    (n := N x) (show 0 < flatMetric (N x) (N x) by rw [hm]; exact zero_lt_one)
    ((real_inner_comm _ _).trans h.second)
    (fun z hz => ⟨_,_,h.expand hz⟩) (Q x).1 (Q x).2
  rw [curl_tangent _ h.unit h.first h.second,h.oriented,one_mul,
    Round.curvature_zero,map_zero,zero_apply,zero_add,hm,div_one,
    flat_deriv_pair hbb (B.smooth hx) hb,flat_deriv_pair haa (B.smooth hx) ha,
    flat_deriv_pair hbb (B.smooth hx) hb,flat_deriv_pair haa (B.smooth hx) ha] at he
  have hh := B.normal_jacobian hx h.first h.second
  rw [h.oriented,one_mul,← inner_cross,← h.cross_eq,cross_dot] at hh
  rw [he,← hh]
  dsimp only [first,second]
  ring


variable {g : E3 → Bil3} (C : MetricConnection g) {f : E3 → ℝ}

theorem lifted_curvature (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (hq : ContDiffAt ℝ ∞ Q x) (hr : ∀ᶠ y in 𝓝 x, Reference (normal f y) (Q y)) :
    curl (normal f) (connection C (lift g Q)) x =
      areaRatio (g x) (Q x) * C.levelCurvature f x := by
  have h := hr.self_of_nhds
  have hh : ∀ᶠ y in 𝓝 x, 0 < C.gradientSq f y :=
    (C.gradientSq_smooth hf).continuousAt (lt_mem_nhds hp)
  have hd {y u : E3} (hy : 0 < C.gradientSq f y) (hu : ⟪normal f y,u⟫ = 0) :
      fderiv ℝ f y u = 0 := by
    have hn : fderiv ℝ f y ≠ 0 := by
      intro h'
      have := C.normalized_speed hy
      rw [h'] at this
      exact zero_ne_one this
    rw [normal_dot] at hu
    exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))
  have ha : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (first (lift g Q) y) = 0 :=
    (hh.and hr).mono fun y hy => hd hy.1 (hy.2.polar_tangent (g y)).1
  have hb : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (second (lift g Q) y) = 0 :=
    (hh.and hr).mono fun y hy => hd hy.1 (hy.2.polar_tangent (g y)).2

  have h₁ : ⟪normal f x,first (lift g Q) x⟫ = 0 := (h.polar_tangent _).1
  have h₂ : ⟪normal f x,second (lift g Q) x⟫ = 0 := (h.polar_tangent _).2
  have h₃ : areaRatio (g x) (Q x) *
      triple (normal f x) (first (lift g Q) x) (second (lift g Q) x) = 1 :=
    h.polar_area C x
  have ht : triple (normal f x) (first (lift g Q) x) (second (lift g Q) x) ≠ 0 := by
    intro h'
    rw [h',mul_zero] at h₃
    exact zero_ne_one h₃
  have hz (z : E3) (h' : fderiv ℝ f x z = 0) :
      ∃ a b : ℝ, z = a • first (lift g Q) x + b • second (lift g Q) x :=
    tangent_expansion h.unit h₁ h₂ (by rw [normal_dot,h',mul_zero]) ht
  have he := adapted_curvature C (Q := lift g Q) (polar_smooth C h hq)
    (hr.mono fun y hy => hy.polar_ortho C y) hf hp ha hb hz
  rw [curl_tangent _ h.unit h₁ h₂] at he
  rw [← he,← mul_assoc,h₃,one_mul]


theorem curl_difference (hq : ContDiffAt ℝ ∞ Q x) (hr : Reference (N x) (Q x)) :
    curl N (difference C Q) x =
      curl N (connection C (lift g Q)) x - curl N (connection Round.flatConn Q) x := by
  have h₁ := (form_smooth C (Q := lift g Q) (polar_smooth C hr hq)).differentiableAt (by simp)
  have h₂ := (form_smooth Round.flatConn hq).differentiableAt (by simp)
  simp only [curl,difference,fderiv_sub h₁ h₂,sub_apply]
  ring

def density (G : Bil3) (N : E3 → E3) (x : E3) :=
  areaRatio G (reference N (seed (N x)) x)

theorem Embedded.transgression_formula (B : Embedded S (normal f)) (hx : x ∈ S)
    (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (normal f) y ∧ ‖normal f y‖ = 1) :
    curl (normal f) (transgression C (normal f)) x + gauss (normal f) x =
      density (g x) (normal f) x * C.levelCurvature f x := by
  let Q := reference (normal f) (seed (normal f x))
  have hr := reference_near hn (seed_ne (normal f) x)
  have hh : ∀ᶠ y in 𝓝 x, Reference (normal f y) (Q y) := hr.mono fun _ h => h.2

  have hq : ContDiffAt ℝ ∞ Q x := hr.self_of_nhds.1
  have hd : curl (normal f) (transgression C (normal f)) x =
      curl (normal f) (difference C Q) x := by
    rw [curl,curl,(transgression_local C hn (seed_ne (normal f) x)).fderiv_eq]
  rw [hd,curl_difference C hq hh.self_of_nhds,lifted_curvature C hf hp hq hh,
    B.flat_curvature hx hq hh,sub_add_cancel]
  rfl

end Cut.Surface

end StationaryEnds.RiemannianAppendix
