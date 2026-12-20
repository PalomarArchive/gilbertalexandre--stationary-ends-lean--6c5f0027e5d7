module

public import StationaryEnds.RiemannianAppendix.SurfaceHodge
public import StationaryEnds.RiemannianAppendix.TotalCurvature

/-!
# A global representative of the rotated differential

Changing the tangent frame by a rotation preserves the one-form.
Evaluating its curl in the positive metric frame produces the
Laplacian with the induced density.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection

namespace Cut.Surface

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {x : E3} {f u : E3 → ℝ} {N : E3 → E3} {Q P : Frame}

def rotated (g : E3 → Bil3) (u : E3 → ℝ) (Q : Frame) :=
  star g u (first (lift g Q)) (second (lift g Q))

def globalStar (g : E3 → Bil3) (N : E3 → E3) (u : E3 → ℝ) : Stokes.Form E3 :=
  fun x => rotated g u (reference N (seed (N x))) x

include C

theorem rotated_eq (u : E3 → ℝ)
    (hq : Reference (N x) (Q x)) (hp : Reference (N x) (P x)) :
    rotated g u P x = rotated g u Q x := by
  let c := ⟪(Q x).1,(P x).1⟫
  let s := ⟪(Q x).2,(P x).1⟫
  have he : c^2+s^2 = 1 ∧ P x = turn (Q x) c s := hq.switch hp
  have hl : lift g P x = turn (lift g Q x) c s := by
    unfold lift
    rw [he.2,polar_turn C x _ he.1]


  ext v
  rw [rotated,rotated,star_apply,star_apply]
  simp only [first,second,hl,turn,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  linear_combination (fderiv ℝ u x (lift g Q x).1 * g x (lift g Q x).2 v -
    fderiv ℝ u x (lift g Q x).2 * g x (lift g Q x).1 v) * he.1

variable (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y ∧ ‖N y‖ = 1) {c : E3}

include hn

theorem globalStar_local (u : E3 → ℝ) (hc : project N x c ≠ 0) :
    globalStar g N u =ᶠ[𝓝 x] rotated g u (reference N c) := by
  filter_upwards [hn,reference_near hn hc] with y hy hr
  exact rotated_eq C u hr.2 (reference_basis hy.2 (seed_ne _ _))

theorem density_local (hc : project N x c ≠ 0) :
    (fun y => density (g y) N y) =ᶠ[𝓝 x] fun y => areaRatio (g y) (reference N c y) := by
  filter_upwards [hn,reference_near hn hc] with y hy hr
  obtain ⟨he,hq⟩ := hr.2.switch (reference_basis hy.2 (seed_ne _ _))
  change areaRatio (g y) (reference N (seed (N y)) y) = _
  rw [hq,ratio_turn C y _ he]


theorem density_smooth : ContDiffAt ℝ ∞ (fun y => density (g y) N y) x ∧ 0 < density (g x) N x := by
  let Q := reference N (seed (N x))
  have hq : ContDiffAt ℝ ∞ Q x ∧ Reference (N x) (Q x) :=
    (reference_near hn (seed_ne N x)).self_of_nhds
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ (density_local C hn (seed_ne N x)),
    hq.2.area_pos C x⟩
  have ha := (C.smooth.contDiffAt.clm_apply hq.1.fst).clm_apply hq.1.fst
  have hb := (C.smooth.contDiffAt.clm_apply hq.1.snd).clm_apply hq.1.snd
  have hc := (C.smooth.contDiffAt.clm_apply hq.1.fst).clm_apply hq.1.snd
  exact ((ha.mul hb).sub (hc.pow 2)).sqrt (hq.2.det_pos C x).ne'

theorem globalStar_smooth (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (globalStar g N u) x := by
  have hq := (reference_near hn (seed_ne N x)).self_of_nhds
  have hl := polar_smooth C hq.2 hq.1
  exact (star_smooth C hu hl.fst hl.snd).congr_of_eventuallyEq (globalStar_local C hn u (seed_ne _ _))


omit hn in
theorem normal_kernel {v : E3} (h : 0 < C.gradientSq f x)
    (ht : ⟪normal f x,v⟫ = 0) : fderiv ℝ f x v = 0 := by
  have hf : fderiv ℝ f x ≠ 0 := by
    intro h'
    have hh := C.normalized_speed h
    rw [h'] at hh
    exact zero_ne_one hh
  rw [normal_dot] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hf))

omit hn in
theorem rotated_exterior (hu : ContDiffAt ℝ 2 u x)
    (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (hq : ContDiffAt ℝ ∞ Q x) (hr : ∀ᶠ y in 𝓝 x, Reference (normal f y) (Q y)) :
    curl (normal f) (rotated g u Q) x = areaRatio (g x) (Q x) * metricLaplace C f u x := by
  let A := first (lift g Q)
  let B := second (lift g Q)
  have h := hr.self_of_nhds
  have hl : ContDiffAt ℝ ∞ (lift g Q) x := polar_smooth C h hq
  have hd : ∀ᶠ y in 𝓝 x, 0 < C.gradientSq f y :=
    (C.gradientSq_smooth hf).continuousAt (lt_mem_nhds hp)
  have ht : ∀ᶠ y in 𝓝 x, ⟪normal f y,A y⟫ = 0 ∧ ⟪normal f y,B y⟫ = 0 :=
    hr.mono fun y hy => hy.polar_tangent (g y)

  obtain ⟨h₁,h₂⟩ := ht.self_of_nhds
  have h₃ : areaRatio (g x) (Q x) * triple (normal f x) (A x) (B x) = 1 := h.polar_area C x
  have hh : triple (normal f x) (A x) (B x) ≠ 0 :=
    fun h' => by rw [h',mul_zero] at h₃; exact zero_ne_one h₃
  have he := star_exterior C (A := A) (B := B) hu hl.fst hl.snd hf hp
    ((hd.and ht).mono fun _ hy => normal_kernel C hy.1 hy.2.1)
    ((hd.and ht).mono fun _ hy => normal_kernel C hy.1 hy.2.2)
    (hr.mono fun y hy => hy.polar_ortho C y)
    (fun z hz => tangent_expansion h.unit h₁ h₂ (by rw [normal_dot,hz,mul_zero]) hh)
  rw [curl_tangent _ h.unit h₁ h₂] at he
  rw [← he,← mul_assoc,h₃,one_mul]
  rfl

omit hn in
theorem globalStar_curl (hu : ContDiffAt ℝ 2 u x)
    (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (normal f) y ∧ ‖normal f y‖ = 1) :
    curl (normal f) (globalStar g (normal f) u) x =
      density (g x) (normal f) x * metricLaplace C f u x := by
  have hc := seed_ne (normal f) x
  have h := reference_near hn hc
  refine Eq.trans ?_ (rotated_exterior C hu hf hp h.self_of_nhds.1 (h.mono fun _ he => he.2))
  rw [curl,curl,(globalStar_local C hn u hc).fderiv_eq]

end Cut.Surface

end StationaryEnds.RiemannianAppendix
