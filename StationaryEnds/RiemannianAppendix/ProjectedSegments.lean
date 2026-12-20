module

public import StationaryEnds.RiemannianAppendix.ProjectionStretch
public import StationaryEnds.RiemannianAppendix.CutSegments
public import StationaryEnds.RiemannianAppendix.FaceMetric

/-!
# Uniform neighborhoods and projected segments

A first-exit argument keeps a short minimizing segment in the
regular strip. The normal projection of the segment stays on one
connected face, giving a bound for its intrinsic distance.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {L : ℝ} (F : GradientFlow C Φ T)
variable (hR : 0 < R) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L)
variable (hb : T.Bounds C Φ L)
variable {x y : X} {P : Side T.core}

def reach (w L : ℝ) := width w / (8*L)

theorem reach_pos (hw : 0 < w) (hL : 0 < L) : 0 < reach w L :=
  div_pos (width_pos hw) (by positivity)

include hR hw hb F

theorem slope_bound {z : E3} (hz : |T.pull Φ z - T.t| ≤ width w) (v : E3) :
    |fderiv ℝ (T.pull Φ) z v| ≤ L/R * normAt g (z,v) := by
  have he := narrow_strip hw hz
  have hq := hb.grad z he
  rw [F.grad _ he,mul_comm] at hq
  rw [← C.gradient_pair]
  exact (C.abs_metric_le _ _ _).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mpr hq) (Real.sqrt_nonneg _))

include hL

theorem stays_within (p : Segment Φ g x y) {b : ℝ} (hx : |T.f o x - T.t| + width w / 8 < b)
    (hu : b ≤ width w) (hd : dist x y ≤ reach w L * R) :
    ∀ t ∈ Icc (0:ℝ) 1, |T.pull Φ (p.γ t) - T.t| < b := by
  let f (t : ℝ) := T.pull Φ (p.γ t) - T.t
  have hm : L / R * dist x y ≤ width w / 8 := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ L / R)).trans_eq ?_
    unfold reach
    field_simp
  have hc : Continuous f := (T.cont.comp p.cont).sub continuous_const
  refine Segment.barrier (M := L/R * dist x y) hc (by positivity) ?_ ?_
  · rw [show f 0 = T.f o x - T.t by simp [f,RegularCut.pull,p.start]]
    linarith [width_pos hw]
  intro s _ hs'
  have hs := hs'.trans hu
  have hh := ((F.regular _ (narrow_strip hw hs)).differentiableAt (by simp)).hasFDerivAt
  have he := (hh.comp_hasDerivAt s (p.smooth.differentiable (by simp) s).hasDerivAt).sub_const T.t
  change HasDerivAt f _ s at he
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,Real.norm_eq_abs,← p.speed s]
  exact F.slope_bound hR hw hb hs _

theorem stays (p : Segment Φ g x y) (hx : |T.f o x - T.t| ≤ width w / 2)
    (hd : dist x y ≤ reach w L * R) :
    ∀ t ∈ Icc (0:ℝ) 1, |T.pull Φ (p.γ t) - T.t| < width w :=
  F.stays_within hR hw hL hb p (by linarith [width_pos hw]) le_rfl hd

variable [BorelSpace X] [LocallyConnectedSpace X]

omit hb hL in
theorem tube_iff : x ∈ F.toFlow.tube P ↔
    |T.f o x - T.t| ≤ width w ∧ F.foot x ∈ frontier P.U := by
  constructor
  · rintro ⟨⟨s,z⟩,⟨hs,hz⟩,rfl⟩
    change |T.f o (F.toFlow.H s z) - T.t| ≤ _ ∧ F.foot (F.toFlow.H s z) ∈ _
    rw [foot,F.toFlow.face_level hw hR (P.frontier_subset (T.closed hR) hz) (abs_le.mpr hs),
      add_sub_cancel_left,F.toFlow.add,show T.t - (T.t + s) + s = 0 by ring,F.toFlow.zero]
    exact ⟨abs_le.mpr hs,hz⟩
  rintro ⟨hs,hx⟩
  refine ⟨(T.f o x - T.t,F.foot x),⟨abs_le.mp hs,hx⟩,?_⟩
  change F.toFlow.H (T.f o x - T.t) (F.foot x) = x
  rw [foot,F.toFlow.add,show T.f o x - T.t + (T.t - T.f o x) = 0 by ring,F.toFlow.zero]

omit hb hL hw in
theorem fixed (hx : x ∈ frontier P.U) : F.foot x = x := by
  rw [foot,T.boundary hR (P.frontier_subset (T.closed hR) hx),sub_self,F.toFlow.zero]

omit hb hL in
theorem same_face {S : Set X} (hc : IsPreconnected S) (hS : ∀ z ∈ S, T.f o z = T.t)
    (hx : x ∈ S) (hx' : x ∈ frontier P.U) : S ⊆ frontier P.U := by
  let U := interior {z | T.f o z = T.t → z ∈ frontier P.U}
  have hi : frontier P.U ⊆ U := fun z hz => mem_interior_iff_mem_nhds.mpr
    (F.toFlow.face_near hw hR hz)
  intro y hy
  by_contra hn
  have hcov : S ⊆ U ∪ (frontier P.U)ᶜ := fun z _ =>
    (em (z ∈ frontier P.U)).imp (fun hz => hi hz) id
  obtain ⟨z,hz,h₁,h₂⟩ := hc _ _ isOpen_interior isClosed_frontier.isOpen_compl hcov
    ⟨x,hx,hi hx'⟩ ⟨y,hy,hn⟩
  exact h₂ (interior_subset h₁ (hS z hz))

theorem projected (p : Segment Φ g x y) (hx : |T.f o x - T.t| ≤ width w / 2)
    (hp : F.foot x ∈ frontier P.U) (hd : dist x y ≤ reach w L * R) :
    ∀ t ∈ Icc (0:ℝ) 1, F.foot (Φ (p.γ t)) ∈ frontier P.U := by
  let S := (F.foot ∘ Φ ∘ p.γ) '' Icc (0:ℝ) 1
  have hc : IsPreconnected S :=
    isPreconnected_Icc.image _ (F.foot_continuous.comp p.cont).continuousOn
  have he : ∀ z ∈ S, T.f o z = T.t := by
    rintro _ ⟨t,ht,rfl⟩
    have hf : |T.f o (Φ (p.γ t)) - T.t| ≤ width w :=
      (F.stays hR hw hL hb p hx hd t ht).le
    simp only [Function.comp_apply,foot]
    rw [F.toFlow.level hw hf (by rw [abs_sub_comm]; exact hf)]
    ring
  have hs : F.foot x ∈ S :=
    ⟨0,left_mem_Icc.mpr zero_le_one,congrArg F.foot p.start⟩
  exact fun _ ht => F.same_face hR hw hc he hs hp (mem_image_of_mem _ ht)

theorem from_face (p : Segment Φ g x y) (hx : x ∈ frontier P.U)
    (hd : dist x y ≤ reach w L * R) :
    |T.f o y - T.t| ≤ width w / 2 ∧ F.foot y ∈ frontier P.U := by
  have h₀ := T.boundary hR (P.frontier_subset (T.closed hR) hx)
  have h₁ : |T.f o x - T.t| = 0 := by rw [h₀,sub_self,abs_zero]
  have ht : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have he := F.projected hR hw hL hb p (by linarith [width_pos hw])
    (show F.foot x ∈ frontier P.U by rwa [F.fixed hR hx]) hd 1 ht
  have hh := F.stays_within hR hw hL hb p (b := width w / 2)
    (by linarith [width_pos hw]) (by linarith [width_pos hw]) hd 1 ht
  simp only [RegularCut.pull,Function.comp_apply,p.finish] at hh he
  exact ⟨hh.le,he⟩

include hD

theorem project_path (p : Segment Φ g x y) (hx : |T.f o x - T.t| ≤ width w / 2)
    (hp : F.foot x ∈ frontier P.U) (hd : dist x y ≤ reach w L * R) :
    ∃ l ≤ stretchFactor D w L * dist x y,
      FaceRoute g Φ (frontier P.U) (F.foot x) (F.foot y) l := by
  let γ := F.project ∘ p.γ
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) := (F.stays hR hw hL hb p hx hd t ht).le
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t := by
    intro t ht
    exact ((F.project_smooth hw (hs t ht)).comp t p.smooth.contDiffAt).of_le (by simp)
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : Φ (γ t) ∈ frontier P.U := by
    rw [show γ t = F.project (p.γ t) from rfl,F.project_apply]
    exact F.projected hR hw hL hb p hx hp hd t ht
  refine ⟨arcLength g γ,?_,?_⟩
  · have hh : ∀ t ∈ Icc (0:ℝ) 1,
        normAt g (γ t,deriv γ t) ≤ stretchFactor D w L * dist x y := by
      intro t ht
      have hγ := ((F.project_smooth hw (hs t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (p.smooth.differentiable (by simp) t).hasDerivAt
      rw [← p.speed t,show deriv γ t = _ from hγ.deriv]
      exact F.project_bound hR hD hw hL hb (hs t ht) _
    simpa [arcLength] using intervalIntegral.integral_mono_on zero_le_one
      (FaceRoute.arc_integrable C hc) intervalIntegrable_const hh
  simpa only [γ,Function.comp_apply,F.project_apply,p.start,p.finish] using FaceRoute.arc (g := g) γ hc he

theorem foot_lipschitz {μ : Measure X} (h : Physical μ Φ g) (p : Segment Φ g x y)
    (hx : |T.f o x - T.t| ≤ width w / 2)
    (hp : F.foot x ∈ frontier P.U) (hd : dist x y ≤ reach w L * R) :
    dist (F.foot x) (F.foot y) ≤ stretchFactor D w L * dist x y := by
  obtain ⟨l,hl,he⟩ := F.project_path hR hD hw hL hb p hx hp hd
  exact (FaceRoute.lower h he).trans hl

theorem face_lipschitz [PreconnectedSpace X] {μ : Measure X} (h : Physical μ Φ g) (p : Segment Φ g x y)
    (hx : |T.f o x - T.t| ≤ width w / 2)
    (hp : F.foot x ∈ frontier P.U) (hd : dist x y ≤ reach w L * R) :
    T.distance g Φ (F.foot x) (F.foot y) ≤ stretchFactor D w L * dist x y / R := by
  obtain ⟨l,hl,he⟩ := F.project_path hR hD hw hL hb p hx hp hd
  have hy := F.projected hR hw hL hb p hx hp hd 1 (right_mem_Icc.mpr zero_le_one)
  rw [p.finish] at hy
  exact (F.distance_le hR hw h hp hy he).trans (div_le_div_of_nonneg_right hl hR.le)

end Cut.GradientFlow

end StationaryEnds.RiemannianAppendix
