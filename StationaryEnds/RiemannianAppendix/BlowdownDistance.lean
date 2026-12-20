module

public import StationaryEnds.RiemannianAppendix.BlowdownLift
public import StationaryEnds.RiemannianAppendix.BlowdownLocalVolume

/-!
# Distance comparison on compact coordinate patches

A short minimizing curve in one smooth metric is also a test curve
for a second metric. Lifting such curves through the two parametrizations
allows distance comparisons without a global convergence assumption
on the intrinsic distance functions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- Rescaled distances between parametrized points. -/
def distS {X : Type*} [MetricSpace X] (Φ : E3 ≃ₜ X) (S : ℝ) (F : E3 → E3)
    (u w : E3) := dist (Φ (F u)) (Φ (F w)) / S

namespace MetricChart

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}
  {g : E3 → Bil3} {F F' : E3 → E3} {S S' c R : ℝ}
  (A : MetricChart g S F R c)

include A in
lemma chain_speed {u v : E3} {a : ℝ}
    (h : scaledPullback g S F u v v ≤ a^2) :
    g (F u) (fderiv ℝ F u v) (fderiv ℝ F u v) ≤ (S * a)^2 := by
  have hs := A.scale
  rw [scaledPullback_apply,inv_mul_le_iff₀ (pow_pos hs 2)] at h
  rw [mul_pow]
  exact h

include A in
theorem upper [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ u ∈ closedBall (0:E3) R, ∀ v, scaledPullback g S F u v v ≤ B^2 * ‖v‖^2)
    {u w : E3} (hu : u ∈ closedBall 0 R) (hw : w ∈ closedBall 0 R) :
    distS Φ S F u w ≤ B * ‖w-u‖ := by
  let γ (t : ℝ) := u + t • (w-u)
  have hc (t : ℝ) : HasDerivAt γ (w-u) t := by
    simpa only [γ,one_smul] using (((hasDerivAt_id' t).smul_const (w-u)).const_add u)
  have hk : MapsTo γ (Icc 0 1) (closedBall 0 R) := by
    intro t ht
    have he : γ t = (1-t) • u + t • w := by
      unfold γ; rw [sub_smul,one_smul,smul_sub]; abel
    rw [he]
    exact convex_closedBall (0:E3) R hu hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :=
    ((A.maps _ (A.collar (hk ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hc t)
  have hs := A.scale
  have he : dist (Φ ((F ∘ γ) 1)) (Φ ((F ∘ γ) 0)) ≤ S * (B * ‖w-u‖) * 1 := by
    refine h.distance_of_speed (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      zero_lt_one (by positivity) ?_
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨_,hd t ht',A.chain_speed ?_⟩
    rw [mul_pow]
    exact hb _ (hk ht') _
  rw [distS,div_le_iff₀ hs,dist_comm,mul_comm _ S]
  simpa [γ] using he

include A in
lemma positive {u w : E3} (hu : u ∈ ball 0 R)
    (hw : w ∈ ball 0 R) (hne : u ≠ w) :
    0 < dist (Φ (F u)) (Φ (F w)) :=
  dist_pos.mpr (Φ.injective.ne fun he => hne
    (A.inj (A.collar (ball_subset_closedBall hu)) (A.collar (ball_subset_closedBall hw)) he))

include A in
theorem transfer [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    (hg : UnitSegments Φ g) (A' : MetricChart g S' F' R c)
    {B : ℝ} (hB : 0 < B) (hb : ∀ u ∈ closedBall 0 R, ∀ v,
      scaledPullback g S' F' u v v ≤ B^2 * scaledPullback g S F u v v)
    {u w : E3} (hu : u ∈ ball 0 R) (hw : w ∈ ball 0 R)
    (ht : distS Φ S F u w < c * (R - ‖u‖)) :
    distS Φ S' F' u w ≤ B * distS Φ S F u w := by
  by_cases hne : u = w
  · simp [hne,distS]
  obtain ⟨γ,hc,hk,h₀,h₁,hs⟩ := A.segment hg hu hw hne ht
  let T := dist (Φ (F u)) (Φ (F w))
  have hpos := A.scale
  have hpos' := A'.scale
  have hcont : ContinuousOn (F' ∘ γ) (Icc 0 T) :=
    fun t ht => (A'.maps _ (A'.collar (hk ht))).continuousAt.comp_continuousWithinAt (hc t ht)
  have hlength : dist (Φ ((F' ∘ γ) T)) (Φ ((F' ∘ γ) 0)) ≤ S' * (B / S) * T := by
    refine h.distance_of_speed hcont (A.positive hu hw hne) (by positivity) ?_
    intro t ht
    obtain ⟨v,hd,he⟩ := hs t ht
    have hv := hk (Ioo_subset_Icc_self ht)
    have hdf := ((A'.maps _ (A'.collar hv)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨_,hdf.comp_hasDerivAt t hd,A'.chain_speed ?_⟩
    rw [div_pow,div_eq_mul_inv,← he]
    exact hb _ hv _
  change γ T = w at h₁
  rw [Function.comp_apply,Function.comp_apply,h₀,h₁,dist_comm] at hlength
  unfold distS
  rw [div_le_iff₀ hpos']
  unfold T at hlength
  convert hlength using 1
  ring

include A in
theorem lower (hg : UnitSegments Φ g)
    (L : E3 →L[ℝ] E3) {B : ℝ} (hB : 0 < B)
    (hb : ∀ u ∈ closedBall 0 R, ∀ v, ‖L v‖^2 ≤ B^2 * scaledPullback g S F u v v)
    {u w : E3} (hu : u ∈ ball 0 R) (hw : w ∈ ball 0 R)
    (ht : distS Φ S F u w < c * (R - ‖u‖)) :
    ‖L (w-u)‖ ≤ B * distS Φ S F u w := by
  by_cases hne : u = w
  · simp [hne,distS]
  obtain ⟨γ,hc,hk,h₀,h₁,hs⟩ := A.segment hg hu hw hne ht
  let T := dist (Φ (F u)) (Φ (F w))
  have hpos := A.scale
  have he : ‖(L ∘ γ) T - (L ∘ γ) 0‖ ≤ (B / S) * T := by
    refine distance_flat (L.continuous.comp_continuousOn hc)
      (A.positive hu hw hne) (by positivity) ?_
    intro t ht
    obtain ⟨v,hd,hv⟩ := hs t ht
    refine ⟨_,L.hasFDerivAt.comp_hasDerivAt t hd,?_⟩
    have hq := hb _ (hk (Ioo_subset_Icc_self ht)) v
    rw [hv,← div_eq_mul_inv,← div_pow] at hq
    exact le_of_sq_le_sq hq (by positivity)
  change γ T = w at h₁
  rw [Function.comp_apply,Function.comp_apply,h₀,h₁,← map_sub] at he
  unfold T at he
  unfold distS
  convert he using 1
  ring

end MetricChart

end StationaryEnds.RiemannianAppendix.Blowdown
