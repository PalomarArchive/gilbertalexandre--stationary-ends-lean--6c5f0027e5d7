module

public import StationaryEnds.RiemannianAppendix.BlowdownApproximation
public import StationaryEnds.RiemannianAppendix.DiskCoordinates

/-!
# Nonnegative Ricci in every limiting disk

Rescaling has no effect on the Ricci bilinear form. The pulled-back
exterior equations give its lower bound before passage to the limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

open MetricConnection Completion.Coupled.Ernst Chart

lemma extension_jet (C : MetricConnection g) (i : Fin D.m) :
    JetLimit (fun n => scaledPullback g (S n) (D.F n i))
      (Extension.metric (D.H i)) (ball 0 6) := by
  have h := ball_subset_ball (x := (0:E3)) (by norm_num : (6:ℝ) ≤ 8)
  have ht := D.jet C.smooth i
  refine ⟨isOpen_ball,fun _ hx => ht.bounded _ (h hx),fun x hx => ?_⟩
  rw [Extension.inside _ (by rw [mem_ball,dist_zero_right] at hx; exact hx.le)]
  exact ht.pointwise _ (h hx)

lemma extension_ricci (C : MetricConnection g) (i : Fin D.m) (x a : E3) :
    (D.connection C i).ricci x a = Ric (Extension.metric (D.H i)) x a a := by
  have h : ∀ᶠ y in 𝓝 x, RegularAt id y := Eventually.of_forall fun y =>
    ⟨contDiffAt_id,by rw [fderiv_id]; exact Function.injective_id⟩
  have he := Ric_natural (D.connection C i) one_pos h a a
  have hm : scaledPullback (Extension.metric (D.H i)) 1 id = Extension.metric (D.H i) := by
    ext z v w
    simp [scaledPullback_apply]
  rw [hm,fderiv_id] at he
  exact he

lemma regular (hS : Tendsto S atTop atTop) (i : Fin D.m) {x : E3}
    (hx : x ∈ ball 0 8) :
    ∀ᶠ q in around x, ∀ᶠ y in 𝓝 q.2, RegularAt (D.F q.1 i) y := by
  have hh : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (2*4) :=
    isOpen_ball.mem_nhds (by convert hx using 2; norm_num)
  filter_upwards [tendsto_fst.eventually (D.metric_chart hS i),
    tendsto_snd.eventually hh.eventually_nhds] with q hq hz
  exact hz.mono fun _ hy => hq.regular hy

lemma exterior (hS : Tendsto S atTop atTop) (i : Fin D.m) {x : E3}
    (hx : x ∈ ball 0 8) {Q : E3 → Prop} (he : ∀ᶠ y in ADM.infinity, Q y) :
    ∀ᶠ q in around x, Q (D.F q.1 i q.2) := by
  obtain ⟨R,hR⟩ := PhysicalBand.exterior (Φ := Φ) (o := o) he
  have hs : Tendsto Prod.snd (around x) (𝓝[closedBall 0 8] x) := by
    rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_ball.mem_nhds hx)
      ball_subset_closedBall)]
    exact tendsto_snd
  have ht := D.radius_limit hS i tendsto_fst (ball_subset_closedBall hx) hs
  have h₀ : 1/40 < D.radius i x := lt_of_lt_of_le (by norm_num)
    (D.interior_band hS i (ball_subset_closedBall hx)).1
  filter_upwards [ht.eventually (lt_mem_nhds h₀),tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ))),tendsto_fst.eventually
    ((hS.const_mul_atTop (by norm_num : (0:ℝ)<1/40)).eventually (eventually_gt_atTop R))]
      with q h₁ h₂ h₃
  exact (hR _ (lt_trans h₃ ((lt_div_iff₀ h₂).mp h₁))).self_of_nhds

theorem ricci_nonnegative (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    {v w : E3 → ℝ} (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x)
    (i : Fin D.m) {x : E3} (hx : x ∈ ball 0 6) (a : E3) :
    0 ≤ (D.connection C i).ricci x a := by
  have : (around x).NeBot := by unfold around; infer_instance
  have hx' : x ∈ ball 0 8 := ball_subset_ball (by norm_num : (6:ℝ) ≤ 8) hx
  rw [D.extension_ricci C i]
  apply ge_of_tendsto (Ric_limit (D.extension_jet C i) hx
    ((D.connection C i).pos x) tendsto_const_nhds tendsto_const_nhds)
  filter_upwards [D.regular hS i hx',D.exterior hS i hx' he,
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop (0:ℝ)))] with q hr hv hs
  rw [← Ric_natural C hs hr]
  exact C.ricci_nonneg hv _

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
