module

public import StationaryEnds.RiemannianAppendix.PointedDisks
public import StationaryEnds.RiemannianAppendix.BlowdownEllipticity

/-!
# Coordinate neighborhoods on the annular limit

The lower bound for the pulled-back metric and the existence of
unit-speed segments give a uniform image ball at every interior
point of a parameter disk. Passing this inclusion to the limit
proves openness without assuming a manifold structure.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

namespace Parametrization

variable {F : ℕ → E3 → E3} {H : E3 → Bil3} {a : ℝ} (A : Parametrization g S F H)

lemma lower_bound (ha : 0 < a) (he : ∀ x ∈ A.K, ∀ v, (1/2)*a^2*‖v‖^2 ≤ H x v v) :
    ∀ᶠ n in atTop, ∀ x ∈ A.K, ∀ v,
      (a/2)^2 * ‖v‖^2 ≤ scaledPullback g (S n) (F n) x v v := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp A.metric (a^2/4) (by positivity)]
    with n hn x hx v
  have hb := hn x hx
  rw [dist_eq_norm] at hb
  linarith [he x hx v,change_metric hb.le v]

theorem local_cover (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (ha : 0 < a) (he : ∀ x ∈ A.K, ∀ v, (1/2)*a^2*‖v‖^2 ≤ H x v v)
    {x : E3} {U : Set E3} (hx : A.K ∈ 𝓝 x) (hU : U ∈ 𝓝 x) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ball (Φ (F n x)) (δ*S n) ⊆ (Φ ∘ F n) '' U := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hx hU)
  let T : E3 → E3 := fun y => x + y
  have ht (y : E3) (hy : y ∈ ball 0 (2*(r/2))) : T y ∈ A.K ∩ U := by
    apply hb
    simp only [mem_ball,dist_zero_right] at hy
    simpa [T,mem_ball,dist_eq_norm] using (by linarith : ‖y‖ < r)
  refine ⟨(a/2)*(r/2),by positivity,?_⟩
  filter_upwards [A.inj,A.maps,A.lower_bound ha he,hS.eventually (eventually_gt_atTop 0)]
    with n hi hm hl hs
  have ht' (y : E3) : HasFDerivAt T (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).const_add x
  have hc : MetricChart g (S n) (F n ∘ T) (r/2) (a/2) := by
    refine ⟨by positivity,hs,by positivity,?_,?_,?_⟩
    · intro y hy z hz heq
      exact add_left_cancel (hi (ht y hy).1 (ht z hz).1 heq)
    · intro y hy
      exact (hm _ (ht y hy).1).comp y (contDiffAt_const.add contDiffAt_id)
    · intro y hy v
      rw [compose_identity g ((hm _ (ht y hy).1).differentiableAt (by simp))
        (ht' y).differentiableAt,composeForm,ContinuousLinearMap.bilinearComp_apply,
        (ht' y).fderiv]
      exact hl _ (ht y hy).1 v
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hc.covers h (by simpa [T] using hz)
  exact ⟨T u,(ht u (hc.collar (ball_subset_closedBall hu))).2,hu'⟩

end Parametrization

namespace Disks

variable (D : Disks P g)

theorem metric_chart (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    ∀ᶠ n in atTop, MetricChart g (S n) (D.F n i) 4 (D.a/2) := by
  have hb : ball 0 (2*4) ⊆ (D.chart i).K := by
    rw [D.domain]
    exact fun x hx => ball_subset_closedBall (by norm_num at hx ⊢; exact hx)
  filter_upwards [(D.chart i).inj,(D.chart i).maps,(D.chart i).lower_bound D.pos
    (by rw [D.domain]; exact fun x hx v => (D.elliptic i x hx v).1),
    hS.eventually (eventually_gt_atTop 0)] with n hi hm hl hs
  exact ⟨by norm_num,hs,by linarith [D.pos],hi.mono hb,
    fun x hx => hm _ (hb hx),fun x hx => hl _ (hb hx)⟩

theorem physical_cover (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {x : E3} (hx : x ∈ ball 0 8) {U : Set E3} (hU : U ∈ 𝓝 x) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ball (Φ (D.F n i x)) (δ*S n) ⊆ (Φ ∘ D.F n i) '' U :=
  (D.chart i).local_cover h hS D.pos
    (by rw [D.domain]; exact fun y hy v => (D.elliptic i y hy v).1)
    (by rw [D.domain]; exact mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hU

theorem open_image (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {U : Set E3} (hU : IsOpen U) (hB : U ⊆ ball 0 8) : IsOpen (D.f i '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let K := closedBall x (r/2)
  have hu : K ⊆ U := (closedBall_subset_ball (by linarith)).trans hb
  have hk : K ⊆ closedBall 0 8 := (hu.trans hB).trans ball_subset_closedBall
  have hc := ((isCompact_closedBall x (r/2)).image_of_continuousOn
    ((D.continuous i).mono hk)).isClosed
  obtain ⟨δ,hδ,hc'⟩ := D.physical_cover h hS i (hB hx)
    (show K ∈ 𝓝 x from closedBall_mem_nhds _ (by positivity))
  refine Metric.mem_nhds_iff.mpr ⟨δ/2,by positivity,?_⟩
  intro z hz
  apply image_mono hu
  rw [← hc.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  rw [mem_ball] at hz
  let τ := min (δ/4) (ε/2)
  have ht : 0 < τ := by dsimp [τ]; positivity
  have hd := min_le_left (δ/4) (ε/2)
  have he := min_le_right (δ/4) (ε/2)
  obtain ⟨n,hcov,hpos,hcl,hdist⟩ := (hc'.and ((hS.eventually (eventually_gt_atTop 0)).and
    ((D.close τ ht).and (P.distortion τ ht)))).exists
  have hball : P.l n z ∈ ball (Φ (D.F n i x)) (δ*S n) := by
    rw [mem_ball,dist_comm,← div_lt_iff₀ hpos]
    have hbnd := div_le_div_of_nonneg_right
      (dist_triangle (Φ (D.F n i x)) (P.l n (D.f i x)) (P.l n z)) hpos.le
    rw [add_div,dist_comm (P.l n (D.f i x))] at hbnd
    linarith [hcl i x (ball_subset_closedBall (hB hx)),(abs_lt.mp (hdist z (D.f i x))).2]
  obtain ⟨y,hy,hy'⟩ := hcov hball
  change Φ (D.F n i y) = P.l n z at hy'
  have hcly := hcl i y (hk hy)
  rw [hy'] at hcly
  exact ⟨D.f i y,⟨y,hy,rfl⟩,by linarith [(abs_lt.mp (hdist z (D.f i y))).1]⟩

def coord (i : Fin D.m) := Function.invFunOn (D.f i) (closedBall 0 8)

theorem coord_at (i : Fin D.m) {x : E3} (hx : x ∈ closedBall 0 8) :
    D.coord i (D.f i x) = x := (D.inj i).leftInvOn_invFunOn hx

theorem coord_mem (i : Fin D.m) {z : P.Z} (hz : z ∈ D.f i '' ball 0 8) :
    D.coord i z ∈ ball 0 8 ∧ D.f i (D.coord i z) = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [D.coord_at i (ball_subset_closedBall hx)]
  exact ⟨hx,rfl⟩

theorem coord_continuous (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i : Fin D.m) {z : P.Z} (hz : z ∈ D.f i '' ball 0 8) : ContinuousAt (D.coord i) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  intro V hV
  rw [D.coord_at i (ball_subset_closedBall hx)] at hV
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (isOpen_ball.mem_nhds hx))
  change D.coord i ⁻¹' V ∈ 𝓝 (D.f i x)
  filter_upwards [(D.open_image h hS i isOpen_ball (hb.trans inter_subset_right)).mem_nhds
    ⟨x,mem_ball_self hr,rfl⟩] with y hy
  obtain ⟨u,hu,rfl⟩ := hy
  rw [mem_preimage,D.coord_at i (ball_subset_closedBall (hb hu).2)]
  exact (hb hu).1

theorem continuous_at (i : Fin D.m) {x : E3} (hx : x ∈ ball 0 8) : ContinuousAt (D.f i) x :=
  (D.continuous i x (ball_subset_closedBall hx)).continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)

theorem small_coords {z : P.Z} (hz : P.s z ∈ diskBand) :
    ∃ i, ∃ x ∈ ball 0 2, D.f i x = z := by
  obtain ⟨i,hi⟩ := D.cover z hz
  obtain ⟨x,hx,hx'⟩ := D.onto i (show z ∈ ball _ _ from
    mem_ball.mpr (hi.trans (by linarith [D.pos])))
  have h := D.lower i x hx 0 (mem_closedBall_self (by norm_num))
  rw [hx',D.center] at h
  exact ⟨i,x,mem_ball.mpr (lt_of_mul_lt_mul_left (by linarith : (D.a/2) * dist x 0 <
    D.a/2 * 2) (by linarith [D.pos])),hx'⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
