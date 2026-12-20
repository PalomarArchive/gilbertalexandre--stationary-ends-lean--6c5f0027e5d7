module

public import StationaryEnds.RiemannianAppendix.DiskTracking
public import StationaryEnds.RiemannianAppendix.BlowdownLocalConnection
public import StationaryEnds.RiemannianAppendix.DiskTransitionJets

/-!
# The second derivative identity on chart overlaps

Both physical chart maps pull back the same ambient connection.
Taking the difference cancels all reference to the ambient
Christoffel symbols.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open MetricConnection

namespace Chart

variable {F G T : E3 → E3} {x : E3} {g : E3 → Bil3} {s : ℝ}

lemma chain_tangent (hf : RegularAt F (T x)) (hg : RegularAt G x)
    (ht : ContDiffAt ℝ ∞ T x) (he : G =ᶠ[𝓝 x] F ∘ T) (a b : E3) :
    fderiv ℝ (fderiv ℝ G) x a b =
      fderiv ℝ (fderiv ℝ F) (T x) (fderiv ℝ T x a) (fderiv ℝ T x b) +
      fderiv ℝ F (T x) (fderiv ℝ (fderiv ℝ T) x a b) := by
  have hf' := (hf.1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ht' := ht.differentiableAt (by simp)
  have h₁ := along_at (hf'.comp x ht') a
  rw [fderiv_comp _ hf' ht'] at h₁
  have h₂ := (along_at ((ht.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)) a).clm_apply (hasDerivAt_const _ b)
  have h₃ := h₁.clm_apply h₂
  simp only [zero_smul,map_zero,add_zero,Function.comp_apply,ContinuousLinearMap.comp_apply] at h₃
  refine (tangent_deriv hg a b).unique (h₃.congr_of_eventuallyEq ?_)
  have hs : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • a)).tendsto 0
  have ht₁ := ht.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  have hf₁ := hf.1.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  filter_upwards [hs.eventually (he.fderiv (𝕜 := ℝ)),hs.eventually (ht₁.eventually (by simp)),
    hs.eventually (ht.continuousAt.eventually (hf₁.eventually (by simp)))] with t he' ht₂ hf₂
  rw [he',fderiv_comp _ (hf₂.differentiableAt (by simp)) (ht₂.differentiableAt (by simp))]
  rfl

theorem chart_change (C : MetricConnection g) (hs : 0 < s)
    (hf : RegularAt F (T x)) (hg : RegularAt G x)
    (ht : ContDiffAt ℝ ∞ T x) (he : G =ᶠ[𝓝 x] F ∘ T) (a b : E3) :
    fderiv ℝ (fderiv ℝ T) x a b =
      fderiv ℝ T x (MetricConnection.christoffel (scaledPullback g s G) x a b) -
      MetricConnection.christoffel (scaledPullback g s F) (T x) (fderiv ℝ T x a) (fderiv ℝ T x b) := by
  have hd := (he.fderiv (𝕜 := ℝ)).self_of_nhds.trans (fderiv_comp x
    (hf.1.differentiableAt (by simp)) (ht.differentiableAt (by simp)))
  have hgx : G x = F (T x) := he.self_of_nhds
  have hd' (v : E3) : fderiv ℝ F (T x) (fderiv ℝ T x v) = fderiv ℝ G x v := by rw [hd]; rfl
  apply hf.2
  rw [map_sub,hd',transform C hs hg,
    transform C hs hf,second,second,chain_tangent hf hg ht he,hgx,hd]
  simp only [ContinuousLinearMap.comp_apply]
  abel

lemma pulled_metric_change (hf : RegularAt F (T x)) (ht : ContDiffAt ℝ ∞ T x)
    (he : G =ᶠ[𝓝 x] F ∘ T) (a b : E3) :
    scaledPullback g s G x a b =
      scaledPullback g s F (T x) (fderiv ℝ T x a) (fderiv ℝ T x b) := by
  rw [scaledPullback_apply,scaledPullback_apply,he.self_of_nhds,(he.fderiv (𝕜 := ℝ)).self_of_nhds,
    fderiv_comp x (hf.1.differentiableAt (by simp)) (ht.differentiableAt (by simp))]
  rfl

end Chart

namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g)

abbrev forms (n : ℕ) (i : Fin D.m) := scaledPullback g (S n) (D.F n i)

lemma switch_regular (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) :
    ∀ᶠ r in around x,
      RegularAt (D.F r.1 i) (D.switchMap r.1 i j r.2) ∧ RegularAt (D.F r.1 j) r.2 ∧
      ContDiffAt ℝ ∞ (D.switchMap r.1 i j) r.2 ∧
      D.F r.1 j =ᶠ[𝓝 r.2] D.F r.1 i ∘ D.switchMap r.1 i j := by
  have ht := D.switch_eventually h hS i j hx
  have he : ∀ᶠ r in around x, D.F r.1 j r.2 = D.F r.1 i (D.switchMap r.1 i j r.2) :=
    ht.mono fun _ h' => h'.2.1.symm
  filter_upwards [ht,around_germ (Q := fun n y => D.F n j y = D.F n i (D.switchMap n i j y)) he,tendsto_fst.eventually (D.metric_chart hS i),
    tendsto_fst.eventually (D.metric_chart hS j),tendsto_snd.eventually (isOpen_ball.eventually_mem hx.1)]
    with r hr he' hi hj hy
  have hv := hr.1
  exact ⟨hi.regular (by norm_num at hv ⊢; exact hv),hj.regular (by norm_num at hy ⊢; exact hy),
    hr.2.2,he'⟩

lemma switch_second (C : MetricConnection g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) (a b : E3) :
    ∀ᶠ r in around x, fderiv ℝ (fderiv ℝ (D.switchMap r.1 i j)) r.2 a b =
      fderiv ℝ (D.switchMap r.1 i j) r.2 (MetricConnection.christoffel (D.forms r.1 j) r.2 a b) -
      MetricConnection.christoffel (D.forms r.1 i) (D.switchMap r.1 i j r.2)
        (fderiv ℝ (D.switchMap r.1 i j) r.2 a) (fderiv ℝ (D.switchMap r.1 i j) r.2 b) := by
  filter_upwards [D.switch_regular h hS i j hx,
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop 0))] with r hr hs
  exact Chart.chart_change C hs hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 a b

lemma forms_bounds (i : Fin D.m) : ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 8, ∀ v,
    (D.a/2)^2 * ‖v‖^2 ≤ D.forms n i x v v ∧
    D.forms n i x v v ≤ (9/4)*D.a^2*‖v‖^2 := by
  have hm := (D.chart i).metric
  rw [D.domain] at hm
  have hp := D.pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hm (D.a^2/4) (by positivity)] with n hn x hx v
  have h₁ := hn x hx
  have h₂ := h₁
  rw [dist_eq_norm] at h₁
  rw [dist_comm,dist_eq_norm] at h₂
  unfold forms
  constructor
  · linarith [(D.elliptic i x hx v).1,change_metric h₁.le v]
  · linarith [(D.elliptic i x hx v).2,change_metric h₂.le v]

lemma switch_first (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) :
    ∀ᶠ r in around x, ‖fderiv ℝ (D.switchMap r.1 i j) r.2‖ ≤ 3 := by
  filter_upwards [D.switch_regular h hS i j hx,D.switch_eventually h hS i j hx,
    tendsto_fst.eventually (D.forms_bounds i),tendsto_fst.eventually (D.forms_bounds j),
    tendsto_snd.eventually (isOpen_ball.eventually_mem hx.1)] with r hr ha hi hj hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hs := (hj _ (ball_subset_closedBall hy) v).2
  unfold forms at hs
  rw [Chart.pulled_metric_change hr.1 hr.2.2.1 hr.2.2.2] at hs
  have hb := (hi _ (ball_subset_closedBall ha.1) (fderiv ℝ (D.switchMap r.1 i j) r.2 v)).1.trans hs
  have hp := D.pos
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (D.a/2)^2)
  linarith

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
