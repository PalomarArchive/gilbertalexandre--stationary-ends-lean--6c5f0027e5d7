module

public import StationaryEnds.RiemannianAppendix.DiskRealization

/-!
# Uniform estimates for a realized disk

Smooth convergence in parameter germs gives metric convergence,
uniform derivative bounds on compact subdisks and local injectivity.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → E3 → V} {F : E3 → V} {K : Set E3}

namespace JetGerm

theorem uniform [CompleteSpace V] (hk : IsCompact K) (h : ∀ x ∈ K, JetGerm f F x) :
    TendstoUniformlyOn f F atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => on_compact hk fun x hx => ?_
  have ht := ((h x hx).smooth.continuousAt.tendsto.comp tendsto_snd).dist
    (h x hx).tendsto
  rw [dist_self] at ht
  exact ht.eventually (gt_mem_nhds hε)

theorem uniform_bound (hk : IsCompact K) (h : ∀ x ∈ K, JetGerm f F x) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (f n) y‖ ≤ C := by
  by_contra he
  have hb (k : ℕ) : ∃ n ≥ k, ∃ x ∈ K, (k:ℝ) < ‖iteratedFDeriv ℝ j (f n) x‖ := by
    by_contra! ha
    exact he ⟨k,eventually_atTop.mpr ⟨k,ha⟩⟩
  choose n hn y hy hy' using hb
  obtain ⟨x,hx,σ,hσ,ht⟩ := hk.tendsto_subseq hy
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨C,_,hb'⟩ := (h x hx).bounds.bound j
  have hu := ((hn'.comp hσ.tendsto_atTop).prodMk ht).eventually hb'
  obtain ⟨k,hk,hk'⟩ := (hu.and ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually
    (eventually_gt_atTop C))).exists
  exact (hy' (σ k)).not_ge ((hk _ le_rfl).trans hk'.le)

theorem uniform_injective {a : ℕ → E3 → E3} (hk : IsCompact K) (hc : Convex ℝ K)
    (h : ∀ x ∈ K, JetGerm a id x) :
    ∀ᶠ n in atTop, InjOn (a n) K := by
  have hb := on_compact hk (P := fun n y => ContDiffAt ℝ ∞ (a n) y ∧
      dist (fderiv ℝ (a n) y) (fderiv ℝ (id : E3 → E3) 0) < 1/2) (by
    intro x hx
    have h₁ := (h x hx).deriv.tendsto
    simp only [fderiv_id] at h₁ ⊢
    exact (h x hx).bounds.smooth.and
      (h₁.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))))
  filter_upwards [hb] with n hn y hy z hz he
  have hd (w : E3) (hw : w ∈ K) : DifferentiableAt ℝ (a n - id) w :=
    ((hn w hw).1.differentiableAt (by simp)).sub differentiableAt_id
  have hg (w : E3) (hw : w ∈ K) : ‖fderiv ℝ (a n - id) w‖ ≤ 1/2 := by
    rw [fderiv_sub ((hn w hw).1.differentiableAt (by simp)) differentiableAt_id,← dist_eq_norm]
    simpa only [fderiv_id] using (hn w hw).2.le
  have hv := hc.norm_image_sub_le_of_norm_fderiv_le hd hg hy hz
  simp only [Pi.sub_apply,id_eq,he,sub_sub_sub_cancel_left,norm_sub_rev y] at hv
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (z-y)] : ‖z-y‖ ≤ 0)) |>.symm

end JetGerm

namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g)

variable {D} {U : ℕ → P.Z → E3} {i : Fin D.m} {x : E3}

lemma Realized.smooth_maps (hr : D.Realized U i x) (hx : x ∈ ball 0 8) :
    ∀ᶠ r in around x, ContDiffAt ℝ ∞ (U r.1 ∘ D.f i) r.2 := by
  obtain ⟨a,ha,he⟩ := hr
  filter_upwards [ha.bounds.smooth,ha.tendsto.eventually (isOpen_ball.eventually_mem hx),
    tendsto_fst.eventually (D.chart i).maps,
    around_germ (Q := fun n y => U n (D.f i y) = D.F n i (a n y)) he] with r hs hr hm he'
  rw [D.domain] at hm
  exact ((hm _ (ball_subset_closedBall hr)).comp r.2 hs).congr_of_eventuallyEq he'

lemma Realized.smooth_metric (hr : D.Realized U i x) (hg : ContDiff ℝ ∞ g)
    (hx : x ∈ ball 0 8) :
    JetGerm (fun n => scaledPullback g (S n) (U n ∘ D.f i)) (D.H i) x := by
  obtain ⟨a,ha,he⟩ := hr
  have hb := (D.jet hg i).local_limit hx
  apply (JetGerm.compose_form hb ha).congr
  · filter_upwards [ha.bounds.smooth,ha.tendsto.eventually (isOpen_ball.eventually_mem hx),
      tendsto_fst.eventually (D.chart i).maps,
      around_germ (Q := fun n y => U n (D.f i y) = D.F n i (a n y)) he] with r hs hr hm he'
    rw [D.domain] at hm
    have hq : U r.1 ∘ D.f i =ᶠ[𝓝 r.2] D.F r.1 i ∘ a r.1 := he'
    rw [← compose_identity g ((hm _ (ball_subset_closedBall hr)).differentiableAt (by simp))
      (hs.differentiableAt (by simp)),scaledPullback,scaledPullback,hq.eq_of_nhds,hq.fderiv_eq]
  · exact Eventually.of_forall fun y => by
      rw [composeForm,fderiv_id]
      rfl

lemma Realized.close (hr : D.Realized U i x) (hS : Tendsto S atTop atTop)
    (hx : x ∈ ball 0 8) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in around x, dist (Φ (U r.1 (D.f i r.2))) (P.l r.1 (D.f i r.2)) / S r.1 < ε := by
  obtain ⟨a,ha,he⟩ := hr
  have ht := D.tracks (N := Prod.fst) (u := fun r : ℕ × E3 => a r.1 r.2) hS tendsto_fst i hx ha.tendsto
  have hd := (D.continuous_at i hx).tendsto.comp (show Tendsto Prod.snd (around x) (𝓝 x) from tendsto_snd)
  filter_upwards [he,ht (ε/3) (by positivity),tendsto_fst.eventually
    (P.distortion (ε/3) (by positivity)),hd.eventually (ball_mem_nhds _ (by positivity : 0 < ε/3)),
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop 0))] with r he' ht' hp hy hs
  change dist (D.f i r.2) (D.f i x) < ε/3 at hy
  rw [he']
  have hb := div_le_div_of_nonneg_right
    (dist_triangle_right (Φ (D.F r.1 i (a r.1 r.2))) (P.l r.1 (D.f i r.2))
      (P.l r.1 (D.f i x))) hs.le
  rw [add_div] at hb
  linarith [(abs_lt.mp (hp (D.f i r.2) (D.f i x))).2]

def Consistent (D : Disks P g) (U : ℕ → P.Z → E3) : Prop :=
  ∀ i, ∀ x ∈ ball 0 5, D.Realized U i x

namespace Consistent

lemma realized (h : D.Consistent U) (i : Fin D.m) {x : E3} (hx : x ∈ closedBall 0 4) :
    D.Realized U i x := h i x (closedBall_subset_ball (by norm_num) hx)

lemma metric_limit (h : D.Consistent U) (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    ∀ x ∈ closedBall 0 4,
      JetGerm (fun n => scaledPullback g (S n) (U n ∘ D.f i)) (D.H i) x :=
  fun _ hx => (h.realized i hx).smooth_metric hg (closedBall_subset_ball (by norm_num) hx)

lemma injective_chart (h : D.Consistent U) (i : Fin D.m) :
    ∀ᶠ n in atTop, InjOn (U n ∘ D.f i) (closedBall 0 4) := by
  have hs := JetGerm.uniform_injective (a := fun n => D.representation U n i)
    (isCompact_closedBall 0 4) (convex_closedBall _ _)
    (fun _ hx => ((h.realized i hx).coordinates (closedBall_subset_ball (by norm_num) hx)).1)
  exact hs.mono fun n hn _ hx _ hy he => hn hx hy (congrArg (D.precoord n i) he)

def chart (h : D.Consistent U) (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    Parametrization g S (fun n => U n ∘ D.f i) (D.H i) where
  K := closedBall 0 4
  center := closedBall_mem_nhds _ (by norm_num)
  inj := h.injective_chart i
  maps := on_compact (isCompact_closedBall _ _) (fun _ hx =>
    (h.realized i hx).smooth_maps (closedBall_subset_ball (by norm_num) hx))
  metric := JetGerm.uniform (isCompact_closedBall _ _) (h.metric_limit hg i)

lemma bounded (h : D.Consistent U) (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    (h.chart hg i).bounded :=
  JetGerm.uniform_bound (isCompact_closedBall _ _) (h.metric_limit hg i)

lemma close (h : D.Consistent U) (hS : Tendsto S atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ closedBall 0 4,
      dist (Φ (U n (D.f i x))) (P.l n (D.f i x)) / S n < ε :=
  eventually_all.mpr fun i => on_compact (isCompact_closedBall _ _)
    (fun _ hx => (h.realized i hx).close hS (closedBall_subset_ball (by norm_num) hx) hε)

end Consistent

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
