module

public import StationaryEnds.RiemannianAppendix.BlowdownRadialCurvature
public import StationaryEnds.RiemannianAppendix.GluedDisks

/-!
# Curvature convergence in the glued realization

Gluing preserves the pullback metric and all its derivatives.
The curvature and the scalar energy therefore have the same local
limits on the overlapping physical patches.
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

namespace Glued

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} {D : Disks P g} (G : Glued D)

open MetricConnection Completion.Coupled.Ernst Chart

variable {x : E3}

def patch (i : Fin D.m) (n : ℕ) := G.U n ∘ D.f i

lemma metric_chart (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    ∀ᶠ n in atTop, MetricChart g (S n) (G.patch i n) 2 (D.a/2) := by
  have hb : ball 0 (2*2) ⊆ (G.chart i).K := by
    rw [G.domain]
    exact fun x hx => ball_subset_closedBall (by norm_num at hx ⊢; exact hx)
  have he (x : E3) (hx : x ∈ (G.chart i).K) : x ∈ closedBall 0 8 := by
    rw [G.domain] at hx
    exact closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 8) hx
  filter_upwards [(G.chart i).inj,(G.chart i).maps,(G.chart i).lower_bound D.pos
    (fun x hx v => (D.elliptic i x (he x hx) v).1),
    hS.eventually (eventually_gt_atTop 0)] with n hi hm hl hs
  exact ⟨by norm_num,hs,by linarith [D.pos],hi.mono hb,
    fun x hx => hm _ (hb hx),fun x hx => hl _ (hb hx)⟩

lemma regular (hS : Tendsto S atTop atTop) (i : Fin D.m) (hx : x ∈ ball 0 4) :
    ∀ᶠ q in around x, ∀ᶠ y in 𝓝 q.2, RegularAt (G.patch i q.1) y := by
  have hh : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (2*2) :=
    isOpen_ball.mem_nhds (by convert hx using 2; norm_num)
  filter_upwards [tendsto_fst.eventually (G.metric_chart hS i),
    tendsto_snd.eventually hh.eventually_nhds] with q hq hz
  exact hz.mono fun _ hy => hq.regular hy

def centered (i : Fin D.m) (hx : x ∈ ball 0 4) :
    Parametrization g S (fun n y => G.patch i n (x+y)) (fun y => D.H i (x+y)) where
  K := (fun y => x+y) ⁻¹' (G.chart i).K
  center := by
    apply (continuous_const.add continuous_id :
      Continuous (fun y : E3 => x+y)).continuousAt.preimage_mem_nhds
    rw [G.domain]
    simpa using mem_of_superset (isOpen_ball.mem_nhds hx)
      (ball_subset_closedBall (x:=0) (ε:=4))
  inj := by
    filter_upwards [(G.chart i).inj] with n hn
    exact fun _ hu _ hv he => add_left_cancel (hn hu hv he)
  maps := by
    filter_upwards [(G.chart i).maps] with n hn u hu
    exact (hn _ hu).comp u (contDiffAt_const.add contDiffAt_id)
  metric := by
    let a := fun y : E3 => x+y
    have ht (y : E3) : HasFDerivAt a (ContinuousLinearMap.id ℝ E3) y :=
      (hasFDerivAt_id y).const_add x
    intro V hV
    filter_upwards [(G.chart i).maps,(G.chart i).metric.comp a V hV] with n hn hv u hu
    change (_,scaledPullback g (S n) (G.patch i n ∘ a) u) ∈ V
    rw [compose_identity (a:=a) (L:=G.patch i n) g ((hn _ hu).differentiableAt (by simp)) (ht u).differentiableAt,
      composeForm,(ht u).fderiv]
    exact hv _ hu

lemma extension_jet (C : MetricConnection g) (i : Fin D.m) :
    JetLimit (fun n => scaledPullback g (S n) (G.patch i n))
      (Extension.metric (D.H i)) (ball 0 4) := by
  have ht := G.jet C.smooth i
  refine ⟨isOpen_ball,ht.bounded,fun x hx => ?_⟩
  rw [Extension.inside _ (by rw [mem_ball,dist_zero_right] at hx; linarith)]
  exact ht.pointwise _ hx

lemma ricci_limit (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (i : Fin D.m) (hx : x ∈ ball 0 4) {a b : ℕ × E3 → E3} {a₀ b₀ : E3}
    (ha : Tendsto a (around x) (𝓝 a₀)) (hb : Tendsto b (around x) (𝓝 b₀)) :
    Tendsto (fun q => C.ricciPair (G.patch i q.1 q.2)
      (fderiv ℝ (G.patch i q.1) q.2 (a q)) (fderiv ℝ (G.patch i q.1) q.2 (b q)))
      (around x) (𝓝 ((D.connection C i).ricciPair x a₀ b₀)) := by
  have hr : ∀ᶠ y in 𝓝 x, RegularAt id y := Eventually.of_forall fun y =>
    ⟨contDiffAt_id,by rw [fderiv_id]; exact Function.injective_id⟩
  have he := Ric_natural (D.connection C i) one_pos hr a₀ b₀
  have hm : scaledPullback (Extension.metric (D.H i)) 1 id = Extension.metric (D.H i) := by
    ext z v w
    simp [scaledPullback_apply]
  rw [hm,fderiv_id] at he
  simp only [id_eq,ContinuousLinearMap.id_apply] at he
  rw [he]
  apply (Ric_limit (G.extension_jet C i) hx ((D.connection C i).pos x) ha hb).congr'
  filter_upwards [G.regular hS i hx,tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ)))] with q hr hs
  exact (Ric_natural C hs hr _ _).symm

lemma radius_uniform (hS : Tendsto S atTop atTop) :
    TendstoUniformlyOn (fun n y => dist (Φ (G.U n y)) o / S n) P.s
      atTop (P.s ⁻¹' glueBand) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [G.close _ (half_pos hε),P.radial _ (half_pos hε),
    hS.eventually (eventually_gt_atTop 0)] with n ha hb hs y hy
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ (dist (P.l n y) o / S n) _)
  apply lt_of_lt_of_eq _ (add_halves ε)
  apply add_lt_add
  · rw [← sub_div,abs_div,abs_of_pos hs]
    exact (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hs.le).trans_lt (ha y hy)
  · exact hb _

lemma exterior (hS : Tendsto S atTop atTop)
    {Q : E3 → Prop} (he : ∀ᶠ y in ADM.infinity, Q y) :
    ∀ᶠ n in atTop, ∀ z, P.s z ∈ glueBand → ∀ᶠ y in 𝓝 (G.U n z), Q y := by
  obtain ⟨R,hR⟩ := PhysicalBand.exterior (Φ := Φ) (o := o) he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (G.radius_uniform hS) _
    (by norm_num : (0:ℝ)<1/20),hS.eventually (eventually_gt_atTop 0),
    hS.eventually (eventually_gt_atTop (20*R))] with n hn hs hr z hz
  have hd := hn z hz
  rw [Real.dist_eq,abs_lt] at hd
  have h₁ : 1/20 < dist (Φ (G.U n z)) o / S n := by linarith [hz.1,hd.2]
  exact hR _ (by linarith [(lt_div_iff₀ hs).mp h₁])

lemma energy_limit (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    {v w : E3 → ℝ} (he : ∀ᶠ y in ADM.infinity, StationaryAt (chartMetric g) v w y)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hx' : D.radius i x ∈ band) :
    Tendsto (fun q => S q.1^2 * C.ernstEnergy v w (G.patch i q.1 q.2))
      (around x) (𝓝 (Scal (Extension.metric (D.H i)) x)) := by
  have hh : ∀ᶠ y in 𝓝 x, P.s (D.f i y) ∈ glueBand :=
    ((P.continuous.continuousAt.comp
      (D.continuous_at i (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx))).eventually
      (isOpen_Ioo.mem_nhds hx')).mono fun _ h => Ioo_subset_Icc_self h
  apply (Scal_limit (G.extension_jet C i) hx ((D.connection C i).pos x)).congr'
  filter_upwards [G.regular hS i hx,tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ))),tendsto_fst.eventually (G.exterior hS he),
    tendsto_snd.eventually hh] with q hr hs hh hu
  exact (Scal_natural C hs hr (hh _ hu).self_of_nhds).symm

end Glued

end StationaryEnds.RiemannianAppendix.Blowdown
