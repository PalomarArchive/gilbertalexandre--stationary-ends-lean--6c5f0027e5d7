module

public import StationaryEnds.RiemannianAppendix.DiskAtlas
public import StationaryEnds.RiemannianAppendix.BlowdownShell

/-!
# Lifting a section of the flat atlas

Local lifts read the section in a converging chart up to one fixed
orthogonal transformation. This suffices for every derivative of the
metric on the compact shell.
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

structure DiskSection (D : Disks P g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) where
  R : P.Z → E3
  e : E3 → P.Z
  inj : InjOn e model
  marked : P.z₀ ∈ e '' model
  radius : ∀ x ∈ model, P.s (e x) = ‖x‖
  local_chart : ∀ x ∈ model, ∃ (B : D.Development R (e x)) (Q : Ortho3),
    ∀ᶠ y in 𝓝 x, e y = B.param h hS (Q y) ∧ Q y ∈ (B.param h hS).source

namespace DiskSection
variable {D : Disks P g} {h : UnitSegments Φ g} {hS : Tendsto S atTop atTop}
    (L : DiskSection D h hS)

lemma local_data {x : E3} (hx : x ∈ model) :
    ∃ i, ∃ a : E3 → E3, a x ∈ ball 0 4 ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) ∧ L.e =ᶠ[𝓝 x] D.f i ∘ a ∧
      OrthonormalAt (D.H i (a x)) (fderiv ℝ a x) := by
  obtain ⟨B,Q,hq⟩ := L.local_chart x hx
  have hm := hq.self_of_nhds.2.1
  refine ⟨B.i,B.O ∘ Q,ball_subset_ball (by norm_num) (B.inside (B.O.map_source hm)),
    hq.mono (fun y hy => (B.regular _ hy.2.1).1.comp y Q.contDiff.contDiffAt),
    hq.mono (fun _ hy => hy.1),?_⟩
  unfold OrthonormalAt
  ext a b
  rw [ContinuousLinearMap.bilinearComp_apply,fderiv_comp _
    ((B.regular _ hm).1.differentiableAt (by simp)) (show DifferentiableAt ℝ Q x from (asCLM Q).differentiableAt),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Function.comp_apply,MetricConnection.frame_pairing (B.ortho _ hm),flatMetric_apply]
  have hd : fderiv ℝ Q x = asCLM Q := (asCLM Q).fderiv
  rw [hd,asCLM_apply,asCLM_apply,Q.inner_map_map]

lemma marked_neighborhood : L.e '' shell ∈ 𝓝 P.z₀ := by
  obtain ⟨x,hx,hz⟩ := L.marked
  have hn := L.radius x hx
  rw [hz,P.unit] at hn
  have hx' : x ∈ shell := by norm_num [shell,radii,← hn]
  obtain ⟨B,Q,hq⟩ := L.local_chart x hx
  let T := B.param h hS
  have he : T (Q x) = P.z₀ := hq.self_of_nhds.1.symm.trans hz
  have hm : P.z₀ ∈ T.target := he ▸ T.map_source hq.self_of_nhds.2
  have ht : Tendsto (Q.symm ∘ T.symm) (𝓝 P.z₀) (𝓝 x) := by
    have ht' := (Q.symm.continuous.continuousAt.comp (T.continuousAt_symm hm)).tendsto
    have he' : (Q.symm ∘ T.symm) P.z₀ = x := by
      rw [Function.comp_apply,← he,T.left_inv hq.self_of_nhds.2,Q.symm_apply_apply]
    rwa [he'] at ht'
  filter_upwards [T.open_target.eventually_mem hm,ht.eventually hq,
    ht.eventually (shell_open.eventually_mem hx')] with y hy hy' hy''
  refine ⟨_,hy'',hy'.1.trans ?_⟩
  rw [Function.comp_apply,Q.apply_symm_apply]
  exact T.right_inv hy

def lift (G : Glued D) (n : ℕ) := G.U n ∘ L.e

lemma injective (G : Glued D) : ∀ᶠ n in atTop, InjOn (L.lift G n) shell := by
  filter_upwards [G.inj] with n hn
  apply hn.comp (L.inj.mono shell_subset)
  intro x hx
  have hu := shell_subset hx
  rw [mem_preimage,L.radius x hu]
  exact ⟨hu.1.le,hu.2.le⟩

lemma marked_lift (G : Glued D) : ∀ᶠ n in atTop, p n ∈ L.lift G n '' shell := by
  obtain ⟨y,hy,hp⟩ := G.pointed
  filter_upwards [hy.eventually (eventually_mem_set.mpr L.marked_neighborhood),hp] with n hn he
  obtain ⟨u,hu,hu'⟩ := hn
  exact ⟨u,hu,(congrArg (G.U n) hu').trans he⟩

lemma local_metric (G : Glued D) (hg : ContDiff ℝ ∞ g) {x : E3} (hx : x ∈ model) :
    (∀ᶠ r in around x, ContDiffAt ℝ ∞ (L.lift G r.1) r.2) ∧
    BoundedJets (fun n => scaledPullback g (S n) (L.lift G n)) x ∧
    Tendsto (fun n => scaledPullback g (S n) (L.lift G n) x) atTop (𝓝 flatMetric) := by
  obtain ⟨i,a,ha,hs,he,hw⟩ := L.local_data hx
  have hm : ∀ᶠ p in around (a x), ContDiffAt ℝ ∞ (G.U p.1 ∘ D.f i) p.2 := by
    filter_upwards [tendsto_fst.eventually (G.chart i).maps,
      tendsto_snd.eventually (isOpen_ball.eventually_mem ha)] with p hp hp'
    rw [G.domain] at hp
    exact hp _ (ball_subset_closedBall hp')
  have he' (n : ℕ) : L.lift G n =ᶠ[𝓝 x] (G.U n ∘ D.f i) ∘ a :=
    he.mono fun _ h' => congrArg (G.U n) h'
  have hA := local_lift (F := L.lift G) (G := fun n => G.U n ∘ D.f i) hs
    (show ∀ᶠ p in around x, L.lift G p.1 =ᶠ[𝓝 p.2] (G.U p.1 ∘ D.f i) ∘ a from
      (tendsto_snd.eventually he.eventually_nhds).mono fun p hp =>
        hp.mono fun _ hv => congrArg (G.U p.1) hv) hm ((G.jet hg i).bounded _ ha)
  have hc := ((form_continuous (fderiv ℝ a x)).tendsto _).comp ((G.jet hg i).pointwise _ ha)
  refine ⟨hA.1,hA.2,?_⟩
  unfold OrthonormalAt at hw
  rw [← hw]
  apply hc.congr'
  filter_upwards [(around_const (a x)).eventually hm] with n hn
  have hd : DifferentiableAt ℝ (G.U n ∘ D.f i) (a x) := hn.differentiableAt (by simp)
  have hq := compose_identity g (s := S n) hd (hs.self_of_nhds.differentiableAt (by simp))
  exact hq.symm.trans (by rw [scaledPullback,scaledPullback,(he' n).eq_of_nhds,(he' n).fderiv_eq])

lemma radial (G : Glued D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ shell, |‖x‖ - dist (Φ (L.lift G n x)) o / S n| ≤ ε := by
  filter_upwards [P.radial (ε/2) (half_pos hε),G.close (ε/2) (half_pos hε),
    hS.eventually (eventually_gt_atTop 0)] with n hn hc hs x hx
  have ha := shell_subset hx
  have he := L.radius x ha
  have hm : P.s (L.e x) ∈ glueBand := he.symm ▸ ⟨ha.1.le,ha.2.le⟩
  have hv := (div_le_div_of_nonneg_right
    (abs_dist_sub_le (Φ (G.U n (L.e x))) (P.l n (L.e x)) o) hs.le).trans (hc _ hm).le
  rw [← abs_of_pos hs] at hv
  rw [← abs_div,sub_div] at hv
  rw [← he,abs_sub_comm]
  have hh := hn (L.e x)
  unfold lift
  rw [Function.comp_apply]
  exact (abs_sub_le _ (dist (P.l n (L.e x)) o / S n) _).trans (by linarith)

lemma convergence (G : Glued D) (hg : ContDiff ℝ ∞ g) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j ≤ k, ∀ x ∈ shell,
      ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (L.lift G n) - fun _ => flatMetric) x‖ ≤ ε := by
  let f := fun n => scaledPullback g (S n) (L.lift G n) - fun _ => flatMetric
  have hb : ∀ x ∈ model, BoundedJets f x := fun _ hx =>
    (L.local_metric G hg hx).2.1.sub (BoundedJets.constant flatMetric)
  have hs : ∀ x ∈ model, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ‖f n x‖ ≤ δ := by
    intro x hx δ hδ
    filter_upwards [Metric.tendsto_nhds.mp (L.local_metric G hg hx).2.2 δ hδ] with n hn
    rw [dist_eq_norm] at hn
    exact hn.le
  have hu : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k+1), ∀ y ∈ core,
      ‖iteratedFDeriv ℝ j (f n) y‖ ≤ ε := (eventually_all_finset _).mpr fun j _ =>
    BoundedJets.compact model_open hb hs core_compact core_subset j hε
  exact hu.mono fun _ hn j hj _ hx => hn _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    _ (shell_core hx)

include L in
theorem shells [MeasurableSpace X] {μ : Measure X} (G : Glued D)
    (hg : Physical μ Φ g) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ e : ShellChart, p n ∈ e.F.target ∧
      RescaledShell μ Φ o (S n) (chartError k) e ∧ ExtendedJets g k (S n) e := by
  have hk : 0 < chartError k := by unfold chartError; positivity
  obtain ⟨δ,hδ,hd⟩ := density_near
  have hm : ∀ᶠ n in atTop, ∀ x ∈ core, ContDiffAt ℝ ∞ (L.lift G n) x :=
    on_compact core_compact (fun _ hx => (L.local_metric G hg.smooth (core_subset hx)).1)
  filter_upwards [hS.eventually (eventually_gt_atTop 0),L.injective G,L.marked_lift G,hm,
    L.radial G hk,L.convergence G hg.smooth 0 (half_pos hδ),
    L.convergence G hg.smooth (max 1 k) hk] with n hn hi hp hs hr hd' hb
  exact hg.chart hn hi hp (fun x hx => hs x (shell_core hx)) hr (fun x hx => by
    have hc := hd' 0 le_rfl x hx
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at hc
    exact hd _ (hc.trans_lt (half_lt_self hδ))) hb

end DiskSection

theorem Disks.shell_of_flat_section [MeasurableSpace X] {μ : Measure X}
    (D : Disks P g) (C : MetricConnection g) (G : Glued D)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (hf : D.FlatGeometry C)
    (hg : Physical μ Φ g)
    (hsec : ∀ A : FlatAtlas P.s, ∃ e : E3 → P.Z, InjOn e model ∧ P.z₀ ∈ e '' model ∧
      ∀ x ∈ model, P.s (e x) = ‖x‖ ∧ ∃ Q : Ortho3, ∀ᶠ y in 𝓝 x,
        e y = (A.chart (e x)).symm (Q y) ∧ Q y ∈ (A.chart (e x)).target)
    (k : ℕ) : ∀ᶠ n in atTop, ∃ e : ShellChart, p n ∈ e.F.target ∧
      RescaledShell μ Φ o (S n) (chartError k) e ∧ ExtendedJets g k (S n) e := by
  obtain ⟨A,R,hB⟩ := D.developed_atlas C G h hS hf
  obtain ⟨e,hi,hp,he⟩ := hsec A
  have hc (x : E3) (hx : x ∈ model) : P.s (e x) ∈ band := by rw [(he x hx).1]; exact hx
  refine DiskSection.shells (h := h) (hS := hS) ⟨R,e,hi,hp,fun x hx => (he x hx).1,?_⟩ G hg k
  intro x hx
  obtain ⟨B,hb⟩ := hB (e x) (hc x hx)
  obtain ⟨Q,hq⟩ := (he x hx).2
  rw [hb] at hq
  exact ⟨B,Q,hq⟩

end StationaryEnds.RiemannianAppendix.Blowdown
