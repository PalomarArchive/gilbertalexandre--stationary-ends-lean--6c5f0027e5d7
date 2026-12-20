module

public import StationaryEnds.RiemannianAppendix.OrientedNormal
public import StationaryEnds.RiemannianAppendix.DiskLocalIsometry
public import StationaryEnds.RiemannianAppendix.DiskGluing
public import StationaryEnds.RiemannianAppendix.BlowdownDiskRadius

/-!
# Oriented local developments of the limit

The derivatives of a single glued realization give a common choice
of orientation for every local normal coordinate system.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g)

def homeomorph (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    OpenPartialHomeomorph E3 P.Z where
  toFun := D.f i
  invFun := D.coord i
  source := ball 0 8
  target := D.f i '' ball 0 8
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' _ hz := (D.coord_mem i hz).1
  left_inv' _ hx := D.coord_at i (ball_subset_closedBall hx)
  right_inv' _ hz := (D.coord_mem i hz).2
  continuousOn_toFun := (D.continuous i).mono ball_subset_closedBall
  continuousOn_invFun _ hz := (D.coord_continuous h hS i hz).continuousWithinAt
  open_source := isOpen_ball
  open_target := D.open_image h hS i isOpen_ball Subset.rfl

lemma orientation_reference (G : Glued D) (hS : Tendsto S atTop atTop) :
    ∃ R : P.Z → E3, ∀ i, ∀ x ∈ ball 0 3, RegularAt (R ∘ D.f i) x := by
  have hc (i : Fin D.m) : ∀ᶠ n in atTop, MetricChart g (S n) (G.U n ∘ D.f i) 2 (D.a/2) := by
    have hb : ball 0 (2*2) ⊆ (G.chart i).K := by
      rw [G.domain]
      exact fun x hx => ball_subset_closedBall (by norm_num at hx ⊢; exact hx)
    filter_upwards [(G.chart i).inj,(G.chart i).maps,(G.chart i).lower_bound D.pos
      (by rw [G.domain]; exact fun x hx v => (D.elliptic i x
        (closedBall_subset_closedBall (by norm_num) hx) v).1),
      hS.eventually (eventually_gt_atTop 0)] with n hi hm hl hs
    exact ⟨by norm_num,hs,by linarith [D.pos],hi.mono hb,fun x hx => hm _ (hb hx),
      fun x hx => hl _ (hb hx)⟩
  obtain ⟨n,hn⟩ := (eventually_all.mpr hc).exists
  exact ⟨G.U n,fun i x hx => (hn i).regular (ball_subset_ball (by norm_num) hx)⟩

structure Development (R : P.Z → E3) (z : P.Z) where
  i : Fin D.m
  O : OpenPartialHomeomorph E3 E3
  center : ∃ x ∈ O.target, D.f i x = z
  inside : O.target ⊆ ball 0 3
  regular : ∀ y ∈ O.source, RegularAt O y
  norm : ∀ y ∈ O.source, D.radius i (O y) = ‖y‖
  ortho : ∀ y ∈ O.source, OrthonormalAt (D.H i (O y)) (fderiv ℝ O y)
  oriented : ∀ y ∈ O.source, 0 < (fderiv ℝ ((R ∘ D.f i) ∘ O) y).det

def FlatGeometry (C : MetricConnection g) : Prop :=
  ∀ i, ∀ x ∈ ball 0 4, D.radius i x ∈ band →
    ContDiffAt ℝ ∞ (D.radius i) x ∧ (D.connection C i).gradientSq (D.radius i) x = 1 ∧
    (∀ u, fderiv ℝ (D.euler C i) x u + (D.connection C i).Γ x u (D.euler C i x) = u) ∧
    (∀ a b c, (D.connection C i).curvature x a b c = 0)

variable {D} {C : MetricConnection g} {R : P.Z → E3} {z : P.Z}

lemma FlatGeometry.flat_at (h : D.FlatGeometry C) (i : Fin D.m) {x : E3}
    (hx : x ∈ ball 0 4) (hz : D.radius i x ∈ band) :
    FlatNormal.flatAt (D.connection C i) (D.euler C i) (D.radius i) x := by
  obtain ⟨hs,hu,he,hr⟩ := h i x hx hz
  have hp : ContDiffAt ℝ ∞ (D.potential i) x :=
    (hs.pow 2).div_const _
  refine ⟨band_pos hz,?_,((D.connection C i).gradient_smooth hp).differentiableAt
    (by simp),he,hr⟩
  rw [euler_eq C (hs.differentiableAt (by simp)),map_smul,map_smul,smul_apply,
    ← MetricConnection.gradientSq,hu,smul_eq_mul,smul_eq_mul]
  ring

lemma FlatGeometry.development (h : D.FlatGeometry C)
    (hR : ∀ i, ∀ x ∈ ball 0 3, RegularAt (R ∘ D.f i) x) (hz : P.s z ∈ band) :
    Nonempty (D.Development R z) := by
  obtain ⟨i,x,hx,hx'⟩ := D.small_coords (z := z) (glueBand_subset ⟨hz.1.le,hz.2.le⟩)
  have hx₃ : x ∈ ball 0 3 := ball_subset_ball (by norm_num) hx
  have hx₈ : x ∈ ball 0 8 := ball_subset_ball (by norm_num) hx
  have hs : ContinuousAt (D.radius i) x := P.continuous.continuousAt.comp (D.continuous_at i hx₈)
  have hm : D.radius i x ∈ band := by rwa [radius,hx']
  have hn : ∀ᶠ y in 𝓝 x, FlatNormal.flatAt (D.connection C i) (D.euler C i) (D.radius i) y := by
    filter_upwards [isOpen_ball.eventually_mem hx₃,hs.eventually (band_open.eventually_mem hm)]
      with y hy hy'
    exact h.flat_at i (ball_subset_ball (by norm_num) hy) hy'
  obtain ⟨O,ho,hk,hf⟩ := FlatNormal.coordinates (D.endpoint C i) (hR i x hx₃) hn
    (isOpen_ball.mem_nhds hx₃)
  refine ⟨⟨i,O,⟨x,ho,hx'⟩,hk,fun y hy => (hf y hy).1,fun y hy => (hf y hy).2.1,?_,
    fun y hy => (hf y hy).2.2.2⟩⟩
  intro y hy
  have hyo := hk (O.map_source hy)
  rw [mem_ball,dist_zero_right] at hyo
  have huo := (hf y hy).2.2.1
  rwa [Extension.inside _ (by linarith : ‖O y‖ ≤ 6)] at huo

namespace Development
variable (B : D.Development R z) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)

def param : OpenPartialHomeomorph E3 P.Z := B.O.trans (D.homeomorph h hS B.i)

lemma inside_disk {y : E3} (hy : y ∈ B.O.source) : B.O y ∈ ball 0 8 :=
  ball_subset_ball (by norm_num) (B.inside (B.O.map_source hy))

lemma inv_smooth {y : E3} (hy : y ∈ B.O.target) : ContDiffAt ℝ ∞ B.O.symm y := by
  have hr := B.regular _ (B.O.map_target hy)
  obtain ⟨L,hL⟩ := hr.isomorphism
  exact B.O.contDiffAt_symm hy hL hr.1

lemma center_mem : z ∈ (B.param h hS).target := by
  obtain ⟨x,hx,hz⟩ := B.center
  have hx' : x ∈ ball 0 8 := ball_subset_ball (by norm_num) (B.inside hx)
  have hb : D.coord B.i (D.f B.i x) = x := D.coord_at B.i (ball_subset_closedBall hx')
  have hy : D.f B.i x ∈ (B.param h hS).target :=
    ⟨⟨x,hx',rfl⟩,show D.coord B.i (D.f B.i x) ∈ B.O.target by rwa [hb]⟩
  rwa [hz] at hy

lemma source_mem {y : E3} (hy : y ∈ B.O.source) : y ∈ (B.param h hS).source :=
  ⟨hy,B.inside_disk hy⟩

lemma radius {w : P.Z} (hw : w ∈ (B.param h hS).target) : ‖(B.param h hS).symm w‖ = P.s w := by
  let y := (B.param h hS).symm w
  have he : D.f B.i (B.O y) = w := (B.param h hS).right_inv hw
  have hr := B.norm y ((B.param h hS).map_target hw).1
  rw [Disks.radius,he] at hr
  exact hr.symm

lemma model :
    ∃ i x, x ∈ ball 0 3 ∧ D.f i x = z ∧
      RegularAt (D.coord i ∘ B.param h hS) ((B.param h hS).symm z) ∧
      ∀ᶠ y in 𝓝 ((B.param h hS).symm z),
        scaledPullback (D.H i) 1 (D.coord i ∘ B.param h hS) y = flatMetric := by
  obtain ⟨x,hx,hz⟩ := B.center
  have hm := ((B.param h hS).map_target (B.center_mem h hS)).1
  have he : D.coord B.i ∘ (B.param h hS) =ᶠ[𝓝 ((B.param h hS).symm z)] B.O := by
    filter_upwards [B.O.open_source.eventually_mem hm] with y hy
    exact D.coord_at B.i (ball_subset_closedBall (B.inside_disk hy))
  have hr := B.regular _ hm
  refine ⟨B.i,x,B.inside hx,hz,⟨hr.1.congr_of_eventuallyEq he,?_⟩,?_⟩
  · rw [he.fderiv_eq]
    exact hr.2
  · filter_upwards [he.eventually_nhds,B.O.open_source.eventually_mem hm] with y he' hy
    have hq : D.coord B.i ∘ B.param h hS =ᶠ[𝓝 y] B.O := he'
    rw [scaledPullback,hq.eq_of_nhds,hq.fderiv_eq,one_pow,inv_one,one_smul]
    exact B.ortho y hy

end Development
end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
