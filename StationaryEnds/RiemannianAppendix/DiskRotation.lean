module

public import StationaryEnds.RiemannianAppendix.DiskDevelopment

/-!
# Transitions of oriented Euclidean developments

Both normal coordinate systems preserve the same limit metric.
Composing with a common realization computes their relative
orientation and rules out a reflection on every overlap.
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

variable {D : Disks P g}

namespace Development

variable {R : P.Z → E3} {z w : P.Z} (B : D.Development R z) (W : D.Development R w)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) {y : E3}

def transition : OpenPartialHomeomorph E3 E3 := (W.param h hS).trans (B.param h hS).symm

lemma transition_source (hy : y ∈ (B.transition W h hS).source) :
    y ∈ W.O.source ∧ B.transition W h hS y ∈ B.O.source ∧
      D.f W.i (W.O y) ∈ D.f B.i '' ball 0 8 ∧
      D.coord B.i (D.f W.i (W.O y)) ∈ B.O.target :=
  ⟨hy.1.1,((B.param h hS).map_target hy.2).1,hy.2.1,hy.2.2⟩

lemma transition_smooth (C : MetricConnection g) (hy : y ∈ (B.transition W h hS).source) :
    ContDiffAt ℝ ∞ (B.transition W h hS) y := by
  have hs := B.transition_source W h hS hy
  have ha := D.transition_smooth C h hS B.i W.i (W.inside_disk hs.1) hs.2.2.1
  exact (B.inv_smooth hs.2.2.2).comp (f := (D.coord B.i ∘ D.f W.i) ∘ W.O) y (ha.comp y (W.regular _ hs.1).1)

lemma transition_eq (hy : y ∈ (B.transition W h hS).source) :
    B.O ∘ B.transition W h hS =ᶠ[𝓝 y] (D.coord B.i ∘ D.f W.i) ∘ W.O := by
  filter_upwards [(B.transition W h hS).open_source.eventually_mem hy] with x hx
  exact B.O.right_inv (B.transition_source W h hS hx).2.2.2

lemma transition_norm (hy : y ∈ (B.transition W h hS).source) :
    ‖B.transition W h hS y‖ = ‖y‖ := by
  have hs := B.transition_source W h hS hy
  exact (B.radius h hS hy.2).trans (W.norm y hs.1)

lemma transition_ortho (C : MetricConnection g) (hy : y ∈ (B.transition W h hS).source) :
    OrthonormalAt flatMetric (fderiv ℝ (B.transition W h hS) y) := by
  have hs := B.transition_source W h hS hy
  have ha := D.transition_smooth C h hS B.i W.i (W.inside_disk hs.1) hs.2.2.1
  have ht := B.transition_smooth W h hS C hy
  have he := B.transition_eq W h hS hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((B.regular _ hs.2.1).1.differentiableAt (by simp))
      (ht.differentiableAt (by simp)),
    fderiv_comp _ (ha.differentiableAt (by simp)) ((W.regular _ hs.1).1.differentiableAt
      (by simp))] at hd
  unfold OrthonormalAt
  ext a b
  rw [ContinuousLinearMap.bilinearComp_apply,flatMetric_apply a b,
    ← MetricConnection.frame_pairing (W.ortho y hs.1),
    D.transition_metric C h hS B.i W.i (W.inside_disk hs.1) hs.2.2.1]
  have he' : B.O (B.transition W h hS y) = D.coord B.i (D.f W.i (W.O y)) := he.self_of_nhds
  have hd' (v : E3) : fderiv ℝ (D.coord B.i ∘ D.f W.i) (W.O y) (fderiv ℝ W.O y v) =
      fderiv ℝ B.O (B.transition W h hS y) (fderiv ℝ (B.transition W h hS) y v) :=
    DFunLike.congr_fun hd.symm v
  rw [← he',hd',hd',MetricConnection.frame_pairing (B.ortho _ hs.2.1),flatMetric_apply]

lemma transition_pos (C : MetricConnection g)
    (hR : ∀ i, ∀ x ∈ ball 0 3, RegularAt (R ∘ D.f i) x)
    (hy : y ∈ (B.transition W h hS).source) : 0 < (fderiv ℝ (B.transition W h hS) y).det := by
  have hs := B.transition_source W h hS hy
  let T := B.transition W h hS
  let J := (R ∘ D.f B.i) ∘ B.O
  let K := (R ∘ D.f W.i) ∘ W.O
  have he : J ∘ T =ᶠ[𝓝 y] K := by
    filter_upwards [T.open_source.eventually_mem hy] with x hx
    exact congrArg R ((B.param h hS).right_inv hx.2)
  have hj : DifferentiableAt ℝ J (T y) :=
    ((hR B.i _ (B.inside (B.O.map_source hs.2.1))).1.comp _ (B.regular _ hs.2.1).1).differentiableAt
      (by simp)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hj ((B.transition_smooth W h hS C hy).differentiableAt (by simp))] at he'
  have hd : (fderiv ℝ J (T y)).det * (fderiv ℝ T y).det = (fderiv ℝ K y).det := by
    rw [← he']
    exact (LinearMap.det_comp (fderiv ℝ J (T y)).toLinearMap (fderiv ℝ T y).toLinearMap).symm
  exact pos_of_mul_pos_right (hd.symm ▸ (show 0 < (fderiv ℝ K y).det from W.oriented _ hs.1))
    (B.oriented _ hs.2.1).le

theorem rotation (C : MetricConnection g)
    (hR : ∀ i, ∀ x ∈ ball 0 3, RegularAt (R ∘ D.f i) x)
    {u : P.Z} (hu : u ∈ (B.param h hS).target ∩ (W.param h hS).target) :
    ∃ Q : Ortho3, 0 < (asCLM Q).det ∧
      ∀ᶠ v in 𝓝 u, (B.param h hS).symm v = Q ((W.param h hS).symm v) := by
  have hy : (W.param h hS).symm u ∈ (B.transition W h hS).source := by
    refine ⟨(W.param h hS).map_target hu.2,?_⟩
    change W.param h hS ((W.param h hS).symm u) ∈ (B.param h hS).target
    rw [(W.param h hS).right_inv hu.2]
    exact hu.1
  obtain ⟨Q,hQ,he⟩ := FlatNormal.rotation
    (((B.transition W h hS).open_source.eventually_mem hy).mono fun _ hx =>
      ⟨B.transition_smooth W h hS C hx,B.transition_ortho W h hS C hx,
        B.transition_norm W h hS hx⟩) (B.transition_pos W h hS C hR hy)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [((W.param h hS).continuousAt_symm hu.2).eventually he,
    (W.param h hS).open_target.eventually_mem hu.2] with v hv hv'
  change (B.param h hS).symm (W.param h hS ((W.param h hS).symm v)) = _ at hv
  rwa [(W.param h hS).right_inv hv'] at hv

end Development
end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
