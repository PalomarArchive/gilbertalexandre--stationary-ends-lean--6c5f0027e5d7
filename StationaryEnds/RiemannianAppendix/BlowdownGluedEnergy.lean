module

public import StationaryEnds.RiemannianAppendix.BlowdownGluedCut

/-!
# Ernst energy vanishes on the limiting annulus

The same radial cutoff is pulled back into all physical charts. Its
Ricci contraction vanishes uniformly at the rescaled order. Testing
the physical equations then rules out positive energy on any patch.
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

variable {x : E3} {r : ℝ} {B : ContDiffBump r} {C : MetricConnection g}

lemma local_ricci (hS : Tendsto S atTop atTop) (h : D.Rigid C)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hz : D.radius i x ∈ band)
    (B : ContDiffBump r) :
    Tendsto (fun q => S q.1^4 * C.ricci (G.patch i q.1 q.2)
      (C.gradient (G.test B q.1) (G.patch i q.1 q.2))) (around x) (𝓝 0) := by
  have hb : ContDiff ℝ ∞ B := B.contDiff
  have hr : ContDiffAt ℝ ∞ (B ∘ D.radius i) x := hb.contDiffAt.comp x (h.smooth i x hx)
  have hd := ((hr.fderiv_right (m:=∞) (by simp)).continuousAt.tendsto).comp
    (show Tendsto Prod.snd (around x) (𝓝 x) from tendsto_snd)
  have hv := raised_limit ((D.connection C i).pos x) ((G.extension_jet C i).tendsto hx) hd
  have ht := G.ricci_limit C hS i hx hv hv
  rw [MetricConnection.ricciPair_self,h.test_ricci hS hx i hb] at ht
  have hz' : ∀ᶠ y in 𝓝 x, D.radius i y ∈ band :=
    (h.smooth i x hx).continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
  apply ht.congr'
  filter_upwards [G.regular hS i hx,tendsto_fst.eventually G.inj,
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop 0)),
    tendsto_snd.eventually hz',tendsto_snd.eventually
      (isOpen_ball.mem_nhds hx)] with q hq hi hs hv' hu
  have he := G.test_local B hi i hu hv'
  have hs' := smooth_from_comp hq.self_of_nhds
    ((hb.contDiffAt.comp q.2 (h.smooth i q.2 hu)).congr_of_eventuallyEq he)
  have hm := raised_pullback C hs hq.self_of_nhds (hs'.differentiableAt (by simp))
  rw [he.fderiv_eq] at hm
  simp only [Function.comp_apply] at *
  rw [MetricConnection.ricciPair_self,hm,Gaussian.ricci_scale]

lemma uniform_ricci (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (h : D.Rigid C)
    (hB : closedBall r B.rOut ⊆ band) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ x ∈ G.supportPatch B n, S n^4 * C.ricci x
      (C.gradient (G.test B n) x) ≤ b^2 := by
  suffices hh : ∀ᶠ n in atTop, ∀ z ∈ zone P B, S n^4 * C.ricci (G.U n z)
      (C.gradient (G.test B n) (G.U n z)) ≤ b^2 by
    filter_upwards [hh] with n hn
    rintro _ ⟨z,hz,rfl⟩
    exact hn _ hz
  apply compact_uniform (zone_compact P B)
  intro z hz
  obtain ⟨i,x,hx,rfl⟩ := small_coords D (band_glue (hB hz))
  apply transfer hg hS i hx (Q:=fun n z => S n^4 * C.ricci (G.U n z)
    (C.gradient (G.test B n) (G.U n z)) ≤ b^2)
  exact ((G.local_ricci hS h i hx (hB hz) B).eventually
    (gt_mem_nhds (pow_pos hb 2))).mono fun _ h' => le_of_lt h'

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ}

def tests (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (h : D.Rigid C)
    (hal : AlignedNormals μ o r₀) (hB : closedBall r B.rOut ⊆ band) :
    EnergyTests μ Φ C S where
  K := G.supportPatch B
  f := G.test B
  mass := G.patch_volume hal hS hB
  test := G.test_smooth hg hS h hB
  small _ hb := G.uniform_ricci hg hS h hB hb

lemma covers_center (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (h : D.Rigid C) (hal : AlignedNormals μ o r₀)
    (i : Fin D.m) (hx : x ∈ ball 0 4)
    {B : ContDiffBump (D.radius i x)} (hB : closedBall (D.radius i x) B.rOut ⊆ band) :
    (G.tests hg hS h hal hB).Covers (fun n y => G.patch i n (x+y)) := by
  have ht : Tendsto (fun q : ℕ × E3 => x+q.2) (around 0) (𝓝 x) := by
    simpa using (show Tendsto Prod.snd (around 0) (𝓝 (0:E3)) from tendsto_snd).const_add x
  have hu := (h.smooth i x hx).continuousAt.tendsto.comp ht
  filter_upwards [hu.eventually (closedBall_mem_nhds _ B.rIn_pos),
    tendsto_fst.eventually G.inj] with q hq hi
  have hh := closedBall_subset_closedBall B.rIn_lt_rOut.le hq
  refine ⟨⟨D.f i (x+q.2),hh,rfl⟩,?_⟩
  exact (G.test_at B hi (band_glue (hB hh))).trans (B.one_of_mem_closedBall hq)

lemma on_end (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (h : D.Rigid C) (hal : AlignedNormals μ o r₀)
    (hB : closedBall r B.rOut ⊆ band) {v w : E3 → ℝ}
    (he : ∀ᶠ y in ADM.infinity, StationaryAt (chartMetric g) v w y) :
    (G.tests hg hS h hal hB).OnEnd v w := by
  filter_upwards [G.exterior hS he] with n hn
  rintro _ ⟨z,hz,rfl⟩
  exact hn z (band_glue (hB hz))

include G in
theorem scalar_zero (hp : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (h : D.Rigid C) (hal : AlignedNormals μ o r₀)
    {v w : E3 → ℝ} (he : ∀ᶠ y in ADM.infinity, StationaryAt (chartMetric g) v w y)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hz : D.radius i x ∈ band) :
    Scal (Extension.metric (D.H i)) x = 0 := by
  obtain ⟨d,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hz)
  let B : ContDiffBump (D.radius i x) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  have hB : closedBall (D.radius i x) B.rOut ⊆ band := hb
  have h₀ : 0 < density (D.H i (x+0)) := by
    have hh := Real.sqrt_pos_of_pos ((D.connection C i).gram_positive x).det_pos
    have hn : ‖x‖ ≤ 6 := by rw [mem_ball,dist_zero_right] at hx; linarith
    rw [Extension.inside _ hn] at hh
    rw [add_zero]; exact hh
  apply (G.tests hg hS h hal hB).zero (G.centered i hx) hp hS
    (G.on_end hg hS h hal hB he) (G.covers_center hg hS h hal i hx hB) h₀
  have ht : Tendsto (fun q : ℕ × E3 => (q.1,x+q.2)) (around 0) (around x) := by
    apply tendsto_fst.prodMk
    simpa only [add_zero,around] using (show Tendsto Prod.snd (around 0) (𝓝 (0:E3)) from tendsto_snd).const_add x
  exact (G.energy_limit C hS he i hx hz).comp ht

end Glued

end StationaryEnds.RiemannianAppendix.Blowdown
