module

public import StationaryEnds.RiemannianAppendix.PointedDisks
public import StationaryEnds.RiemannianAppendix.BlowdownDistance
public import StationaryEnds.RiemannianAppendix.AsymptoticAscoli

/-!
# Quantitative prelimit disks

Metric bounds on a larger collar give intrinsic distance bounds, even
when a minimizing curve is a priori allowed to leave the chart. The
prelimit smoothness and derivative estimates also give the compactness
bounds for the sequence of metric coefficients.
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
    {r a : ℝ} {F : E3 → E3}

def unitDisk : Set E3 := closedBall 0 8
def diskCollar : Set E3 := closedBall 0 48

theorem disk_subset : unitDisk ⊆ diskCollar :=
  closedBall_subset_closedBall (by norm_num)

theorem zero_mem_disk : (0:E3) ∈ unitDisk := mem_closedBall_self (by norm_num)

/-- Smooth embedded disk with a quantitative collar. -/
structure DiskBound (g : E3 → Bil3) (r a : ℝ) (F : E3 → E3) : Prop where
  inj : InjOn F diskCollar
  maps : ∀ x ∈ diskCollar, ContDiffAt ℝ ∞ F x
  elliptic : ∀ x ∈ diskCollar, ∀ v,
    (1/2)*a^2*‖v‖^2 ≤ scaledPullback g r F x v v ∧
      scaledPullback g r F x v v ≤ 2*a^2*‖v‖^2

namespace DiskBound

variable (D : DiskBound g r a F) (hr : 0 < r) (ha : 0 < a)

include D hr ha in
theorem chart {R : ℝ} (hR : 0 < R) (h : R ≤ 24) :
    MetricChart g r F R (a/2) := by
  have hs : ball (0:E3) (2*R) ⊆ diskCollar :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨hR,hr,by positivity,D.inj.mono hs,fun _ hx => D.maps _ (hs hx),?_⟩
  intro x hx v
  refine le_trans ?_ (D.elliptic x (hs hx) v).1
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith

include D hr ha in
theorem local_lower (hg : UnitSegments Φ g)
    {x y : E3} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    (a/2)*dist x y ≤ distS Φ r F x y := by
  have hc := D.chart hr ha (R:=24) (by norm_num) le_rfl
  have hd : unitDisk ⊆ ball (0:E3) 24 := closedBall_subset_ball (by norm_num)
  rcases lt_or_ge (distS Φ r F x y) ((a/2)*(24-‖x‖)) with h|h
  · let L := (a/2) • ContinuousLinearMap.id ℝ E3
    have hb (u : E3) (hu : u ∈ closedBall (0:E3) 24) (v : E3) :
        ‖L v‖^2 ≤ (1:ℝ)^2 * scaledPullback g r F u v v := by
      simp only [L,smul_apply,ContinuousLinearMap.id_apply,norm_smul,
        Real.norm_of_nonneg (show 0 ≤ a/2 by positivity),mul_pow,one_pow,one_mul]
      exact hc.bound u (hc.collar hu) v
    have ht := hc.lower hg L zero_lt_one hb (hd hx) (hd hy) h
    rwa [dist_comm,dist_eq_norm,
      ← show ‖L (y-x)‖ = a/2 * ‖y-x‖ by
        simp only [L,smul_apply,ContinuousLinearMap.id_apply,norm_smul,
          Real.norm_of_nonneg (show 0 ≤ a/2 by positivity)],← one_mul (distS Φ r F x y)]
  · have hu : ‖x‖ ≤ 8 := by simpa [unitDisk] using hx
    have hv : ‖y‖ ≤ 8 := by simpa [unitDisk] using hy
    exact le_trans (mul_le_mul_of_nonneg_left (by
      rw [dist_eq_norm]
      linarith [norm_sub_le x y]) (by positivity)) h

include D hr ha in
theorem local_upper [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    {x y : E3} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    distS Φ r F x y ≤ (2*a)*dist x y := by
  have hc := D.chart hr ha (R:=8) (by norm_num) (by norm_num)
  rw [dist_comm,dist_eq_norm]
  refine hc.upper h (by positivity) ?_ hx hy
  intro u hu v
  exact (D.elliptic u (disk_subset hu) v).2.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (sq_nonneg _))

include D hr ha in
theorem covers (hg : UnitSegments Φ g) :
    ball (Φ (F 0)) (4*a*r) ⊆ (Φ ∘ F) '' unitDisk := by
  have hc := D.chart hr ha (R:=8) (by norm_num) (by norm_num)
  rw [show 4*a*r = a/2*8*r by ring]
  exact (hc.covers hg).trans (image_mono ball_subset_closedBall)

end DiskBound

/-- A finite family of physical charts at a common scale, indexed by
a net of the pointed limit. -/
structure Prelimit (P : PointedGH Φ o S p) (g : E3 → Bil3) where
  a : ℝ
  pos : 0 < a
  small : a ≤ 1/1000
  m : ℕ
  z : Fin m → P.Z
  adjacent : ∀ i, P.s (z i) ∈ diskBand
  cover : ∀ y, P.s y ∈ diskBand → ∃ i, dist y (z i) < a
  F : ℕ → Fin m → E3 → E3
  mark : ∀ᶠ n in atTop, ∀ i, Φ (F n i 0) = P.l n (z i)
  controls : ∀ᶠ n in atTop, ∀ i, DiskBound g (S n) a (F n i)
  jets : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i, ∀ y ∈ unitDisk,
    ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (F n i)) y‖ ≤ C
  buffer : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, ∀ y ∈ unitDisk,
    ∃ z, dist (Φ (F n i y)) (P.l n z) / S n < ε

namespace Prelimit

open Sampling

variable (A : Prelimit P g)

def metric (n : ℕ) (i : Fin A.m) := scaledPullback g (S n) (A.F n i)

theorem bounded_metric :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ i, MapsTo (A.metric n i) unitDisk (closedBall 0 M) := by
  obtain ⟨M,hM⟩ := A.jets 0
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn i x hx
  simpa only [metric,mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using hn i x hx

theorem uniform_metric (hg : ContDiff ℝ ∞ g) : RegularFamily unitDisk A.metric := by
  obtain ⟨M,hM⟩ := A.jets 1
  apply RegularFamily.of_lip (B:=max M 1) (by positivity)
  intro ε hε
  filter_upwards [A.controls,hM] with n hn hb i x hx y hy
  have hd (u) (hu : u ∈ unitDisk) : DifferentiableAt ℝ (A.metric n i) u :=
    (smooth_pullback hg ((hn i).maps u (disk_subset hu))).differentiableAt (by simp)
  have h' (u) (hu : u ∈ unitDisk) : ‖fderiv ℝ (A.metric n i) u‖ ≤ max M 1 := by
    exact (show ‖fderiv ℝ (A.metric n i) u‖ ≤ M by
      simpa only [metric,norm_iteratedFDeriv_one] using hb i u hu).trans (le_max_left _ _)
  rw [dist_eq_norm,dist_eq_norm]
  exact ((convex_closedBall (0:E3) 8).norm_image_sub_le_of_norm_fderiv_le
    hd h' hy hx).trans (le_add_of_nonneg_right hε.le)

end Prelimit

end StationaryEnds.RiemannianAppendix.Blowdown
