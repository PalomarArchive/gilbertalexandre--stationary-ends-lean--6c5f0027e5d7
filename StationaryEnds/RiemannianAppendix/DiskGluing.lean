module

public import StationaryEnds.RiemannianAppendix.DiskBlending
public import StationaryEnds.RiemannianAppendix.DiskUniformity

/-!
# A single realization of the annular limit

The finite blend is injective on the whole middle annulus.
The marked point itself belongs to its image, with preimages
converging to the marked point of the limit.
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

theorem close_coords (i : Fin D.m) {z : P.Z} (hz : dist z (D.z i) < 2*D.a) :
    z ∈ D.f i '' closedBall 0 4 := by
  obtain ⟨x,hx,hx'⟩ := D.onto i (show z ∈ ball _ _ from
    mem_ball.mpr (hz.trans (by linarith [D.pos])))
  have h := D.lower i x hx 0 (mem_closedBall_self (by norm_num))
  rw [hx',D.center] at h
  exact ⟨x,mem_closedBall.mpr (le_of_mul_le_mul_left (by linarith :
    D.a/2 * dist x 0 ≤ D.a/2 * 4) (by linarith [D.pos])),hx'⟩

lemma glueBand_subset : glueBand ⊆ diskBand :=
  Icc_subset_Icc (by norm_num) (by norm_num)

namespace Consistent
variable {D} {U : ℕ → P.Z → E3}

theorem close_band (h : D.Consistent U) (hS : Tendsto S atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, P.s z ∈ glueBand → dist (Φ (U n z)) (P.l n z) / S n < ε := by
  filter_upwards [h.close hS hε] with n hn z hz
  obtain ⟨i,x,hx,rfl⟩ := D.small_coords (glueBand_subset hz)
  exact hn i x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))

theorem injective_band (h : D.Consistent U) (hS : Tendsto S atTop atTop) :
    ∀ᶠ n in atTop, InjOn (U n) (P.s ⁻¹' glueBand) := by
  have hp := D.pos
  have hi : ∀ᶠ n in atTop, ∀ i, InjOn (U n ∘ D.f i) (closedBall 0 4) :=
    eventually_all.mpr h.injective_chart
  filter_upwards [hi,h.close_band hS (by positivity : 0 < D.a/3),
    P.distortion (D.a/3) (by positivity),hS.eventually (eventually_gt_atTop 0)]
    with n hn hc hd hs z hz w hw he
  have hb := div_le_div_of_nonneg_right
    (dist_triangle_left (P.l n w) (P.l n z) (Φ (U n w))) hs.le
  rw [add_div,← he] at hb
  have hw' := hc w hw
  rw [← he] at hw'
  have hdist : dist w z < D.a := by
    linarith [hc z hz,(abs_lt.mp (hd w z)).1]
  obtain ⟨i,hz'⟩ := D.cover z (glueBand_subset hz)
  have hw'' := (dist_triangle w z (D.z i)).trans_lt (show dist w z + dist z (D.z i) < 2*D.a
    by linarith)
  obtain ⟨x,hx,rfl⟩ := D.close_coords i (hz'.trans (by linarith))
  obtain ⟨y,hy,rfl⟩ := D.close_coords i hw''
  exact congrArg _ (hn i hx hy he)

theorem pointed (h : D.Consistent U) (hg : ContDiff ℝ ∞ g)
    (hs : UnitSegments Φ g) (hS : Tendsto S atTop atTop) :
    ∃ y : ℕ → P.Z, Tendsto y atTop (𝓝 P.z₀) ∧ ∀ᶠ n in atTop, U n (y n) = p n := by
  obtain ⟨i,x,hx,hx'⟩ := D.small_coords (z := P.z₀) (by rw [P.unit]; norm_num [diskBand])
  have hv : closedBall (0:E3) 4 ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) ((ball_subset_ball
      (by norm_num : (2:ℝ) ≤ 4)).trans ball_subset_closedBall)
  obtain ⟨δ,hδ,hc⟩ := (h.chart hg i).local_cover hs hS D.pos
    (fun u hu v => (D.elliptic i u (closedBall_subset_closedBall
      (by norm_num : (4:ℝ) ≤ 8) hu) v).1) hv hv
  let Y := fun n => Function.invFunOn (U n ∘ D.f i) (closedBall 0 4) (p n)
  have hm : ∀ᶠ n in atTop, Y n ∈ closedBall 0 4 ∧ U n (D.f i (Y n)) = p n := by
    filter_upwards [hc,h.close hS hδ,hS.eventually (eventually_gt_atTop 0),
      h.injective_chart i] with n hn hl hp hi
    have hb := hl i x (mem_of_mem_nhds hv)
    rw [hx',P.pointed,dist_comm,div_lt_iff₀ hp,← hx'] at hb
    obtain ⟨u,hu,hu'⟩ := hn (mem_ball.mpr hb)
    have he : (U n ∘ D.f i) u = p n := Φ.injective hu'
    have hy : Y n = u := by
      dsimp [Y]
      rw [← he]
      exact hi.leftInvOn_invFunOn hu
    rw [hy]
    exact ⟨hu,he⟩
  refine ⟨fun n => D.f i (Y n),Metric.tendsto_nhds.mpr fun ε hε => ?_,hm.mono fun _ hh => hh.2⟩
  filter_upwards [hm,h.close hS (half_pos hε),P.distortion (ε/2) (half_pos hε)]
    with n hn hl hd
  have hb := hl i _ hn.1
  rw [hn.2,← P.pointed,dist_comm] at hb
  linarith [(abs_lt.mp (hd (D.f i (Y n)) P.z₀)).1]

def glued (h : D.Consistent U) (hg : ContDiff ℝ ∞ g)
    (hs : UnitSegments Φ g) (hS : Tendsto S atTop atTop) : Glued D where
  U := U
  inj := h.injective_band hS
  close _ hε := h.close_band hS hε
  pointed := h.pointed hg hs hS
  chart := h.chart hg
  domain _ := rfl
  bounded := h.bounded hg
  local_close _ hε := h.close hS hε

end Consistent

theorem glued (C : MetricConnection g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) :
    Nonempty (Glued D) := by
  obtain ⟨U,hU⟩ := D.blend_all C h hS
  exact ⟨Consistent.glued (D := D) hU C.smooth h hS⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
