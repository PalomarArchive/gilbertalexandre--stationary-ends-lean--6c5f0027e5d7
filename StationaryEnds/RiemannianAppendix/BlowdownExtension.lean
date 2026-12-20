module

public import StationaryEnds.RiemannianAppendix.PointedDisks
public import StationaryEnds.RiemannianAppendix.BlowdownSlice
public import StationaryEnds.RiemannianAppendix.BlowdownRadiusSmooth

/-!
# Complete extension of each interior disk metric

A smooth cutoff joins the limiting chart metric to the Euclidean
metric away from the chart. Uniform coercivity gives global finite-time
bounds for geodesic position and velocity and hence a smooth endpoint.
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

open MetricConnection

namespace Extension

variable {g : E3 → Bil3} (C : MetricConnection g)

include C in
lemma velocity (h : ∀ x : E3, 7 ≤ ‖x‖ → g x = flatMetric) :
    ∃ M ≥ (1:ℝ), ∀ x v : E3, ‖v‖ ≤ M * normAt g (x,v) := by
  obtain ⟨M,hm,hv⟩ := C.velocity_bound (isCompact_closedBall (0:E3) 7)
  refine ⟨max 1 M, le_max_left _ _,fun x v => ?_⟩
  by_cases hx : 7 ≤ ‖x‖
  · rw [normAt,h x hx,flatMetric_apply,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have hu : x ∈ closedBall 0 7 := by
    rw [mem_closedBall,dist_zero_right]
    exact (not_le.mp hx).le
  exact (hv _ hu v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

lemma local_bounds (h : ∀ x : E3, 7 ≤ ‖x‖ → g x = flatMetric) :
    Evolutions.LocalBounds C.spray 1 := by
  obtain ⟨M,hM,hv⟩ := velocity C h
  intro p
  let A := closedBall p 1
  have ha : IsCompact A := isCompact_closedBall _ _
  obtain ⟨L,hL⟩ := ha.exists_bound_of_continuousOn C.continuous_normAt.continuousOn
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hl : 0 ≤ L := (Real.sqrt_nonneg _).trans
    ((le_abs_self _).trans (hL p (mem_closedBall_self zero_le_one)))
  have hr : 0 ≤ R := (norm_nonneg _).trans (hR p (mem_closedBall_self zero_le_one))
  refine ⟨A, closedBall_mem_nhds _ one_pos, R + M * L + 1, ?_, ?_⟩
  · exact fun z hz => ((hR z hz).trans (le_add_of_nonneg_right
      (mul_nonneg hm hl))).trans_lt (lt_add_one _)
  intro z hz t ht y hy hd
  have hg := C.geodesic_of_spray hd
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(y s).2‖ ≤ M * L := by
    apply (hv (y s).1 (y s).2).trans
    apply mul_le_mul_of_nonneg_left _ hm
    have hu : normAt g (y s) = normAt g z := by
      rw [← hy]
      exact congrArg Real.sqrt (hg.speed hs (left_mem_Icc.mpr ht.1))
    exact hu.trans_le ((le_abs_self _).trans (hL z hz))

  have hy' : ‖(y t).1 - (y 0).1‖ ≤ M * L := by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e,sub_self,norm_zero]
      positivity
    have hh := distance_flat (γ := fun s => (y s).1)
      (fun s hs => (hg.tangent s hs).continuousAt.continuousWithinAt)
      e (mul_nonneg hm hl) (fun s hs =>
        ⟨_,hg.tangent s (Ioo_subset_Icc_self hs),hb s (Ioo_subset_Icc_self hs)⟩)
    exact hh.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have h₁ : ‖(y 0).1‖ ≤ R := by rw [hy]; exact (norm_fst_le z).trans (hR z hz)
  rw [Prod.norm_def]
  exact (max_le (by linarith [norm_le_norm_sub_add (y t).1 (y 0).1])
    ((hb _ (right_mem_Icc.mpr ht.1)).trans (le_add_of_nonneg_left hr))).trans_lt
    (lt_add_one _)

lemma endpoint (h : ∀ x : E3, 7 ≤ ‖x‖ → g x = flatMetric) :
    Nonempty (Endpoint C) := by
  obtain ⟨Y,hy,hd,hs⟩ := Evolutions.smooth_solution_of_local_bounds zero_le_one C.spray_smooth
    (local_bounds C h)
  refine ⟨⟨fun z => (Y z 1).1,(hs 1 (right_mem_Icc.mpr zero_le_one)).fst,?_⟩⟩
  intro x v
  exact ⟨_,_,C.geodesic_of_spray (hd (x,v)),congrArg Prod.fst (hy (x,v)),
    congrArg Prod.snd (hy (x,v)),rfl⟩

def cut : ContDiffBump (0:E3) := ⟨6,7,by norm_num, by norm_num⟩

def metric (H : E3 → Bil3) (x : E3) := cut x • H x + (1 - cut x) • flatMetric

lemma inside (H : E3 → Bil3) {x : E3} (hx : ‖x‖ ≤ 6) : metric H x = H x := by
  have h : cut x = 1 :=
    cut.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hx)
  simp [metric,h]

lemma outside (H : E3 → Bil3) (x : E3) (hx : 7 ≤ ‖x‖) : metric H x = flatMetric := by
  have h : cut x = 0 := cut.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  simp [metric,h]

lemma smooth {H : E3 → Bil3} (hs : ContDiffOn ℝ ∞ H (ball 0 8)) :
    ContDiff ℝ ∞ (metric H) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 7 < ‖x‖
  · apply (contDiffAt_const (c:=flatMetric)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact outside H y hy.le
  have hu : x ∈ ball (0:E3) 8 := by
    rw [mem_ball,dist_zero_right]
    linarith
  have ha : ContDiff ℝ ∞ cut := cut.contDiff
  exact (ha.contDiffAt.smul (hs.contDiffAt (isOpen_ball.mem_nhds hu))).add
    ((contDiffAt_const.sub ha.contDiffAt).smul contDiffAt_const)

end Extension

namespace Disks
open Extension

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

lemma symmetric (C : MetricConnection g) (i : Fin D.m) {x : E3}
    (hx : x ∈ closedBall 0 8) (v w : E3) : D.H i x v w = D.H i x w v := by
  have hc (v w : E3) : Continuous (fun B : Bil3 => B v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have h := (D.chart i).metric.tendsto_at (x := x) (by rwa [D.domain])
  refine tendsto_nhds_unique_of_eventuallyEq (((hc v w).tendsto _).comp h)
    (((hc w v).tendsto _).comp h) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,scaledPullback_apply]
  rw [C.symm]

def connection (C : MetricConnection g) (i : Fin D.m) :
    MetricConnection (Extension.metric (D.H i)) := by
  apply MetricConnection.leviCivita (Extension.smooth (D.smooth C.smooth i))
  · intro x v w
    by_cases hx : 7 ≤ ‖x‖
    · rw [outside _ _ hx,flatMetric_apply,flatMetric_apply,real_inner_comm]
    have hu : x ∈ closedBall 0 8 := by rw [mem_closedBall,dist_zero_right]; linarith
    simp only [Extension.metric,add_apply,smul_apply,
      D.symmetric C i hu v w,flatMetric_apply]
    rw [real_inner_comm]
  intro x v hv
  have h : 0 < flatMetric v v := by rw [flatMetric_apply,real_inner_self_eq_norm_sq]; positivity
  by_cases hx : 7 ≤ ‖x‖
  · rwa [outside _ _ hx]
  have hu : x ∈ closedBall 0 8 := by rw [mem_closedBall,dist_zero_right]; linarith
  simp only [Extension.metric,add_apply,smul_apply,smul_eq_mul]
  rcases (Extension.cut.le_one (x:=x)).eq_or_lt with he | he
  · simpa [he] using D.positive i hu v hv
  exact add_pos_of_nonneg_of_pos (mul_nonneg Extension.cut.nonneg (D.positive i hu v hv).le)
    (mul_pos (sub_pos.mpr he) h)

def endpoint (C : MetricConnection g) (i : Fin D.m) : (D.connection C i).Endpoint :=
  Classical.choice (Extension.endpoint _ (Extension.outside _))

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
