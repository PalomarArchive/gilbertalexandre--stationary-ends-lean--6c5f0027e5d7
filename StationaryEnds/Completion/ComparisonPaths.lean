module

public import StationaryEnds.Completion.ComparisonMetric

/-!
# Intrinsic length on an open domain

Distances are infima in the extended nonnegative reals. This allows
disconnected domains. No arbitrary value is assigned to pairs with no
joining curve.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open MeasureTheory
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 7

def density (g : Point → Form) (u : ℝ → Point) (t : ℝ) :=
  √(g (u t) (deriv u t) (deriv u t))

def length (g : Point → Form) (u : ℝ → Point) :=
  ∫ t in (0:ℝ)..1, density g u t

structure Arc (U : Set Point) (x y : Point) (u : ℝ → Point) : Prop where
  c1 : ContDiff ℝ 1 u
  start : u 0 = x
  finish : u 1 = y
  stays : MapsTo u Time U

def distance (g : Point → Form) (U : Set Point) (x y : Point) : ℝ≥0∞ :=
  ⨅ (u : ℝ → Point) (_ : Arc U x y u), ENNReal.ofReal (length g u)

variable {U : Set Point} {g : Point → Form} {u : ℝ → Point} {x y : Point} {r : ℝ}

theorem distance_lt (hr : 0 < r) :
    distance g U x y < ENNReal.ofReal r ↔
      ∃ u, Arc U x y u ∧ length g u < r := by
  simp only [distance,iInf_lt_iff,ENNReal.ofReal_lt_ofReal_iff hr,exists_prop]

theorem length_nonneg (g : Point → Form) (u : ℝ → Point) : 0 ≤ length g u :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

theorem Arc.density_cont (h : Arc U x y u) (hg : ContinuousOn g U) :
    ContinuousOn (density g u) Time := by
  have ht := hg.comp h.c1.continuous.continuousOn h.stays
  have hv : ContinuousOn (deriv u) Time :=
    (contDiff_one_iff_deriv.mp h.c1).2.continuousOn
  exact ((ht.clm_apply hv).clm_apply hv).sqrt

theorem Arc.displacement (h : Arc U x y u) (hg : ContinuousOn g U)
    {t L : ℝ} (hL : 0 ≤ L) (ht : t ∈ Time)
    (hm : ∀ s ∈ Icc 0 t, ‖deriv u s‖ ≤ L * density g u s) :
    dist (u t) x ≤ L * length g u := by
  have hd := (contDiff_one_iff_deriv.mp h.c1).2
  have hc := h.density_cont hg
  have hsub : Icc 0 t ⊆ Time := Icc_subset_Icc le_rfl ht.2
  have hi : IntervalIntegrable (density g u) volume 0 t := (hc.mono hsub).intervalIntegrable_of_Icc ht.1
  rw [dist_eq_norm,←h.start,
    ←intervalIntegral.integral_deriv_eq_sub (fun s _ => h.c1.differentiable (by simp) s)
      (hd.intervalIntegrable 0 t)]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    ((intervalIntegral.integral_mono_on ht.1 (hd.norm.intervalIntegrable 0 t)
      (hi.const_mul L) hm).trans ?_)
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (hc.intervalIntegrable_of_Icc zero_le_one)) hL

variable {z : Point}

theorem Arc.barrier (h : Arc U x y u) (hg : ContinuousOn g U)
    {L : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hB : ∀ w ∈ closedBall z r, ∀ v, ‖v‖ ≤ L * √(g w v v))
    (hx : dist x z < r/2) (hl : length g u < r/2 / L) :
    ∀ t ∈ Time, dist (u t) z < r := by
  intro t ht
  by_contra! hn
  let S := {s : ℝ | dist (u s) z = r}
  have hc := h.c1.continuous.dist (continuous_const (y := z))
  have hk : IsCompact (Time ∩ S) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have he {v : ℝ} (hv : 0 ≤ v) (hb : r ≤ dist (u v) z) :
      ∃ s ∈ Icc 0 v, dist (u s) z = r :=
    intermediate_value_Icc hv hc.continuousOn
      (show r ∈ Icc (dist (u 0) z) (dist (u v) z) from
        ⟨by rw [h.start]; linarith,hb⟩)
  obtain ⟨s,hs,hs'⟩ := he ht.1 hn
  obtain ⟨a,⟨ha,ha'⟩,ha₀⟩ := hk.exists_isLeast ⟨s,⟨hs.1,hs.2.trans ht.2⟩,hs'⟩
  have hbound (v) (hv : v ∈ Icc 0 a) : u v ∈ closedBall z r := by
    rw [mem_closedBall]
    by_contra! hn'
    obtain ⟨b,hb,hb'⟩ := he hv.1 hn'.le
    have hab := ha₀ (show b ∈ Time ∩ S from ⟨⟨hb.1,hb.2.trans (hv.2.trans ha.2)⟩,hb'⟩)
    have hba := le_antisymm hb.2 (hv.2.trans hab)
    exact hn'.ne (by rw [←hba,hb'])
  have hh := h.displacement hg hL.le ha (fun v hv => hB _ (hbound v hv) _)
  change dist (u a) z = r at ha'
  linarith [dist_triangle (u a) x z,(lt_div_iff₀ hL).mp hl]

theorem local_barrier (h : ∀ᶠ x in 𝓝 z, Regular g x) (hg : ContinuousOn g U)
    {P : Point → Prop} (hp : ∀ᶠ x in 𝓝 z, P x) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 z, ∀ {y u}, Arc U x y u →
      length g u < ε → ∀ t ∈ Time, P (u t) := by
  obtain ⟨L,hL,hB⟩ := uniform_lower h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hB.and hp)
  let a := r / 2
  have ha : 0 < a := by unfold a; positivity
  have ht : closedBall z a ⊆ ball z r := closedBall_subset_ball (by unfold a; linarith)
  refine ⟨a/2/L,by positivity,?_⟩
  filter_upwards [ball_mem_nhds z (half_pos ha)] with x hx
  intro y u hu hu' t ht'
  have hd := hu.barrier hg hL ha (fun w hw => (hb (ht hw)).1) hx hu' t ht'
  exact (hb (ht (ball_subset_closedBall hd))).2

theorem near_point (h : ∀ᶠ x in 𝓝 z, Regular g x) (hg : ContinuousOn g U)
    {P : Point → Prop} (hp : ∀ᶠ x in 𝓝 z, P x) :
    ∃ ε > 0, ∀ y, distance g U z y < ENNReal.ofReal ε → P y := by
  obtain ⟨ε,hε,he⟩ := local_barrier h hg hp
  refine ⟨ε,hε,fun y hy => ?_⟩
  obtain ⟨u,hu,hl⟩ := (distance_lt hε).mp hy
  rw [←hu.finish]
  exact he.self_of_nhds hu hl 1 (right_mem_Icc.mpr zero_le_one)

end StationaryEnds.Comparison.LocalDistance
