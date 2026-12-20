module

public import StationaryEnds.Completeness.TubeGeodesic
public import StationaryEnds.Completeness.RadialSegments

/-!
# A complete extension preserving minimality

Add the square of the differential of a height function. Its height
vanishes near the time axis and is constant outside the coordinate
region. A short curve starting on the axis cannot leave that region.
The modified model therefore controls the original distance up to
any prescribed finite scale.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Geometry

def wall (g : E3 → Bil3) (ψ : E3 → ℝ) (v : E3) : Bil3 :=
  g v + (fderiv ℝ ψ v).smulRight (fderiv ℝ ψ v)

lemma wall_apply (g : E3 → Bil3) (ψ : E3 → ℝ) (x v w : E3) :
    wall g ψ x v w = g x v w + fderiv ℝ ψ x v * fderiv ℝ ψ x w := rfl

variable {ψ : E3 → ℝ}

lemma wall_dominates (g : E3 → Bil3) (ψ : E3 → ℝ) (v w : E3) :
    g v w w ≤ wall g ψ v w w := by
  rw [wall_apply]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

def wallConnection (C : MetricConnection g) (hs : ContDiff ℝ ∞ ψ) :
    MetricConnection (wall g ψ) := by
  refine leviCivita ?_ ?_ ?_
  · refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
    simp_rw [wall_apply]
    have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hs.fderiv_right (by simp)
    exact ((C.smooth.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hd.clm_apply contDiff_const).mul (hd.clm_apply contDiff_const))
  · intro x v w
    rw [wall_apply,wall_apply,C.symm,mul_comm]
  exact fun x v hv => (C.pos x v hv).trans_le (wall_dominates _ _ _ _)

lemma wall_coercive (h : Coercive g) (ψ : E3 → ℝ) : Coercive (wall g ψ) := by
  obtain ⟨M,hM,hm⟩ := h
  exact ⟨M,hM,fun x v => (hm x v).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (wall_dominates g ψ x v)) hM)⟩

lemma wall_agrees (h : ψ =ᶠ[𝓝 v] 0) : wall g ψ =ᶠ[𝓝 v] g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have he := (hasFDerivAt_const (0:ℝ) y (𝕜 := ℝ)).congr_of_eventuallyEq hy
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  simp [wall_apply,he.fderiv]

lemma wall_height (C : MetricConnection g) (hs : ContDiff ℝ ∞ ψ)
    (hab : a ≤ b) (hq : IndexForm.Admissible a b q u) :
    ψ (q b) - ψ (q a) ≤ ∫ t in a..b, speed (wall g ψ) q u t := by
  let f := fun t => fderiv ℝ ψ (q t) (u t)
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (ψ ∘ q) (f t) t := by
    rw [uIcc_of_le hab] at ht
    exact (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (hq.1 _ ht)
  have hc : ContinuousOn q (Icc a b) := fun _ ht => (hq.1 _ ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable f volume a b :=
    (((hs.continuous_fderiv (by simp)).comp_continuousOn hc).clm_apply hq.2).intervalIntegrable_of_Icc hab
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm.le.trans ?_
  apply intervalIntegral.integral_mono_on hab hi (speed_integrable (wallConnection C hs).smooth.continuous hab hq)
  intro t _
  have hn : 0 ≤ g (q t) (u t) (u t) := by
    by_cases h : u t = 0
    · simp [h]
    exact (C.pos _ _ h).le
  rw [speed,wall_apply]
  exact (le_abs_self (f t)).trans ((Real.sqrt_sq_eq_abs (f t)).symm.le.trans
    (Real.sqrt_le_sqrt ((sq _).le.trans (le_add_of_nonneg_left hn))))

lemma height_exists {K U : Set E3} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) (R : ℝ) :
    ∃ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ v ∈ K, ψ =ᶠ[𝓝 v] 0) ∧ ∀ w ∉ U, ψ w = R := by
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between hK hU h
  obtain ⟨f,hf,_,hc,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hL.isClosed h₂
  refine ⟨fun v => R * (1-f v),contDiff_const.mul (contDiff_const.sub hf),?_,?_⟩
  · intro v hv
    filter_upwards [mem_interior_iff_mem_nhds.mp (h₁ hv)] with x hx
    simp [(he x).mp hx]
  intro w hw
  have hz : f w = 0 := Function.notMem_support.mp (by rwa [hc])
  simp [hz]

variable [T2Space X] [PreconnectedSpace X] {D : Core A}

lemma wall_compare (C : MetricConnection g) (hs : ContDiff ℝ ∞ ψ)
    (hv : ψ v = 0) {R : ℝ} (hh : ∀ w ∉ regularRegion G D F g, ψ w = R) (w : E3) :
    min R (G.distance D (F w) (F v)) ≤ modelDist (wallConnection C hs) w v := by
  let C' := wallConnection C hs
  rw [modelDist_comm]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,u,hq,h₀,h₁,hl⟩ := approximates C' (chart C' v) (chart C' w)
    _ (lt_add_of_pos_right _ hε)
  have ha : q 0 = v := (chart C').injective h₀
  have hb : q 1 = w := (chart C').injective h₁
  apply le_trans _ hl.le
  by_cases he : R ≤ ∫ t in (0:ℝ)..1, speed (wall g ψ) q u t
  · exact (min_le_left _ _).trans he
  have hm : MapsTo q (Icc (0:ℝ) 1) (regularRegion G D F g) := by
    intro t ht
    by_contra hn
    have hsub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hp := wall_height C hs ht.1
      (show IndexForm.Admissible 0 t q u from ⟨fun _ h => hq.1 _ (hsub h),hq.2.mono hsub⟩)
    rw [ha,hv,hh _ hn,sub_zero] at hp
    apply he
    exact hp.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => speed_nonneg _ _ _ _) (speed_integrable C'.smooth.continuous zero_le_one hq))
  have hp := dominates_path C zero_le_one hq hm
  rw [ha,hb] at hp
  refine (min_le_right _ _).trans (hp.trans (intervalIntegral.integral_mono_on zero_le_one
    (speed_integrable C.smooth.continuous zero_le_one hq)
    (speed_integrable C'.smooth.continuous zero_le_one hq) fun t _ => ?_))
  exact Real.sqrt_le_sqrt (wall_dominates _ _ _ _)

variable {p : ℝ → Point G D}

theorem UnitArc.preserving_tube (h : UnitArc p (Icc a b)) (hab : a < b)
    (hn : ∀ t ∈ Icc a b, p t ≠ base G D) (R : ℝ) :
    ∃ (F : E3 → X) (g : E3 → Bil3) (C : MetricConnection g), Tube F C p a b ∧
      ∀ t ∈ Icc a b, ∀ w, min R (G.distance D (F w) (F (axis t))) ≤ modelDist C w (axis t) := by
  obtain ⟨F,hF⟩ := h.tube hab hn
  have hK := (isCompact_Icc (a := a) (b := b)).image smooth_axis.continuous
  obtain ⟨g,C,hc,hg⟩ := extend_chart G hK (F := F) (by
    rintro _ ⟨t,ht,rfl⟩
    exact (hF _ ht).1)
  have hw : axis '' Icc a b ⊆ regularRegion G D F g := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hg _ (mem_image_of_mem axis ht),?_⟩
    rw [(hF _ ht).2]
    exact (outside_iff _).mpr (hn _ ht)
  obtain ⟨ψ,hs,h₀,h₁⟩ := height_exists hK (open_region _ _ _ _) hw R
  refine ⟨F,_,wallConnection C hs,⟨hab,h,hn,?_,fun _ ht => (hF _ ht).2,wall_coercive hc ψ⟩,?_⟩
  · intro t ht
    have hm := mem_image_of_mem axis ht
    exact ⟨(hF _ ht).1,(wall_agrees (h₀ _ hm)).trans (hg _ hm).metric⟩
  intro t ht
  exact wall_compare C hs (h₀ _ (mem_image_of_mem axis ht)).self_of_nhds h₁

structure MinimizingTube (F : E3 → X) (C : MetricConnection g) (p : ℝ → Point G D)
    (a b : ℝ) : Prop extends Tube F C p a b where
  minimal : modelDist C (axis b) (axis a) = b-a
  upper : ∀ᶠ w in 𝓝 (axis b), G.distance D (F w) (F (axis a)) ≤ modelDist C w (axis a)

theorem UnitArc.minimizing_tube (h : UnitArc p (Icc a b)) (hab : a < b)
    (hn : ∀ t ∈ Icc a b, p t ≠ base G D) :
    ∃ (F : E3 → X) (g : E3 → Bil3) (C : MetricConnection g), MinimizingTube F C p a b := by
  obtain ⟨F,g,C,hT,hh⟩ := h.preserving_tube hab hn (b-a+1)
  have he : G.distance D (F (axis b)) (F (axis a)) = b-a := by
    rw [hT.distance (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le),
      abs_of_pos (sub_pos.mpr hab)]
  have hm := hh a (left_mem_Icc.mpr hab.le)
  have hc := (hT.agreement b (right_mem_Icc.mpr hab.le)).chart.continuous
  have hd := (continuous_distance G D (F (axis a))).continuousAt.comp hc
  have ht : ∀ᶠ w in 𝓝 (axis b), G.distance D (F w) (F (axis a)) ≤ modelDist C w (axis a) := by
    filter_upwards [hd.eventually (gt_mem_nhds (he.trans_lt (lt_add_one _)))] with w hw
    exact (min_eq_right (le_of_lt hw)).symm.le.trans (hm w)
  exact ⟨F,g,C,hT,(arc_distance (physical C) hT.geodesic hab.le).antisymm
    (he.symm.le.trans ht.self_of_nhds),ht⟩

end StationaryEnds.Completeness.Full
