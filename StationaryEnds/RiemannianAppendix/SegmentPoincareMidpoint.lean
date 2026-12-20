module

public import StationaryEnds.RiemannianAppendix.SegmentPoincareGradient

/-!
# A jointly measurable half-segment oscillation

For a pair of points in a fixed closed ball maximize the absolute
oscillation between the second endpoint and a midpoint. Compact
superlevel sets follow by projecting a closed relation on a compact
product. The argument requires no measurable choice of segments.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.SegmentPoincare

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x y z : X} {r t : ℝ}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {f G : X → ℝ}
  {v : E3}


variable {w : X} {p : X × X}

def candidates (x : X) (r : ℝ) (p : X × X) : Set X :=
  {w | p.1 ∈ closedBall x r ∧ p.2 ∈ closedBall x r ∧
    w ∈ closedBall x (2*r) ∧ Mid p.1 p.2 w}

def cost (x : X) (r : ℝ) (f : X → ℝ) (p : X × X) : ℝ≥0∞ :=
  ⨆ w ∈ candidates x r p, ENNReal.ofReal |f p.2 - f w|

lemma Mid.symm (h : Mid y z w) : Mid z y w := by
  refine ⟨?_,?_⟩
  · rw [dist_comm w,dist_comm y]
    exact h.2
  rw [dist_comm y,dist_comm y]
  exact h.1

lemma Mid.mem (h : Mid y z w) (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    w ∈ candidates x r (y,z) := by
  refine ⟨ball_subset_closedBall hy,ball_subset_closedBall hz,mem_closedBall.mpr ?_,h⟩
  linarith [dist_triangle w y x,dist_triangle z x y,mem_ball.mp hz,mem_ball.mp hy,
    mem_ball'.mp hy,h.1]

lemma cost_le {a : ℝ≥0∞} (h : ∀ w ∈ candidates x r p,
    ENNReal.ofReal |f p.2 - f w| ≤ a) : cost x r f p ≤ a :=
  iSup_le fun _ => iSup_le (h _)

lemma le_cost (f : X → ℝ) (h : w ∈ candidates x r p) :
    ENNReal.ofReal |f p.2 - f w| ≤ cost x r f p :=
  le_iSup_of_le w (le_iSup_of_le h le_rfl)

lemma oscillation_le_cost (F : RadialMap y) (hy : y ∈ ball x r) (hz : z ∈ ball x r)
    (f : X → ℝ) :
    ENNReal.ofReal |f y - f z| ≤ cost x r f (y,z) + cost x r f (z,y) := by
  obtain ⟨w,h₁,h₂⟩ := F.radial_midpoint z (dist z y/2)
    ⟨div_nonneg dist_nonneg zero_le_two,half_le_self dist_nonneg⟩
  have hm : Mid y z w := ⟨h₁,by linarith⟩
  refine le_trans ?_ (add_le_add (le_cost f (hm.mem hy hz)) (le_cost f (hm.symm.mem hz hy)))
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [abs_sub_comm (f w) (f z),add_comm] using abs_sub_le (f y) (f w) (f z))

variable [ProperSpace X]

lemma compact_candidates (x : X) (r : ℝ) (p : X × X) : IsCompact (candidates x r p) := by
  refine (isCompact_closedBall x (2*r)).of_isClosed_subset ?_ (fun _ h => h.2.2.1)
  exact (isClosed_const).inter (isClosed_const.inter (isClosed_closedBall.inter
    ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_eq (continuous_const.dist continuous_id) continuous_const))))

lemma at_least {a : ℝ≥0∞} (ha : 0 < a) (hr : 0 < r)
    (hf : ContinuousOn f (ball x (4*r))) :
    a ≤ cost x r f p ↔ ∃ w ∈ candidates x r p, a ≤ ENNReal.ofReal |f p.2 - f w| := by
  refine ⟨fun h => ?_,fun ⟨w,hw,ha'⟩ => ha'.trans (le_cost f hw)⟩
  have hs : (candidates x r p).Nonempty := by
    by_contra hn
    have h' : cost x r f p ≤ 0 := cost_le fun w hw => False.elim (hn ⟨w,hw⟩)
    exact ha.not_ge (h.trans h')
  have hc : ContinuousOn (fun w => ENNReal.ofReal |f p.2 - f w|) (candidates x r p) :=
    ENNReal.continuous_ofReal.comp_continuousOn <|
      (continuousOn_const.sub (hf.mono (t := candidates x r p) fun _ hw =>
        closedBall_subset_ball (by linarith : 2*r < 4*r) hw.2.2.1)).abs
  obtain ⟨w,hw,hm⟩ := (compact_candidates x r p).exists_isMaxOn hs hc
  exact ⟨w,hw,h.trans (cost_le (fun _ hu => hm hu))⟩

def graph (x : X) (r : ℝ) := {q : (X × X) × X | q.2 ∈ candidates x r q.1}

lemma compact_graph (x : X) (r : ℝ) : IsCompact (graph x r) := by
  have H := ((isCompact_closedBall x r).prod (isCompact_closedBall x r)).prod
    (isCompact_closedBall x (2*r))
  refine H.of_isClosed_subset ?_ (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩)
  exact (isClosed_closedBall.preimage continuous_fst.fst).inter
    ((isClosed_closedBall.preimage continuous_fst.snd).inter
      ((isClosed_closedBall.preimage continuous_snd).inter
        ((isClosed_eq (continuous_snd.dist continuous_fst.fst)
          ((continuous_fst.snd.dist continuous_fst.fst).div_const _)).inter
          (isClosed_eq (continuous_fst.snd.dist continuous_snd)
            ((continuous_fst.snd.dist continuous_fst.fst).div_const _)))))

lemma cost_upper (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) :
    UpperSemicontinuous (cost x r f) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  rcases eq_or_lt_of_le (show 0 ≤ a from bot_le) with he|ha
  · rw [← he,show cost x r f ⁻¹' Ici 0 = univ by ext; simp]
    exact isClosed_univ
  let F : (X × X) × X → ℝ≥0∞ := fun q => ENNReal.ofReal |f q.1.2 - f q.2|
  have h₁ : ContinuousOn (fun q : (X × X) × X => f q.1.2) (graph x r) :=
    hf.comp continuous_fst.snd.continuousOn
      (fun _ h => closedBall_subset_ball (by linarith : r < 4*r) h.2.1)
  have h₂ : ContinuousOn (fun q : (X × X) × X => f q.2) (graph x r) :=
    hf.comp continuous_snd.continuousOn
      (fun _ h => closedBall_subset_ball (by linarith : 2*r < 4*r) h.2.2.1)
  have hF : ContinuousOn F (graph x r) :=
    ENNReal.continuous_ofReal.comp_continuousOn (h₁.sub h₂).abs
  have hc := compact_graph x r
  have hk := hc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hc.isClosed
    (isClosed_Ici (a := a))) inter_subset_left
  have he : cost x r f ⁻¹' Ici a = Prod.fst '' (graph x r ∩ F ⁻¹' Ici a) := by
    ext p
    rw [mem_preimage,mem_Ici,at_least ha hr hf]
    constructor
    · rintro ⟨w,hw,hh⟩
      exact ⟨(p,w),⟨hw,hh⟩,rfl⟩
    rintro ⟨⟨p,w⟩,⟨hw,hh⟩,rfl⟩
    exact ⟨w,hw,hh⟩
  rw [he]
  exact (hk.image continuous_fst).isClosed

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

lemma cost_measurable (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) :
    Measurable (cost x r f) := (cost_upper hr hf).measurable

def major (x : X) (r : ℝ) (G : X → ℝ) :=
  (ball x (3*r)).indicator (fun z => ENNReal.ofReal (G z))

omit [ProperSpace X] in
lemma major_measurable (hr : 0 < r) (hG : ContinuousOn G (ball x (4*r))) :
    Measurable (major x r G) := by
  classical
  rw [major,← piecewise_eq_indicator]
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (hG.mono (ball_subset_ball (by linarith : 3*r ≤ 4*r)))).measurable_piecewise
      continuous_zero.continuousOn measurableSet_ball

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma major_ray (F : RadialMap y) (hy : y ∈ ball x r)
    (hv : v ∈ F.short) (hz : F.exp v ∈ ball x r)
    (hG : ContinuousOn G (ball x (4*r))) (hn : ∀ z ∈ ball x (4*r), 0 ≤ G z) :
    ENNReal.ofReal (∫ t in (1/2:ℝ)..1, G (F.exp (t • v))) =
      ∫⁻ t in Ioo (1/2:ℝ) 1, major x r G (F.exp (t • v)) := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hy)
  have hi : Icc (1/2:ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hu := ball_subset_ball (x := x) (show 3*r ≤ 4*r by linarith)
  have hh (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) := scaled_inside F hy hv hz (hi ht)
  have hc : ContinuousOn (fun t : ℝ => G (F.exp (t • v))) (Icc (1/2:ℝ) 1) :=
    hG.comp (F.cont.comp (continuous_id.smul continuous_const)).continuousOn
      (fun _ ht => hu (hh _ ht))
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioo (1/2:ℝ) 1)] fun t => G (F.exp (t • v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hn _ (hu (hh _ (Ioo_subset_Icc_self ht)))
  rw [intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self) h₀]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact (indicator_of_mem (hh t (Ioo_subset_Icc_self ht))
    (fun z => ENNReal.ofReal (G z))).symm

omit [BorelSpace X] in
lemma cost_ray (h : Physical μ Φ g) (hl : LengthApprox Φ g)
    (A : C.Exponential Φ y) (ha : A.Reaches)
    (hy : y ∈ ball x r) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ z ∈ ball x (4*r), 0 ≤ G z) (hu : UpperGradient C Φ x r f G)
    (hv : v ∈ (A.radialMap h ha).uncut) (hz : (A.radialMap h ha).exp v ∈ ball x r)
    (h₀ : 0 < ‖v‖) :
    cost x r f (y,(A.radialMap h ha).exp v) ≤ ENNReal.ofReal (2*r) *
      ∫⁻ t in Ioo (1/2:ℝ) 1, major x r G ((A.radialMap h ha).exp (t • v)) := by
  let F := A.radialMap h ha
  refine cost_le ?_
  intro w hw
  rw [midpoint_unique h A ha hl hv h₀ hw.2.2.2]
  have hs := F.uncut_short hv
  refine (ENNReal.ofReal_le_ofReal (radial_upper h A ha hy hu hs hz h₀)).trans ?_
  rw [ENNReal.ofReal_mul h₀.le,major_ray F hy hs hz hG hn]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_lt F hy hs hz).le) _

end StationaryEnds.RiemannianAppendix.SegmentPoincare
