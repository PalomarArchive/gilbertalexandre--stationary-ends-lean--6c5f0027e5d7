module

public import StationaryEnds.RiemannianAppendix.BlowdownApproximation
public import StationaryEnds.RiemannianAppendix.BlowdownGerm
public import StationaryEnds.RiemannianAppendix.ExteriorVariations

/-!
# Both directions of radial travel in a measured limit

An inward normal starts at almost every point. For the outward
step, the uncovered mass of a window is negligible by saturation
of the two cubic volume limits. Every fixed neighborhood thus
contains a terminal point of the required contraction for large scales.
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

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

variable [MeasurableSpace X] {μ : Measure X} {r₀ v t s : ℝ}

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

private lemma vanishing_excess (hS : Tendsto S atTop atTop)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (r₀ : ℝ) {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    Tendsto (fun n => (μ.real (window o r₀ (l * (R * S n))) -
      l ^ 3 * μ.real (window o r₀ (R * S n))) / S n^3) atTop (𝓝 0) := by
  have hh := ((window_limit hvol r₀ (mul_pos hl hR)).sub
    ((window_limit hvol r₀ hR).const_mul (l^3))).comp hS
  rw [show v * (l*R)^3 - l^3 * (v * R^3) = 0 by ring] at hh
  simpa only [Function.comp_def,mul_assoc,← mul_div_assoc,← sub_div] using hh

omit [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma large_sample (hS : Tendsto S atTop atTop) (hb : P.Thick μ) (r₀ : ℝ)
    (i : Fin D.m) {y : E3} (hy : y ∈ closedBall 0 8)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ n in atTop, ∃ U : Set X,
      U ⊆ window o r₀ (32*S n) ∧ U ⊆ ball (Φ (D.F n i y)) (ε*S n) ∧
      b ≤ μ.real U / S n ^ 3 := by
  obtain ⟨δ,ν,hδ,hδ',hν,_,hv⟩ := hb
  let a := min δ ε
  have ha : 0 < a := lt_min hδ hε
  have h₁ : a ≤ ε := min_le_right _ _
  have h₂ : a ≤ 1/10000 := (min_le_left _ _).trans hδ'
  let z := D.f i y
  have hz : P.s z ∈ interiorBand := D.interior_band hS i hy
  refine ⟨ν * a^3,by positivity,?_⟩
  have hh := (P.radial_tendsto z).sub ((tendsto_const_nhds (x:=r₀)).div_atTop hS)
  rw [sub_zero] at hh
  filter_upwards [hS.eventually (eventually_gt_atTop 0),D.close _ (half_pos hε),hv,
    hh.eventually (lt_mem_nhds (show 1/30 < P.s z by linarith [hz.1])),
    hh.eventually (gt_mem_nhds (show P.s z < 31 by linarith [hz.2]))] with n hs hc hvn hl hu
  refine ⟨ball (P.l n z) (a*S n/100),?_,?_,?_⟩
  · intro x hx
    rw [mem_ball] at hx
    have he := abs_le.mp (abs_dist_sub_le x (P.l n z) o)
    have hh : a*S n ≤ (1/10000)*S n := mul_le_mul_of_nonneg_right h₂ hs.le
    rw [← sub_div,lt_div_iff₀ hs] at hl
    rw [← sub_div,div_lt_iff₀ hs] at hu
    refine ⟨mem_ball.mpr ?_,?_⟩
    · linarith [he.2]
    · rw [mem_closedBall]
      linarith [he.1]
  · intro x hx
    rw [mem_ball] at hx ⊢
    have hclose : dist (Φ (D.F n i y)) (P.l n z) < (ε/2)*S n :=
      (div_lt_iff₀ hs).mp (hc i y hy)
    rw [dist_comm] at hclose
    linarith [dist_triangle x (P.l n z) (Φ (D.F n i y)),
      mul_le_mul_of_nonneg_right h₁ hs.le,mul_pos hε hs]
  · rw [le_div_iff₀ (pow_pos hs 3),mul_assoc,← mul_pow]
    exact hvn z hz a ha (min_le_left _ _)

lemma matched_near (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (i : Fin D.m) {y : E3} (hy : y ∈ closedBall 0 8)
    (ht : 0 < t) (hs : 0 < s) (hne : t ≠ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ u ∈ ball (Φ (D.F n i y)) (ε*S n), ∃ w, Match o r₀ t s u w := by
  obtain ⟨b,hb',hu⟩ := D.large_sample hS hb r₀ i hy hε
  rcases lt_or_gt_of_ne hne with h | h
  · let l := t/s
    have hl : 0 < l := div_pos ht hs
    have hl' : l < 1 := (div_lt_one hs).mpr h
    obtain ⟨C,hc⟩ := hal l ⟨hl,hl'⟩
    have he := vanishing_excess hS hvol r₀ hl (by positivity : (0:ℝ)<32/l)
    filter_upwards [hu,hS.eventually (eventually_gt_atTop 0),he.eventually (gt_mem_nhds hb')]
      with n hn hₙ hlim
    obtain ⟨U,hU,hball,hbU⟩ := hn
    by_contra! hno
    have hw : U ⊆ window o r₀ (l * (32/l * S n)) := by
      rwa [← mul_assoc,mul_div_cancel₀ _ hl.ne']
    have hh := move_upper hl hl'.le C (empty_subset _) hw MeasurableSet.empty
      (fun z hz hU => False.elim ((hno _ (hball hU) z)
        (Match.normal C rfl ht hs hz (hc _ hz)).symm))
    rw [measureReal_empty,mul_zero,zero_add] at hh
    exact hlim.not_ge (hbU.trans (div_le_div_of_nonneg_right hh (by positivity)))
  let l := s/t
  have hl : 0 < l := div_pos hs ht
  obtain ⟨C,hc⟩ := hal l ⟨hl,(div_lt_one ht).mpr h⟩
  filter_upwards [hu,hS.eventually (eventually_gt_atTop 0)] with n hn hₙ
  obtain ⟨U,hU,hball,hbU⟩ := hn
  have hu' : 0 < μ.real U :=
    lt_of_lt_of_le (mul_pos hb' (pow_pos hₙ 3)) ((le_div_iff₀ (pow_pos hₙ 3)).mp hbU)
  have hn' : ¬ U ⊆ C.cut := fun h => (measure_mono_null h C.cut_null) |>
    fun hh => hu'.ne' (by simp [measureReal_def,hh])
  obtain ⟨u,huU,huc⟩ := not_subset.mp hn'
  have huz : u ∈ (closedBall o r₀)ᶜ \ C.cut := ⟨(hU huU).2,huc⟩
  exact ⟨u,hball huU,_,Match.normal C rfl hs ht huz (hc _ huz)⟩

lemma matching_sequence (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (i : Fin D.m) {y : E3} (hy : y ∈ closedBall 0 8)
    (ht : 0 < t) (hs : 0 < s) (hne : t ≠ s) :
    ∃ (σ : ℕ → ℕ) (u w : ℕ → X), Tendsto σ atTop atTop ∧
      (∀ n, Match o r₀ t s (u n) (w n)) ∧
      Tendsto (fun n => dist (u n) (Φ (D.F (σ n) i y)) / S (σ n)) atTop (𝓝 0) := by
  obtain ⟨ε,_,he⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hu (n : ℕ) : ∃ m ≥ n, ∃ u w, Match o r₀ t s u w ∧
      dist u (Φ (D.F m i y)) / S m < ε n ∧ 0 < S m := by
    obtain ⟨m,h₁,h₂,u,hu,w,hm⟩ := ((eventually_ge_atTop n).and
      ((hS.eventually (eventually_gt_atTop 0)).and
        (D.matched_near hS hb hvol hal i hy ht hs hne (he.1 n)))).exists
    exact ⟨m,h₁,u,w,hm,(div_lt_iff₀ h₂).mpr hu,h₂⟩
  choose σ hσ u w hm using hu
  refine ⟨σ,u,w,tendsto_atTop_mono hσ tendsto_id,fun n => (hm n).1,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he.2
    (fun n => div_nonneg dist_nonneg (hm n).2.2.le) (fun n => (hm n).2.1.le)

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
