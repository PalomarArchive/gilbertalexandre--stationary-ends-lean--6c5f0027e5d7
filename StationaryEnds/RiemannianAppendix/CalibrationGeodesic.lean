module

public import StationaryEnds.RiemannianAppendix.CalibrationSegments
public import StationaryEnds.Completeness.CalabiSupport

/-!
# Unit-speed local metric lines are smooth geodesics

Two short chords from a common point can be joined smoothly when
their lengths add. Repeating the no-corner argument prolongs the
initial ray through an arbitrary compact interval.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection StationaryEnds.Completeness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {x y : X}
  {a b c L : ℝ} {C : MetricConnection g}
  (h : Physical μ Φ g) (ha : LengthApprox Φ g)
include h ha

theorem chord (C : MetricConnection g) (hab : a < b) (hd : dist y x = b-a) :
    ∃ q u, C.UnitArc a b q u ∧ Φ (q a) = x ∧ Φ (q b) = y := by
  obtain ⟨A⟩ := Exponential.nonempty h C x
  obtain ⟨v,hv,he⟩ := A.reaches h ha y
  have hp : 0 < ‖v‖ := by linarith
  obtain ⟨hu,hu'⟩ := RadialMap.unit_vector hp
  refine ⟨_,_,A.shifted_unit_arc hu a b,?_,?_⟩
  · simp [Exponential.ray,A.base]
  · rw [Exponential.ray,← hd,he,hu']
    exact hv

theorem continue_ray {A : C.Exponential Φ x} {v : E3} (hv : ‖v‖ = 1)
    (hab : a < b) (hbc : b < c)
    (h₁ : dist y (Φ (A.ray v b)) = c-b) (h₂ : dist y (Φ (A.ray v a)) = c-a) :
    Φ (A.ray v c) = y := by
  obtain ⟨q,u,hc,hq,hq'⟩ := chord h ha C hbc h₁
  have hj : C.MinimizingJoin Φ a b c (A.ray v) (A.vel v) q u :=
    ⟨A.unit_arc hv _ _,hc,⟨hab,hbc⟩,(Φ.injective hq).symm,by rw [hq',h₂]⟩
  rw [((A.geodesic v b c).unique hc.toGeodesic hj.join (hj.no_corner h)).1
    (right_mem_Icc.mpr hbc.le),hq']

theorem initial_ray {A : C.Exponential Φ x} (p : ℝ → X) (h₀ : p 0 = x) {δ : ℝ}
    (hδ : 0 < δ) (he : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2*δ → dist (p b) (p a) = b-a) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0:ℝ) (2*δ), Φ (A.ray v t) = p t := by
  have hx (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (2*δ)) :
      ∃ w : E3, ‖w‖ = 1 ∧ Φ (A.ray w t) = p t := by
    obtain ⟨v,hv,hn⟩ := A.reaches h ha (p t)
    have htv : t = ‖v‖ := by rw [← hn,← h₀,he 0 t le_rfl ht.1.le ht.2,sub_zero]
    obtain ⟨hu,hu'⟩ := RadialMap.unit_vector (show 0 < ‖v‖ by rw [← htv]; exact ht.1)
    exact ⟨_,hu,by rw [Exponential.ray,htv,hu',hv,← htv]⟩
  obtain ⟨v,hv,hv'⟩ := hx δ ⟨hδ,by linarith⟩
  have hh (t : ℝ) (ht : t ∈ Ioc δ (2*δ)) : Φ (A.ray v t) = p t := by
    apply continue_ray h ha hv hδ ht.1
    · rw [hv',he _ _ hδ.le ht.1.le ht.2]
    · rw [Exponential.ray,zero_smul,A.base,← h₀,he _ _ le_rfl (hδ.trans ht.1).le ht.2]
  have hmin : (2*δ) • v ∈ (A.radialMap h (A.reaches h ha)).short := by
    change dist (Φ (A.ray v (2*δ))) x = ‖(2*δ) • v‖
    rw [hh _ ⟨by linarith,le_rfl⟩,← h₀,he _ _ le_rfl (by positivity) le_rfl,
      sub_zero,norm_smul,hv,mul_one,Real.norm_of_nonneg (by positivity)]
  refine ⟨v,hv,fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl|ht₀
  · rw [Exponential.ray,zero_smul,A.base,h₀]
  rcases lt_trichotomy t δ with ht'|rfl|ht'
  · obtain ⟨w,hw,hw'⟩ := hx t ⟨ht₀,ht.2⟩
    have heq : Φ (A.ray w δ) = p δ := by
      apply continue_ray h ha hw ht₀ ht'
      · rw [hw',he _ _ ht₀.le ht'.le (by linarith)]
      · rw [Exponential.ray,zero_smul,A.base,← h₀,he _ _ le_rfl hδ.le (by linarith)]
    rw [A.unique_ray h (A.reaches h ha) hv hw ⟨hδ,by linarith⟩ hmin
      (Φ.injective (hv'.trans heq.symm)),hw']
  · exact hv'
  exact hh _ ⟨ht',ht.2⟩

theorem complete_ray (p : ℝ → X) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → b-a < ε → dist (p b) (p a) = b-a)
    (A : C.Exponential Φ (p 0)) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0:ℝ) L, Φ (A.ray v t) = p t := by
  let δ := min (L/2) (ε/3)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 2*δ ≤ L := by linarith [show δ ≤ L/2 from min_le_left _ _]
  have hs : 2*δ < ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨v,hv,hi⟩ := initial_ray (A := A) h ha p rfl hδ
    (fun a b h₁ h₂ h₃ => he a b h₁ h₂ (h₃.trans hd) (by linarith))
  have hind (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) L) (htn : t ≤ 2*δ+n*δ) :
      Φ (A.ray v t) = p t := by
    induction n generalizing t with
    | zero => exact hi t ⟨ht.1,by simpa using htn⟩
    | succ n ih =>
      rw [Nat.cast_succ] at htn
      by_cases hsmall : t ≤ 2*δ
      · exact hi t ⟨ht.1,hsmall⟩
      have ha' := ih (t-2*δ) ⟨by linarith,by linarith [ht.2]⟩ (by linarith)
      have hb' := ih (t-δ) ⟨by linarith,by linarith [ht.2]⟩ (by linarith)
      apply continue_ray h ha hv (a := t-2*δ) (b := t-δ) (by linarith) (by linarith)
      · rw [hb',he _ _ (by linarith) (by linarith) ht.2 (by linarith)]
      rw [ha',he _ _ (by linarith) (by linarith) ht.2 (by linarith)]
  obtain ⟨n,hn⟩ := exists_nat_gt (L/δ)
  rw [div_lt_iff₀ hδ] at hn
  exact ⟨v,hv,fun t ht => hind n t ht (by linarith [ht.2])⟩

theorem local_comparison (C : MetricConnection g) (p : ℝ → X) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε)
    (he : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → b-a < ε → dist (p b) (p a) = b-a) :
    ∃ A : ComparisonArc C, (∀ t ∈ Icc (0:ℝ) 1, Φ (A.q t) = p (t*L)) ∧
      ∀ t, g (A.q t) (A.u t) (A.u t) = L^2 := by
  obtain ⟨P⟩ := Exponential.nonempty h C (p 0)
  obtain ⟨v,hv,hq⟩ := complete_ray h ha p hL hε he P
  let V := L • v
  obtain ⟨B,hB⟩ := C.exists_orthonormal (P.ray V 0)
  have hu := P.geodesic V 0 1
  obtain ⟨W,_,hw,ho⟩ := transport_exists hu zero_le_one hB
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t • V) := contDiff_id.smul contDiff_const
  let A : ComparisonArc C :=
    ⟨P.ray V,P.vel V,W,P.smooth.comp hs,
      ((P.smooth.fderiv_right (m := ∞) (by simp)).comp hs).clm_apply contDiff_const,hu,hw,ho⟩
  refine ⟨A,fun t ht => ?_,fun t => (P.speed V t).trans ?_⟩
  · change Φ (P.F (t • L • v)) = _
    rw [smul_smul]
    exact hq _ ⟨mul_nonneg ht.1 hL.le,mul_le_of_le_one_left hL.le ht.2⟩
  simp [V,norm_smul,hv,Real.norm_of_nonneg hL.le]

end StationaryEnds.RiemannianAppendix.Cut.Calibration
