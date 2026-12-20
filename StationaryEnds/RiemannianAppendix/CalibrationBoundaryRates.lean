module

public import StationaryEnds.RiemannianAppendix.CalibrationNormalShift

/-!
# Nonvanishing on the incoming torus

Integrating the shifted speed along short face routes transfers a
pointwise tangential derivative to an upper bound for all periods.
The lower bound on the optimal Lipschitz constant forces submersion.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Calibration.Derivatives MetricConnection Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {R a D w L M K b : ℝ}
    {T : RegularCut o R a D w} {P : Side T.core}
    {g : E3 → Bil3} {C : MetricConnection g} {B : MetricFace C Φ μ P}
    {u v : E3 → ℝ} {d : Stokes.Form E3}


structure FaceBounds (B : MetricFace C Φ μ P) (v : E3 → ℝ) (d : Stokes.Form E3) (M : ℝ) :
    Prop where
  smooth : Spin.SmoothPhase (Φ ⁻¹' frontier P.U) v d
  nonneg : 0 ≤ M
  derivatives : ∀ x, Φ x ∈ frontier P.U → ∀ u, Spin.Representative d x u →
    Bounds C u x M R

namespace FaceBounds

variable (H : FaceBounds B v d M) (Q : Truncation.Controls g Φ D L) (hb : T.Bounds C Φ L)

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
include H in
theorem lift {x : E3} (hx : Φ x ∈ frontier P.U) :
    ∃ u, Spin.Representative d x u ∧ Bounds C u x M R := by
  obtain ⟨u,hu,he⟩ := H.smooth x hx
  have h : Spin.Representative d x u := ⟨hu,he.mono fun _ h => h.2⟩
  exact ⟨u,h,H.derivatives x hx u h⟩

include Q hb H in
theorem shifted_distance (hb' : |b| ≤ M * R * (10*D/w))
    {p q : B.Point} {u' : E3 → ℝ}
    (hp : Spin.Representative d p.x u) (hq : Spin.Representative d q.x u') :
    Real.sqrt (C.gradientSq (tilted u' (threshold T Φ) b) q.x) ≤
      Real.sqrt (C.gradientSq (tilted u (threshold T Φ) b) p.x) +
        speedFactor D w L * M * dist p q := by
  let D' := tilt d (threshold T Φ) b
  have h₁ := tilt_lift hp (threshold_smooth B p.mem) b
  have h₂ := tilt_lift hq (threshold_smooth B q.mem) b
  refine le_of_tendsto_of_tendsto' (speed_limit C h₂)
    ((speed_limit C h₁).add_const (speedFactor D w L * M * dist p q)) ?_
  intro n
  have hR := B.scale
  have hm := H.nonneg
  have hs := speedFactor_pos Q.D_pos B.regular Q.L_pos
  have he := face_control B (f := speed C D' (regSize n))
    (A := speedFactor D w L * M / R) (by positivity)
    (fun hr => real_route C hr (fun x hx => by
      obtain ⟨w',hw',hh⟩ := H.lift hx
      exact ⟨(speed_smooth C (tilt_lift hw' (threshold_smooth B hx) b)
        (regSize_pos n)).differentiableAt (by simp),
        tilted_speed_bound B hb hb' hx hw' hh (regSize_pos n)⟩)) q p
  rw [Real.dist_eq,dist_comm q p,
    show speedFactor D w L * M / R * (dist p q * R) =
      speedFactor D w L * M * dist p q from by field_simp] at he
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans he)

variable [CompactSpace B.Point]

include Q hb H in
theorem face_lipschitz (p : B.Point) (hp : Spin.Representative d p.x u)
    (s t : B.Point) :
    dist (v s.x : Circle) (v t.x : Circle) ≤
      (Surface.gradNorm C (threshold T Φ) u p.x +
        speedFactor D w L * M * diam (univ : Set B.Point)) * (dist s t * R) := by
  have hs := speedFactor_pos Q.D_pos B.regular Q.L_pos
  have hm := H.nonneg
  let b := ratio C d (threshold T Φ) p.x
  have hb' := ratio_bound B Q.D_pos p.mem hp (H.derivatives _ p.mem _ hp)
  let A := Surface.gradNorm C (threshold T Φ) u p.x +
    speedFactor D w L * M * diam (univ : Set B.Point)
  have hA : 0 ≤ A := add_nonneg (Surface.gradNorm_nonneg _ _ _ _)
    (mul_nonneg (mul_nonneg hs.le hm) diam_nonneg)
  refine face_control B (f := fun x => (v x : Circle)) (A := A) hA ?_ s t
  intro x₁ x₂ l hr
  apply circle_route C (f := fun x => (v x : Circle)) (A := A) hr
  intro x hx
  obtain ⟨f,hf,he⟩ := H.smooth x hx
  have hq : Spin.Representative d x f := ⟨hf,he.mono fun _ h => h.2⟩
  let q : B.Point := ⟨x,hx⟩
  have hl := shifted_distance H Q hb hb' (p := p) (q := q) (u := u) (u' := f) hp hq
  rw [tilted_gradient C hp (threshold_smooth B p.mem) (threshold_positive B p.mem)] at hl
  refine ⟨tilted f (threshold T Φ) b,
    (tilt_lift hq (threshold_smooth B hx) b).1.differentiableAt (by simp),?_,fun y => ?_⟩
  · filter_upwards [he] with z hz hz'
    rw [tilted,threshold_zero B hz',mul_zero,sub_zero]
    exact hz.1
  · refine (phase_pair C (tilted f (threshold T Φ) b) x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    unfold A
    refine hl.trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p) (mem_univ q)) (by positivity)

include Q hb H in
theorem bound_rates (p : B.Point) (hp : Spin.Representative d p.x u)
    {F : C(B.Point,Circle)} (w' : C(B.Point,ℝ))
    (he : ∀ x : B.Point, adjusted F w' x = (v x.x : Circle)) :
    optimum F ≤ (Surface.gradNorm C (threshold T Φ) u p.x +
      speedFactor D w L * M * diam (univ : Set B.Point)) * R := by
  have hs := speedFactor_pos Q.D_pos B.regular Q.L_pos
  have hm := H.nonneg
  have hR := B.scale
  apply optimum_le_adjustment p w'
    (mul_nonneg (add_nonneg (Surface.gradNorm_nonneg _ _ _ _) (mul_nonneg (mul_nonneg hs.le hm) diam_nonneg)) hR.le)
  intro x y
  rw [he,he]
  exact (H.face_lipschitz Q hb p hp x y).trans_eq (by ring)

def thresholdSize (K D w L : ℝ) := 1/(2*K*speedFactor D w L)

theorem thresholdSize_pos (hK : 0 < K) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < thresholdSize K D w L := by
  have hs := speedFactor_pos hD hw hL
  unfold thresholdSize
  positivity

include Q hb H in
theorem lower {F : C(B.Point,Circle)} (w' : C(B.Point,ℝ))
    (he : ∀ x : B.Point, adjusted F w' x = (v x.x : Circle)) (hK : 0 < K)
    (hF : M*R ≤ K*optimum F)
    (hd : diam (univ : Set B.Point) ≤ thresholdSize K D w L)
    {x : E3} (hx : Φ x ∈ frontier P.U) (hu : Spin.Representative d x u) :
    M/(2*K) ≤ Surface.gradNorm C (threshold T Φ) u x := by
  let p : B.Point := ⟨x,hx⟩
  have hR := B.scale
  have hm := H.nonneg
  have hs := speedFactor_pos Q.D_pos B.regular Q.L_pos
  have hq := hF.trans (mul_le_mul_of_nonneg_left (H.bound_rates Q hb p hu w' he) hK.le)
  rw [←mul_assoc] at hq
  have hq' := (mul_le_mul_iff_left₀ hR).mp hq
  have ht := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ K*(speedFactor D w L*M))
  rw [thresholdSize,show K*(speedFactor D w L*M)*(1/(2*K*speedFactor D w L)) =
    M/2 from by field_simp] at ht
  change M/(2*K) ≤ Surface.gradNorm C (threshold T Φ) u p.x
  rw [div_le_iff₀' (by positivity)]
  linarith

end FaceBounds

end StationaryEnds.RiemannianAppendix.Cut.Calibration
