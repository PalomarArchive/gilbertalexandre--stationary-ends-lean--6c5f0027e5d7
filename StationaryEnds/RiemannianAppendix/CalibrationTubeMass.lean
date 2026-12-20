module

public import StationaryEnds.RiemannianAppendix.CalibrationCollarProjection
public import StationaryEnds.RiemannianAppendix.SideRegion
public import StationaryEnds.RiemannianAppendix.CalibrationMass

/-!
# Upper Jacobian of a regular collar

Control the logarithmic derivative on both sides. The physical collar
volume is at most a uniform constant times cut radius cubed times
normalized area.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Real

section FlowBound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyConnectedSpace X] {μ : Measure X} {o : X} {R a D w L : ℝ}
    {C : RegularCut o R a D w} (B : Collars μ C L)
    (hw : 0 < w) (hD : 0 < D) (hL : 0 < L) (hR : 0 < R)
include hw hD hL hR

def tubeFactor (D w L : ℝ) :=
  (2 * width w) * (cost D w * exp (divBound D w L * width w))

omit hw hD hL hR in
theorem tubeFactor_pos (hw : 0 < w) (hD : 0 < D) (L : ℝ) : 0 < tubeFactor D w L := by
  have := width_pos hw
  have := cost_pos hD hw
  unfold tubeFactor
  positivity

theorem density_upper {x : X} (hx : x ∈ frontier C.core) {s : ℝ} (hs : |s| ≤ width w) :
    B.J x s ≤ cost D w * exp (divBound D w L * width w) := by
  let I := Icc (-width w) (width w)
  let d := fun y => (B.h y 0 0 + B.h y 1 1 - B.h y 2 2) / C.q y ^ 2
  let f := fun s => log (B.J x s)
  have hd : ∀ t ∈ I, HasDerivAt f (d (B.H t x)) t := by
    intro t ht
    have hpos := B.positive x hx t (abs_le.mpr ht)
    have h := (B.evolve x hx t (abs_le.mpr ht)).log hpos.ne'
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at h
  have hbound : ∀ t ∈ I, ‖deriv f t‖ ≤ divBound D w L := by
    intro t ht
    rw [(hd t ht).deriv,Real.norm_eq_abs]
    apply B.divergence hw hD hL
    rw [B.face_level hw hR hx (abs_le.mpr ht),add_sub_cancel_left]
    exact (abs_le.mpr ht).trans ((min_le_left _ _).trans (by linarith))
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (width_pos hw).le)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hbound (abs_le.mp hs) h₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,zero_sub,abs_neg] at hh
  have hd' : 0 ≤ divBound D w L := by unfold divBound; positivity
  have hb : f s - f 0 ≤ divBound D w L * width w :=
    (le_abs_self _).trans (by
      rw [abs_sub_comm]
      exact hh.trans (mul_le_mul_of_nonneg_left hs hd'))
  have hb' := Real.exp_le_exp.mpr hb
  unfold f at hb'
  have hpos := B.positive x hx 0 (abs_le.mpr h₀)
  rw [Real.exp_sub, Real.exp_log (B.positive x hx s hs), Real.exp_log hpos,
    div_le_iff₀ hpos, B.initial x hx, mul_comm] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_right
    (Collars.gradient hw hD (x := x) (C := C)
      (by rw [C.boundary hR hx,sub_self,abs_zero]; positivity)).2 (exp_pos _).le)

theorem tube_upper (P : Side C.core) :
    μ.real (B.tube P) / R^3 ≤ tubeFactor D w L * (B.T P).measure := by
  have : IsFiniteMeasure ((B.T P).product w) := by unfold Face.product; infer_instance
  have he : ∀ᵐ z ∂(B.T P).product w, z.1 ∈ Icc (-width w) (width w) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hi := integral_mono_ae (B.integrable P)
    (integrable_const (cost D w * exp (divBound D w L * width w)))
    (he.mono fun z hz => density_upper B hw hD hL hR
      (P.frontier_subset (C.closed hR) ((B.T P).mem z.2)) (abs_le.mpr hz))
  rw [integral_const,smul_eq_mul,(B.T P).product_size hw] at hi
  rw [B.change]
  exact hi.trans_eq (by unfold tubeFactor; ring)

end FlowBound

open Blowdown MetricConnection Truncation GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X}


def faceWidth (D w L : ℝ) := min (windowSize D w L) 1

theorem faceWidth_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < faceWidth D w L := lt_min (window_pos hD hw hL) one_pos

theorem narrow (Q : Controls g Φ D L) (hne : J.P ≠ J.E.main J.k)
    [CompactSpace (J.face none).Point]
    (ht : Metric.diam (univ : Set (J.face none).Point) ≤ faceWidth D w L) :
    Narrow (closure J.P.U) (J.zone none) o (decade n J.k)
      (faceWidth D w L * decade n J.k) := by
  let B := J.face none
  have hR := decade_pos n J.k
  refine ⟨J.E.compact_side J.k J.P hne, crosses C h Q.length _,
    fun _ hx => (far_region J hx).le,?_,mul_pos (faceWidth_pos Q.D_pos hw Q.L_pos) hR,
    mul_le_of_le_one_left hR.le (min_le_right _ _),?_,?_,?_⟩
  · rw [frontier_side]
    exact fun _ hx => (J.outer_zone none (J.on_face (i := none) hx)).le
  · rw [frontier_side]
    exact J.P.boundary ((A.T J.k).connected hR).nonempty
  · rw [frontier_side]
    intro p hp z hz
    let u : B.Point := ⟨Φ.symm p,by simpa using! hp⟩
    let v : B.Point := ⟨Φ.symm z,by simpa using! hz⟩
    have hu : Φ u.x = p := Φ.apply_symm_apply p
    have hv : Φ v.x = z := Φ.apply_symm_apply z
    rw [← hu,← hv,mul_comm]
    exact (B.ambient_distance u v).trans (mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem (isCompact_univ.isBounded) (mem_univ u) (mem_univ v)).trans ht)
      hR.le)
  · rw [frontier_side]
    intro p hp z hz
    have hd : dist p z ≤ 3*(windowSize D w L * decade n J.k) := hz.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
        (by norm_num))
    obtain ⟨he,hf⟩ := tube_data B Q (A.bounds J.k) hp hd
    exact ⟨(levelGap (A.T J.k) z,B.F.foot z),
      ⟨abs_le.mp (he.trans (half_le_self (width_pos hw).le)),hf⟩,tip B _⟩

/-- Normalized area of the incoming face. -/
def faceArea := ((A.A J.k J.P).area g).real univ

omit [BorelSpace X] [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem faceArea_nonneg : 0 ≤ faceArea J := measureReal_nonneg

def radialMass := ∫ x in closure J.P.U, Narrow.inverseWeight o x ∂μ

omit [BorelSpace X] [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem radialMass_nonneg : 0 ≤ radialMass J :=
  integral_nonneg (Narrow.weight_nonneg o)

theorem radialMass_le (Q : Controls g Φ D L) (hne : J.P ≠ J.E.main J.k)
    [CompactSpace (J.face none).Point]
    (ht : Metric.diam (univ : Set (J.face none).Point) ≤ faceWidth D w L)
    {M : ℝ} (hM : 0 < M)
    (hb : ∀ (S T : Set X) (a : ℝ), Narrow S T o (decade n J.k) a → μ T ≠ ⊤ →
      ∫ x in S, Narrow.inverseWeight o x ∂μ ≤ M * μ.real T / a^2) :
    radialMass J ≤ (M * tubeFactor D w L / (faceWidth D w L)^2) *
      decade n J.k * faceArea J := by
  have hR := decade_pos n J.k
  have hs := narrow J Q hne ht
  have he := hb _ _ _ hs (((J.face none).F.toFlow.tube_compact hR J.P).measure_lt_top.ne)
  have hu : μ.real (J.zone none) / (decade n J.k)^3 ≤ tubeFactor D w L * faceArea J :=
    tube_upper ((A.toCuts h hw).B J.k) hw Q.D_pos Q.L_pos hR J.P
  have hw' := faceWidth_pos Q.D_pos hw Q.L_pos
  refine he.trans ?_
  rw [mul_pow]
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hu) hM.le
  calc
    _ ≤ M * (tubeFactor D w L * faceArea J * (decade n J.k)^3) /
        (faceWidth D w L^2 * decade n J.k ^ 2) := div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp

end StationaryEnds.RiemannianAppendix.Cut.Calibration
