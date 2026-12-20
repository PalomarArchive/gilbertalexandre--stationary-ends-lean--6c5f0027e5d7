module

public import StationaryEnds.RiemannianAppendix.PointwiseTurn
public import StationaryEnds.RiemannianAppendix.AngularIntegral

/-!
# An aspect-ratio independent bound on the angular frame
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable [PreconnectedSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]


namespace Angles

open Surface MetricFace FaceAtlas Calibration

variable {L b r₀ : ℝ} {N : ℕ} {u : E3 → ℝ} (B : MetricFace C Φ μ P)
  (Q : Truncation.Controls g Φ D L)
  (hb : T.Bounds C Φ L) (hc : ExteriorNormals μ o r₀)
  (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
  (hr₀ : 0 ≤ r₀) (hbig : 2*r₀ < R)

variable [μ.IsOpenPosMeasure] (A : ∀ P : Side T.core, FaceAtlas Φ P)
  (ha : ∀ P, (A P).GaussBonnet C) (E : Angles Φ P) {M : Plane ≃L[ℝ] Plane}

def frameBound (D w L : ℝ) (N : ℕ) :=
  2 * poincare D w L N * secBound D w L + 9*L*cost D w

theorem frameBound_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) (N : ℕ) :
    0 < frameBound D w L N := by
  have := poincare_nonneg hD hw hL N
  have := cost_pos hD hw
  have := secBound_pos hL D w
  unfold frameBound
  positivity

include B Q hb hc hric hr₀ hbig A ha

theorem controlled (hn : AnnularNet o R (radius w L/2) N)
    (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x)
    (he : ∀ x ∈ face Φ P, metricLaplace C (T.pull Φ) u x = metricGauss C (T.pull Φ) x)
    (h : E.FlatGram g u M) : E.ControlledFrame C (frameBound D w L N) := by
  let d := gradNorm C (T.pull Φ) u
  let F := fun x => 2*R*d x + 9*L*cost D w
  have hR := B.scale
  have hD := Q.D_pos
  have hL := Q.L_pos
  have hd : ContinuousOn d (face Φ P) := (metricLevel B).gradNorm_continuous _ _ (fun x hx =>
    (hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hf : ContinuousOn F (face Φ P) := (hd.const_mul _).add continuousOn_const
  have hcomp : Continuous (fun z => F (E.u z)) :=
    hf.comp_continuous E.smooth.continuous (fun z => E.mem z)
  refine ⟨fun z => F (E.u z),fun z => add_nonneg
      (mul_nonneg (by positivity) (gradNorm_nonneg _ _ _ _))
      (mul_nonneg (by positivity) (cost_pos hD B.regular).le),
    (hcomp.mul (E.regular C)).continuousOn.integrableOn_compact isCompact_Icc,?_,?_⟩
  · have := (A P).finite_area C.smooth.continuous
    rw [← E.angular_integral B (A P) hf,← E.angular_total (A P) B]
    have hgrad := B.mean_gradient Q hb hc hric hr₀ hbig A ha hn hu he
    have hi := (A P).integrable_face B hd
    dsimp only [F,d]
    rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,smul_eq_mul,frameBound]
    refine (add_le_add (mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ 2*R)) le_rfl).trans_eq ?_
    field_simp
  · exact fun z v => E.turnRate_bound B hD hb h ((hu _ (E.mem z)).differentiableAt (by norm_num)) v

end Angles

end Cut

end StationaryEnds.RiemannianAppendix
