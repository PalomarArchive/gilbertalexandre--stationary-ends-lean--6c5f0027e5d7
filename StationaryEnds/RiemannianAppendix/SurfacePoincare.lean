module

public import StationaryEnds.RiemannianAppendix.CollarOscillation
public import StationaryEnds.RiemannianAppendix.SlabBounds

/-!
# A uniform surface Poincaré bound without injectivity radius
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


namespace MetricFace

open Surface GradientFlow FaceAtlas Calibration

variable {L b r₀ : ℝ} {N : ℕ} {u : E3 → ℝ} (B : MetricFace C Φ μ P)
  (Q : Truncation.Controls g Φ D L)
  (hb : T.Bounds C Φ L) (hc : ExteriorNormals μ o r₀)
  (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
  (hr₀ : 0 ≤ r₀) (hbig : 2*r₀ < R)

def poincare (D w L : ℝ) (N : ℕ) :=
  N * (17:ℝ)^N * (16 * radius w L * stretchFactor D w L * tubeFactor D w L) /
    (2 * height D w (radius w L) * volumeDensity D w L)

theorem poincare_nonneg (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) (N : ℕ) :
    0 ≤ poincare D w L N := by
  have hr := radius_pos hw hL
  have hd := height_pos hD hw hr
  have hm := tubeFactor_pos hw hD L
  unfold poincare stretchFactor volumeDensity
  positivity

include Q hb hc hric hr₀ hbig

theorem surface_poincare (hn : AnnularNet o R (radius w L/2) N)
    (A : FaceAtlas Φ P) (Y : Collars μ T L) (hJ : Y.J = B.F.J)
    (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x) :
    ∃ m : ℝ, (∫ x : face Φ P, |u x.val-m| ∂A.area g) ≤
      poincare D w L N * R * (∫ x : face Φ P, gradNorm C (T.pull Φ) u x.val ∂A.area g) := by
  have hR := B.scale
  have hw := B.regular
  have hD := Q.D_pos
  have hL := Q.L_pos
  have hr := radius_pos hw hL
  have hd := height_pos hD hw hr
  have hf : ContinuousOn u (face Φ P) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hG := (metricLevel B).gradNorm_continuous _ _ (fun x hx =>
    (hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨m,hm⟩ := B.oscillation Q hb hc hric hr₀ hbig hn hu
  refine ⟨m,?_⟩
  have h₁ := (A.slab_bounds B.F hR hw hD hL Y hJ B.physical hd.le (min_le_left _ _)
    (f := fun x => |u x-m|) (hf.sub continuousOn_const).abs (fun _ _ => abs_nonneg _)).1
  have h₂ := (A.slab_bounds B.F hR hw hD hL Y hJ B.physical (width_pos hw).le le_rfl
    hG (fun _ _ => gradNorm_nonneg _ _ _ _)).2
  rw [B.F.slab_eq] at h₂
  rw [integral_const_mul] at hm
  have h₃ := h₁.trans (div_le_div_of_nonneg_right hm (pow_pos hR 3).le)
  have hs : 0 < stretchFactor D w L := exp_pos _
  have hden : 0 < 2 * height D w (radius w L) * volumeDensity D w L := by
    unfold volumeDensity
    positivity
  let K := N * (17:ℝ)^N * (16 * (radius w L * R) * stretchFactor D w L)
  have hk : 0 ≤ K := by unfold K; positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  refine h₃.trans (le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left h₂ hk) ?_))
  · exact le_of_eq (by unfold K; ring)
  · unfold poincare K
    rw [← mul_assoc (2 * height D w (radius w L) * volumeDensity D w L),
      ← mul_assoc (2 * height D w (radius w L) * volumeDensity D w L),mul_div_cancel₀ _ hden.ne']
    exact le_of_eq (by ring)

end MetricFace

end Cut

end StationaryEnds.RiemannianAppendix
