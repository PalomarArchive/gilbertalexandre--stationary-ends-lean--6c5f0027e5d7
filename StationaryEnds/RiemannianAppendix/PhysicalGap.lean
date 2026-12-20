module

public import StationaryEnds.RiemannianAppendix.TotalCurvature
public import StationaryEnds.RiemannianAppendix.DegreeSurface
public import StationaryEnds.RiemannianAppendix.DirectNoncollapse
public import StationaryEnds.RiemannianAppendix.CurvatureCharts

/-!
# Curvature gap for the ordinary level surfaces

Regularity of the smoothing, the signed normal-chart formula and
the Gauss map degree supply the curvature gap independently of the
topology or size of the cut.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

variable [ProperSpace X] [PreconnectedSpace X]

include B in
theorem FaceAtlas.quantized :
    ∃ m : ℤ, (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g)
      = (m:ℝ) * (4*π) := by
  rw [← A.integral_gauss B]
  exact (FaceAtlas.embedded B).quantized (A.normal_charts B) (A.stokes B)

theorem curvature_gap (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :
    CurvatureGap C Φ μ o := by
  intro R a D w T P B A h
  obtain ⟨m,hm⟩ := A.quantized B
  rw [hm] at h ⊢
  have hp : 0 < 4*π := by positivity
  rw [abs_mul,abs_of_pos hp] at h
  have he : |(m:ℝ)| < 1 := lt_of_mul_lt_mul_right (h.trans_eq (one_mul _).symm) hp.le
  have ht : |m| < 1 := by exact_mod_cast he
  have hz : m = 0 := by have := abs_lt.mp ht; omega
  simp [hz]


variable [NoncompactSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {r₀ : ℝ}

theorem positive_of_periods {J : CurvatureTower C} (hd : J.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (HG : EndNormals μ o r₀) (hc : ZeroTori C Φ μ o)
    (hn : ∀ σ : Averages X, DetectionTheory C h o r₀ σ)
    (hp : ∀ σ : Averages X, ShortSurvival C h o r₀ σ) :
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) := by
  obtain ⟨a,ha',_,σ,D,hD,hu⟩ := hd.smoothing h ha
  obtain ⟨M,hM,hκ⟩ := CurvatureTower.section_bound hd
  exact positive_of_survival hd h ha hr G HG ha' hD hu hM hκ
    (curvature_gap _ _ _ _) hc (hn σ) (hp σ)

end Cut

end StationaryEnds.RiemannianAppendix
