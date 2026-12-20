module

public import StationaryEnds.RiemannianAppendix.FiberScale

/-!
# Area versus vertical systole on a regular torus phase

The lower and upper gradient bounds and the covariant Hessian
estimate apply to local physical representatives of the phase. The
test loop may be rectifiable and its homology may be computed in
any angular chart.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Fiber

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {o : X} {K D w L : ℝ}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X} {μ : Measure X}

theorem systole (hK : 0 < K) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    ∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {R a : ℝ} {T : RegularCut o R a D w} {P : Side T.core} (B : MetricFace C Φ μ P)
      (A : FaceAtlas Φ P), T.Bounds C Φ L → ∀ Y Z : Angles Φ P, ∀ F : C(B.Point,Circle),
      ∀ (v : E3 → ℝ) (d : Stokes.Form E3) {M : ℝ}, 0 < M → diam (univ : Set B.Point) ≤ δ →
      Spin.SmoothPhase (Φ ⁻¹' frontier P.U) v d →
      (∀ x : B.Point, F x = (v x.x : Circle)) → (∀ z, (v (Z.u z) : Circle) = (z.1 : Circle)) →
      (∀ x, Φ x ∈ frontier P.U → ∀ u, Spin.Representative d x u →
        Calibration.Derivatives.Bounds C u x (K*M) R ∧
          M/K ≤ Surface.gradNorm C (fun y => T.t - T.pull Φ y) u x) →
      ∀ γ : RectLoop B.Point, γ.length ≤ δ → (Y.surface B).torus.cls γ ≠ 0 →
      winding F γ = 0 → M*R*(A.area g).real univ ≤ b*γ.length := by
  have hJ := curl_pos hK hD hw hL
  refine ⟨16*K^3,by positivity,threshold K (curlCost K D w L),threshold_pos hK hJ,?_⟩
  intro R a T P B A hb Y Z F v d M hM hd hs hf hz hu γ hl hγ hw'
  have h : Field C Z v d K M := ⟨hK,hM,hs,hz,hu⟩
  obtain ⟨H,h₁,h₂⟩ := h.coform B hD hL hb
  have h₃ := scale_bound hK hJ hM B.scale (diameter B h.base (mul_pos hK hM)) hd
  obtain ⟨m,hm,h₄⟩ := H.comparable h₃
  have h₅ := paired Z hK hJ hM B.scale hm (fun x => (h₄ x).2) h₂ h.base
  have h₆ := h₅.vertical B (mul_pos hK hM) (lip_pos hK hJ hM B.scale hm)
    F (fun z => (hf _).trans (hz z)) γ Y hγ hw'
  exact area_bound hK hJ hM B.scale hm h₆ hl
    (Coform.area Z B A B.scale h₁ (fun x => (h₄ x).1))

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
