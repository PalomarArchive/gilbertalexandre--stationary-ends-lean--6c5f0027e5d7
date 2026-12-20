module

public import StationaryEnds.RiemannianAppendix.SurfaceGradientNorm

/-!
# Total tangential variation of a conformal factor

Integrate the Laplacian of the squared difference from any comparison
mean. A first-order Poincaré bound and the curvature bound yield a
scale invariant bound on the total variation by completing a square.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Surface

theorem variation_of_second_moment {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsFiniteMeasure σ] {q : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hq : Integrable q σ)
    (h₂ : Integrable (fun x => q x ^ 2) σ)
    (he : (∫ x, q x ^ 2 ∂σ) ≤ c * (∫ x, q x ∂σ)) :
    (∫ x, q x ∂σ) ≤ c * σ.real univ := by
  rcases hc.eq_or_lt with hc|hc
  · subst c
    rw [zero_mul] at he ⊢
    have hz := integral_nonneg (μ := σ) (f := fun x => q x ^ 2) (fun _ => sq_nonneg _)
    have h₀ := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (q x)) h₂).mp (le_antisymm he hz)
    have hv : q =ᵐ[σ] fun _ => (0:ℝ) := h₀.mono fun _ hx => sq_eq_zero_iff.mp hx
    rw [integral_congr_ae hv,integral_zero]
  have hi := (hq.const_mul (2*c))
  have hj := h₂.add (integrable_const (c^2))
  have hh := integral_mono hi hj (fun x => show 2*c*q x ≤ q x ^ 2 + c^2 by
    nlinarith [sq_nonneg (q x - c)])
  simp only [Pi.add_apply,integral_const_mul,integral_add h₂ (integrable_const _),
    integral_const,smul_eq_mul] at hh
  exact le_of_mul_le_mul_left (by nlinarith) hc

end Cut.Surface


open Blowdown Cut.Surface

namespace Cut.FaceAtlas

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w b d : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable [ProperSpace X] [PreconnectedSpace X]
variable {u : E3 → ℝ}
include B

omit [PreconnectedSpace X] in
theorem integrable_face {F : E3 → ℝ} (hF : ContinuousOn F (face Φ P)) :
    Integrable (fun x : face Φ P => F x.val) (A.area g) := by
  have := isCompact_iff_compactSpace.mp (compact B.scale P Φ)
  have := A.finite_area C.smooth.continuous
  exact (continuousOn_iff_continuous_domRestrict.mp hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [ProperSpace X] [PreconnectedSpace X] in
theorem metricGauss_continuous : ContinuousOn (metricGauss C (T.pull Φ)) (face Φ P) := by
  have hR := B.scale
  have h : ContinuousOn (intrinsic T C Φ) (face Φ P) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (curvature_continuous B.F B.scale B.regular)
  refine (h.div_const (R^2)).congr fun x _ => ?_
  change _ = R^2 * metricGauss C (T.pull Φ) x / R^2
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem laplace_zero (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x)
    {F : E3 → ℝ} (hF : ContinuousOn F (face Φ P))
    (he : ∀ x ∈ face Φ P, metricLaplace C (T.pull Φ) u x = F x) :
    (∫ x : face Φ P, F x.val ∂A.area g) = 0 := by
  have hR := B.scale
  have hd : ContinuousOn (fun x => density (g x) (normal (T.pull Φ)) x) (face Φ P) :=
    fun _ hx => (density_smooth C (unit_near B hx)).1.continuousAt.continuousWithinAt
  have hz := (A.metricBalance B).trace u hu
  have hv : (∫ x : face Φ P, density (g x.val) (normal (T.pull Φ)) x.val * F x.val
        ∂A.euclidean) = 0 := by
    refine Eq.trans ?_ hz
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [he _ x.property])
  have ht := A.transfer B (hd.mul hF) (continuousOn_const.mul hF)
    (h := fun x => R^2 * F x) (fun _ _ => mul_left_comm _ _ _)
  change (∫ x : face Φ P, density (g x.val) (normal (T.pull Φ)) x.val * F x.val
        ∂A.euclidean) = ∫ x : face Φ P, R^2 * F x.val ∂A.area g at ht
  rw [hv,integral_const_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by positivity)


theorem energy_identity (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x)
    (he : ∀ x ∈ face Φ P, metricLaplace C (T.pull Φ) u x = metricGauss C (T.pull Φ) x)
    (m : ℝ) :
    (∫ x : face Φ P, gradNorm C (T.pull Φ) u x.val ^ 2 ∂A.area g) =
      ∫ x : face Φ P, -((u x.val - m) * metricGauss C (T.pull Φ) x.val) ∂A.area g := by
  have hq := (metricLevel B).gradNorm_continuous _ _ (fun x hx =>
    (hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hh : ContinuousOn (fun x => (u x - m) * metricGauss C (T.pull Φ) x) (face Φ P) :=
    (ContinuousOn.sub (f := u) (g := fun _ => m) (fun x hx =>
      (hu x hx).continuousAt.continuousWithinAt) continuousOn_const).mul (metricGauss_continuous B)
  have hs (x) (hx : x ∈ face Φ P) : ContDiffAt ℝ 2 (fun z => (u z - m)^2) x :=
    ((hu x hx).sub contDiffAt_const).pow 2
  have hz := A.laplace_zero B hs (F := fun x =>
    2 * ((u x - m) * metricGauss C (T.pull Φ) x + gradNorm C (T.pull Φ) u x ^ 2))
    (continuousOn_const.mul (hh.add (hq.pow 2))) (fun x hx => by
      rw [shifted_laplace _ _ (hu x hx),he x hx])
  erw [integral_const_mul,integral_add (A.integrable_face B hh)
    (A.integrable_face B (hq.pow 2))] at hz
  rw [integral_neg]
  simp only [Pi.pow_apply] at hz
  linarith


theorem energy (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x)
    (he : ∀ x ∈ face Φ P, metricLaplace C (T.pull Φ) u x = metricGauss C (T.pull Φ) x)
    (hB : 0 ≤ b) (hD : 0 ≤ d)
    (hk : ∀ x ∈ face Φ P, |metricGauss C (T.pull Φ) x| ≤ d/R^2)
    (hp : ∃ m : ℝ, (∫ x : face Φ P, |u x.val - m| ∂A.area g) ≤
      b*R*(∫ x : face Φ P, gradNorm C (T.pull Φ) u x.val ∂A.area g)) :
    (∫ x : face Φ P, gradNorm C (T.pull Φ) u x.val ∂A.area g) ≤
      b*d/R*(A.area g).real univ := by
  obtain ⟨m,hp⟩ := hp
  have := A.finite_area C.smooth.continuous
  have hR := B.scale
  have hq := (metricLevel B).gradNorm_continuous _ _ (fun x hx =>
    (hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine variation_of_second_moment (by positivity) (A.integrable_face B hq)
    (A.integrable_face B (hq.pow 2)) ?_
  rw [A.energy_identity B hu he m]
  have hm : ContinuousOn (fun x => u x - m) (face Φ P) :=
    (show ContinuousOn u (face Φ P) from fun x hx =>
      (hu x hx).continuousAt.continuousWithinAt).sub continuousOn_const
  have h₁ := (A.integrable_face B (hm.mul (metricGauss_continuous B))).neg
  have h₂ := (A.integrable_face B hm.abs).const_mul (d/R^2)
  refine (integral_mono h₁ h₂ (fun x => ?_)).trans ?_
  · exact (neg_le_abs _).trans ((abs_mul _ _).le.trans ((mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (hk _ x.property) (abs_nonneg _))))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ d/R^2)).trans_eq ?_
  field_simp

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
