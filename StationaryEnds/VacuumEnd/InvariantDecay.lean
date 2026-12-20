module

public import StationaryEnds.VacuumEnd.SliceCharges

/-!
# Scalar invariants at spatial infinity

The escape argument for Killing fields uses the limits of the lapse, the
rest curvature and the curvature of the stationary connection. Their decay
comes from the same compact profiles as the ADM calculation. All contractions
use the inverse of the rest metric itself.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

abbrev Coord := Fin 3 → ℝ
abbrev Coefficients := Coord → Matrix (Fin 3) (Fin 3) ℝ

/-- The rest metric `q = V⁻¹γ` in Cartesian coordinates. -/
noncomputable def observerMetric (ρ : ℝ) (U : Pot2) (x : Coord) : Matrix (Fin 3) (Fin 3) ℝ :=
  (undilV ρ U x)⁻¹ • undilGamma ρ U x

/-- Coordinate exterior derivative of a one-form. -/
noncomputable def shiftCurl (α : Coord → Coord) (x : Coord) (i j : Fin 3) : ℝ :=
  pd i (fun y => α y j) x - pd j (fun y => α y i) x

/-- Squared norm of the two-form `dα` with respect to `q`. -/
noncomputable def shiftCurlSq (q : Coefficients) (α : Coord → Coord) (x : Coord) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, ∑ a, ∑ b,
    (q x)⁻¹ i a * (q x)⁻¹ j b * shiftCurl α x i j * shiftCurl α x a b

/-- Squared norm of the (1,3) Riemann tensor of `q`. -/
noncomputable def restCurvatureSq (q : Coefficients) (x : Coord) : ℝ :=
  ∑ k, ∑ l, ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d,
    q x k a * (q x)⁻¹ l b * (q x)⁻¹ i c * (q x)⁻¹ j d *
      riemann q (fun z => (q z)⁻¹) k l i j x * riemann q (fun z => (q z)⁻¹) a b c d x

/-- Transfer a smooth scaled estimate to a coordinate derivative. -/
theorem Scaled.coord {p : ℕ} {f : Coord → ℝ}
    (h : Scaled p (fun y => f (WithLp.ofLp y))) (i : Fin 3) :
    Scaled (p + 1) (fun y => pd i f (WithLp.ofLp y)) := by
  apply (h.partial i).congr
  filter_upwards [h.smooth] with y hy
  have ha : HasFDerivAt f
      ((fderiv ℝ (fun z : E3 => f (WithLp.ofLp z)) y).comp toLpL) (WithLp.ofLp y) := by
    have ha' : HasFDerivAt (fun z : E3 => f (WithLp.ofLp z))
        (fderiv ℝ (fun z : E3 => f (WithLp.ofLp z)) y) (toLpL (WithLp.ofLp y)) := by
      rw [toLpL_apply, WithLp.toLp_ofLp]
      exact (hy.differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def, toLpL_apply, WithLp.ofLp_toLp] using
      ha'.comp (WithLp.ofLp y) toLpL.hasFDerivAt
  rw [pd_of_hasFDerivAt ha, ContinuousLinearMap.comp_apply, toLpL_apply, PiLp.toLp_single]
  rfl

theorem tendsto_coordinate {F : Type*} [TopologicalSpace F] {u : Coord → F} {a : F}
    (h : Tendsto (fun y : E3 => u (WithLp.ofLp y)) infinity (𝓝 a)) :
    Tendsto u (comap eucR atTop) (𝓝 a) := by
  have hmap : Tendsto toLpL (comap eucR atTop) infinity := by
    rw [infinity, tendsto_comap_iff]
    simpa only [Function.comp_def, toLpL_apply, norm_toLp_eq_eucR] using
      (tendsto_comap : Tendsto eucR (comap eucR atTop) atTop)
  exact h.comp hmap

/-- A metric approaching the identity with a smooth inverse-radius expansion. -/
structure MetricFalloff (p : ℕ) (q : Coefficients) : Prop where
  positive : 0 < p
  deviation : ∀ i j, Scaled p (fun y => q (WithLp.ofLp y) i j -
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)

namespace MetricFalloff

variable {p : ℕ} {q : Coefficients} (h : MetricFalloff p q)
include h

theorem tendsToIdentity : Tendsto (fun y : E3 => q (WithLp.ofLp y)) infinity (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa using ((h.deviation i j).decays.tendsToZero h.positive).add_const
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)

theorem entry (i j : Fin 3) : Scaled 0 (fun y => q (WithLp.ofLp y) i j) := by
  simpa using ((h.deviation i j).weaken (Nat.zero_le _)).add
    (Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))

theorem inverse (i j : Fin 3) : Scaled 0 (fun y => (q (WithLp.ofLp y))⁻¹ i j) :=
  Scaled.matrix_inv h.entry h.tendsToIdentity (by simp) i j

theorem complete : CompleteTowardInfinity (fun y => q (WithLp.ofLp y)) :=
  complete_of_limit h.tendsToIdentity fun i j => (h.entry i j).smooth.mono fun _ hy => hy.continuousAt

theorem derivative (i j k : Fin 3) :
    Scaled (p + 1) (fun y => pd k (fun z => q z i j) (WithLp.ofLp y)) := by
  have hf := (h.deviation i j).coord
    (f := fun z => q z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) k
  simpa only [pd, fderiv_sub_const] using hf

theorem connection (k i j : Fin 3) :
    Scaled (p + 1) (fun y => christoffel q (fun z => (q z)⁻¹) k i j (WithLp.ofLp y)) := by
  rw [christoffel_eq]
  have hs := Scaled.sum (f := fun l y => (q (WithLp.ofLp y))⁻¹ k l *
    (pd i (fun z => q z l j) (WithLp.ofLp y) + pd j (fun z => q z l i) (WithLp.ofLp y) -
      pd l (fun z => q z i j) (WithLp.ofLp y))) (fun l =>
    (h.inverse k l).mul (((h.derivative l j i).add (h.derivative l i j)).sub (h.derivative i j l)))
  simpa only [Nat.zero_add] using (Scaled.const (1 / 2 : ℝ)).mul hs

theorem curvature (k l i j : Fin 3) :
    Scaled (p + 2) (fun y => riemann q (fun z => (q z)⁻¹) k l i j (WithLp.ofLp y)) := by
  unfold riemann
  refine Scaled.sub (Scaled.add (Scaled.sub ((h.connection k j l).coord i)
    ((h.connection k i l).coord j)) ?_) ?_
  · apply Scaled.sum
    intro a
    exact ((h.connection k i a).mul (h.connection a j l)).weaken (by omega)
  · apply Scaled.sum
    intro a
    exact ((h.connection k j a).mul (h.connection a i l)).weaken (by omega)

theorem curvature_sq :
    Scaled (2 * (p + 2)) (fun y => restCurvatureSq q (WithLp.ofLp y)) := by
  unfold restCurvatureSq
  apply Scaled.sum
  intro k
  apply Scaled.sum
  intro l
  apply Scaled.sum
  intro i
  apply Scaled.sum
  intro j
  apply Scaled.sum
  intro a
  apply Scaled.sum
  intro b
  apply Scaled.sum
  intro c
  apply Scaled.sum
  intro d
  have hw := (((h.entry k a).mul (h.inverse l b)).mul (h.inverse i c)).mul (h.inverse j d)
  simpa only [Nat.zero_add, two_mul] using
    (hw.mul (h.curvature k l i j)).mul (h.curvature a b c d)

theorem curl_sq {α : E3 → E3 →L[ℝ] ℝ} (ha : Scaled 2 α) :
    Scaled 6 (fun y => shiftCurlSq q (shiftComp α) (WithLp.ofLp y)) := by
  have ha' (j : Fin 3) : Scaled 2 (fun y => shiftComp α (WithLp.ofLp y) j) :=
    ha.map (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
  have hcurl (i j : Fin 3) : Scaled 3 (fun y => shiftCurl (shiftComp α) (WithLp.ofLp y) i j) :=
    ((ha' j).coord (f := fun y => shiftComp α y j) i).sub
      ((ha' i).coord (f := fun y => shiftComp α y i) j)
  unfold shiftCurlSq
  apply Scaled.mul (m := 6) (Scaled.const _)
  apply Scaled.sum
  intro i
  apply Scaled.sum
  intro j
  apply Scaled.sum
  intro a
  apply Scaled.sum
  intro b
  exact (((h.inverse i a).mul (h.inverse j b)).mul (hcurl i j)).mul (hcurl a b)

end MetricFalloff

section Constructed

variable {ρ m r₀ : ℝ} {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ}

/-- The orbit metric has no first-order mass term. -/
theorem orbit_falloff (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ) :
    MetricFalloff 2 (undilGamma ρ U) :=
  ⟨by decide, scaled_orbit_remainder hD hr hρ⟩

/-- The rest metric generally has a first-order mass term. -/
theorem observer_falloff (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) : MetricFalloff 1 (observerMetric ρ U) := by
  refine ⟨one_pos, fun i j => ?_⟩
  have hd := (scaled_rest_remainder hD hr hρ hm i j).weaken (show 1 ≤ 2 by decide)
  have hc := (scaled_coulomb (2 * m)).mul
    (Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
  apply (hd.add hc).congr
  refine Eventually.of_forall fun y => ?_
  simp only [observerMetric, Matrix.smul_apply, smul_eq_mul, restMetric]
  ring

/-- All three scalar limits used by the escaping-orbit argument of Lemma 13. -/
theorem invariant_limits (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) (ha : Scaled 2 α) :
    Tendsto (undilV ρ U) (comap eucR atTop) (𝓝 1) ∧
    Tendsto (restCurvatureSq (observerMetric ρ U)) (comap eucR atTop) (𝓝 0) ∧
    Tendsto (shiftCurlSq (observerMetric ρ U) (shiftComp α)) (comap eucR atTop) (𝓝 0) := by
  have hq := observer_falloff hD hr hρ hm
  refine ⟨tendsto_coordinate ?_, tendsto_coordinate (hq.curvature_sq.decays.tendsToZero (by decide)),
    tendsto_coordinate ((hq.curl_sq ha).decays.tendsToZero (by decide))⟩
  have hd := (scaled_norm_remainder hD hr hρ hm).decays.tendsToZero (by decide)
  have hc := (scaled_coulomb (2 * m)).decays.tendsToZero one_pos
  simpa using hd.add (hc.const_sub 1)

end Constructed

end StationaryEnds.ADM
