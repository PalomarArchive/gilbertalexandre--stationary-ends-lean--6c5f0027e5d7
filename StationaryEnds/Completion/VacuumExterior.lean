module

public import StationaryEnds.Completion.KelvinCompletion
public import StationaryEnds.ReverseReduction
public import StationaryEnds.Completion.KelvinOrbit

/-!
# Stationary vacuum in the physical chart

Use the literal four-dimensional Ricci tensor and the twist sign of the
physical axes. Changing the sign of the twist potential first permits the
reverse reduction in the opposite orientation. The recovered equations are
transported to the Hansen pair defined by the given norm and twist.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal ADM

variable {V W V' W' : Coords → ℝ} {γ γi : Coords → Mat3} {z : Coords}

theorem pd_opposite (W : Coords → ℝ) (i : Fin 3) :
    pd i (-W) = -pd i W := by
  funext x
  simp only [pd, Pi.neg_apply, fderiv_neg, _root_.neg_apply]

theorem covLap_opposite (γ γi : Coords → Mat3) (W : Coords → ℝ) (z : Coords) :
    covLap γ γi (-W) z = -covLap γ γi W z := by
  simp only [covLap, covLapAt, covHessAt, pd_opposite, Pi.neg_apply, smul_neg,
    Finset.sum_neg_distrib, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring]

theorem twist_opposite (γ γi : Coords → Mat3) (V W : Coords → ℝ) (z : Coords)
    (i j : Fin 3) : twistComp γ γi V (-W) z i j = -twistComp γ γi V W z i j := by
  simp only [twistComp, pd_opposite, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- The orbit equations are independent of the orientation used to define
the twist potential. -/
theorem orbit_of_opposite (h : OrbitEquations γ γi V (-W) z) :
    OrbitEquations γ γi V W z := by
  rcases h with ⟨hr,hn,ht⟩
  constructor
  · simpa only [pd_opposite, Pi.neg_apply, neg_mul_neg] using hr
  · simpa only [invQuad, grad, pd_opposite, Pi.neg_apply, neg_mul_neg] using hn
  · simpa only [covLap_opposite, invQuad, grad, pd_opposite, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_inj] using ht

theorem orbit_congr (h : OrbitEquations γ γi V W z)
    (hv : V =ᶠ[𝓝 z] V') (hw : W =ᶠ[𝓝 z] W') : OrbitEquations γ γi V' W' z := by
  rcases h with ⟨hr,hn,ht⟩
  constructor
  · simpa only [pd_congr hv, pd_congr hw, hv.self_of_nhds] using hr
  · simpa only [covLap_congr_fun hv, grad_congr hv, grad_congr hw, hv.self_of_nhds] using hn
  · simpa only [covLap_congr_fun hw, grad_congr hv, grad_congr hw, hv.self_of_nhds] using ht

theorem hansen_inverse {v : ℝ} (hv : 0 < v) (w : ℝ) :
    ernstV ((1 - v^2 - w^2) / (4 * v)) (w / (2 * v)) = v ∧
      ernstOmega ((1 - v^2 - w^2) / (4 * v)) (w / (2 * v)) = w := by
  have hc : ernstChi ((1 - v^2 - w^2) / (4 * v)) (w / (2 * v)) =
      (1 + v^2 + w^2) / (4 * v) := by
    rw [ernstChi, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    ring
  have he : ernstV ((1 - v^2 - w^2) / (4 * v)) (w / (2 * v)) = v := by
    rw [ernstV, hc, inv_eq_iff_eq_inv]
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [ernstOmega, he]
  field_simp

/-- The pair of Hansen potentials in the asymptotically Cartesian chart. -/
noncomputable def hansenPair (v w : Scalar) : Pair :=
  ![fun x => (1 - (v x)^2 - (w x)^2)/(4 * v x), fun x => w x / (2 * v x)]

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3}

/-- Local equations on an exterior region. The metric inverse is the
literal matrix inverse. The sign of the twist uses the physical orientation.
Stationarity permits checking the four-dimensional Ricci tensor at time zero. -/
structure VacuumAt (Q : MetricField) (v w : Scalar) (α : Coords → Coords) (x : R3) : Prop where
  positive : (Q x).PosDef
  lapse : 0 < v x
  metric : ∀ i j, ContDiffAt ℝ 3 (fun y => Q y i j) x
  norm : ContDiffAt ℝ 3 v x
  potential : ContDiffAt ℝ 2 w x
  shift : ContDiffAt ℝ 3 α (vec x)
  twist : ∀ i j, pd i (fun y => α y j) (vec x) - pd j (fun y => α y i) (vec x) =
    -twistComp (inCoords Q) (inCoords (fun t => (Q t)⁻¹)) (inCoords v) (inCoords w) (vec x) i j
  ricci : ∀ μ ν, StationaryEnds.ricci (stat4 (inCoords v) α (inCoords Q))
    (fun p => (stat4 (inCoords v) α (inCoords Q) p)⁻¹) μ ν (Fin.cons (0 : ℝ) (vec x)) = 0

namespace VacuumAt

theorem metricC3 (h : ∀ᶠ y in 𝓝 x, VacuumAt Q v w α y) :
    MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (vec x) := by
  apply metricC3_inCoords h.self_of_nhds.metric
  · exact h.mono fun _ e => Matrix.mul_nonsing_inv _ e.positive.det_pos.ne'.isUnit
  · exact h.mono fun _ e => by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        e.positive.isHermitian

theorem orbit (h : ∀ᶠ y in 𝓝 x, VacuumAt Q v w α y) :
    OrbitEquations (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (inCoords v) (inCoords w)
      (vec x) := by
  have h0 := h.self_of_nhds
  let p : Fin 4 → ℝ := Fin.cons (0:ℝ) (vec x)
  have hs : spat p = vec x := by funext i; simp only [spat,p,Fin.cons_succ]
  apply orbit_of_opposite
  rw [← hs]
  refine orbitEquations_of_vacuum ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0.ricci
  · rw [hs]
    exact h0.norm.comp _ coordMap.contDiff.contDiffAt
  · rw [hs]
    exact contDiffAt_pi.mp h0.shift
  · rw [hs]
    exact metricC3 h
  · rw [hs]
    exact (h0.potential.comp _ coordMap.contDiff.contDiffAt).neg
  · rw [hs]
    exact h0.lapse
  · rw [hs]
    exact h0.positive
  · rw [hs]
    have hn : ∀ᶠ z in 𝓝 (vec x), VacuumAt Q v w α (coordMap z) :=
      coordMap.continuous.continuousAt.eventually h
    filter_upwards [hn] with y hy
    intro i j
    rw [twist_opposite]
    exact hy.twist i j

theorem regular_hansen (h : VacuumAt Q v w α x) (k : Fin 2) :
    ContDiffAt ℝ 2 (inCoords ((hansenPair v w) k)) (vec x) := by
  have hv : ContDiffAt ℝ 2 (inCoords v) (vec x) :=
    (h.norm.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)).comp _ coordMap.contDiff.contDiffAt
  have hw : ContDiffAt ℝ 2 (inCoords w) (vec x) := h.potential.comp _ coordMap.contDiff.contDiffAt
  have hp : 0 < inCoords v (vec x) := h.lapse
  fin_cases k
  · exact ((contDiffAt_const.sub (hv.pow 2)).sub (hw.pow 2)).div
      (contDiffAt_const.mul hv) (show 4 * inCoords v (vec x) ≠ 0 by positivity)
  · exact hw.div (contDiffAt_const.mul hv) (show 2 * inCoords v (vec x) ≠ 0 by positivity)

end VacuumAt

theorem physicalY_sheet (Z : Pair) (z : Coords) :
    physicalY Z z 2 = ernstChi (physicalY Z z 0) (physicalY Z z 1) := by
  let a := inCoords (Z 0) z
  let b := inCoords (Z 1) z
  change Real.sqrt (1 + 4 * (a^2 + b^2)) / 2 = Real.sqrt (1 / 4 + a^2 + b^2)
  rw [show (1:ℝ)/4 + a^2 + b^2 = (1 + 4 * (a^2 + b^2)) / 2^2 by ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem VacuumAt.physical_orbit (h : ∀ᶠ y in 𝓝 x, VacuumAt Q v w α y) :
    PhysicalOrbit Q (hansenPair v w) (vec x) := by
  let Y := physicalY (hansenPair v w)
  have hn : ∀ᶠ z in 𝓝 (vec x), VacuumAt Q v w α (coordMap z) :=
    coordMap.continuous.continuousAt.eventually h
  have hv : inCoords v =ᶠ[𝓝 (vec x)] ernstVf Y :=
    hn.mono fun z hz => (hansen_inverse hz.lapse (w (coordMap z))).1.symm
  have hw : inCoords w =ᶠ[𝓝 (vec x)] ernstOmegaf Y :=
    hn.mono fun z hz => (hansen_inverse hz.lapse (w (coordMap z))).2.symm
  have he := orbit_congr (VacuumAt.orbit h) hv hw
  have hy : ContDiffAt ℝ 2 Y (vec x) := physicalY_smooth h.self_of_nhds.regular_hansen
  have hs : ∀ᶠ z in 𝓝 (vec x), Y z 2 = ernstChi (Y z 0) (Y z 1) :=
    Eventually.of_forall (physicalY_sheet _)
  have hl := he.hansen hy hs (VacuumAt.metricC3 h).metricNear.inv_symm
  constructor
  · intro i j
    rw [stressT_ernst_Vω (hy.differentiableAt (by norm_num)) hs]
    exact he.ric i j
  · intro k
    have e := covLap_clm_comp (inCoords Q) (inCoords (fun t => (Q t)⁻¹))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k.castSucc) hy
    rw [hl] at e
    fin_cases k <;> exact e

/-- Entry data in a physical exterior chart. The potential falloff is
imposed on the two explicit Hansen expressions of the norm and twist.
The decay hypotheses are independent of the value of the monopole. -/
structure VacuumExterior (n : ℕ) (Q : MetricField) (v w : Scalar) (α : Coords → Coords) : Prop where
  vacuum : ∀ᶠ y in infinity, VacuumAt Q v w α y
  metric : ∀ i j, Completion.Estimate cartesian n (-(3/2))
    (fun y => Q y i j - (1:Mat3) i j)
  potential : ∀ k, Completion.Estimate cartesian n (-1) (hansenPair v w k)

theorem VacuumExterior.orbit {n : ℕ} (h : VacuumExterior n Q v w α) :
    PhysicalEnd n Q (hansenPair v w) where
  symmetric := h.vacuum.mono fun _ hy => by simpa using hy.positive.isHermitian.eq
  metric := h.metric
  potential := h.potential
  orbit := (eventually_local h.vacuum).mono fun _ hy => VacuumAt.physical_orbit hy

end Ernst

end StationaryEnds.Completion.Coupled
