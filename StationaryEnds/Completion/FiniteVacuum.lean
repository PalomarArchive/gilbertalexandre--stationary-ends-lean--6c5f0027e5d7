module

public import StationaryEnds.Completion.FiniteGauge

/-!
# Analytic completion from finite-order physical vacuum data

The mixed Ricci equations give a closed twist form under three
derivatives of the input fields. Normalize the global primitive at
infinity using decay of the shift curvature. This is equivalent to
assuming a twist and finite-order decay of the Hansen pair.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix
open StationaryEnds.Punctured (shiftOf)
open StationaryEnds.Completion.Twist (derivatives)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3} {n : ℕ}

/-- The finite-regularity vacuum equations before choosing a twist. -/
structure FiniteVacuumAt (Q : MetricField) (v : Scalar) (α : Coords → Coords) (x : R3) : Prop where
  positive : (Q x).PosDef
  lapse : 0 < v x
  metric : ∀ i j, ContDiffAt ℝ 3 (fun y => Q y i j) x
  norm : ContDiffAt ℝ 3 v x
  shift : ContDiffAt ℝ 3 α (vec x)
  ricci : ∀ μ ν, StationaryEnds.ricci (stat4 (inCoords v) α (inCoords Q))
    (fun p => (stat4 (inCoords v) α (inCoords Q) p)⁻¹) μ ν (Fin.cons (0 : ℝ) (vec x)) = 0

theorem VacuumAt.finite (h : VacuumAt Q v w α x) : FiniteVacuumAt Q v α x :=
  ⟨h.positive,h.lapse,h.metric,h.norm,h.shift,h.ricci⟩

namespace FiniteVacuumAt

theorem closed (h : ∀ᶠ y in 𝓝 x, FiniteVacuumAt Q v α y) (i j : Fin 3) :
    derivatives (RawVacuumAt.twist Q v α) (vec x) i j = derivatives (RawVacuumAt.twist Q v α) (vec x) j i := by
  let p : Fin 4 → ℝ := Fin.cons (0 : ℝ) (vec x)
  have hs : spat p = vec x := by funext k; simp only [spat,p,Fin.cons_succ]
  have hx := h.self_of_nhds
  unfold RawVacuumAt.twist
  rw [← hs]
  refine Twist.closed_of_vacuum (p:=p) (γi:=inCoords (fun y => (Q y)⁻¹))
    ?_ ?_ ?_ ?_ ?_ hx.ricci i j
  · rw [hs]
    exact hx.norm.comp _ coordMap.contDiff.contDiffAt
  · rw [hs]
    exact contDiffAt_pi.mp hx.shift
  · rw [hs]
    exact metricC3_inCoords hx.metric
      (h.mono fun _ e => Matrix.mul_nonsing_inv _ e.positive.det_pos.ne'.isUnit)
      (h.mono fun _ e => by simpa using e.positive.isHermitian.eq)
  · rw [hs]
    exact hx.lapse
  · rw [hs]
    exact hx.positive

theorem regular (h : FiniteVacuumAt Q v α x) :
    ContDiffAt ℝ 2 (shiftOf (RawVacuumAt.twist Q v α)) x := by
  apply form_smooth
  intro i
  exact Twist.dual_smooth (m:=2) (γ:=inCoords Q) (V:=inCoords v) (α:=α) (x:=vec x)
    (contDiffAt_pi.mp (h.shift.of_le (by norm_num)))
    ((h.norm.of_le (by norm_num)).comp (vec x) coordMap.contDiff.contDiffAt)
    (fun j k => ((h.metric j k).of_le (by norm_num)).comp (vec x) coordMap.contDiff.contDiffAt)
    h.positive.det_pos i

theorem primitive (h : ∀ᶠ y in infinity, FiniteVacuumAt Q v α y) :
    ∃ p : Scalar, ∀ᶠ y in infinity, HasFDerivAt p (shiftOf (RawVacuumAt.twist Q v α) y) y := by
  apply form_primitive
  filter_upwards [ADM.eventually_local h] with x hx
  exact ⟨hx.self_of_nhds.regular.differentiableAt (by norm_num),closed hx⟩

theorem vacuum (h : FiniteVacuumAt Q v α x)
    (hp : ∀ᶠ y in 𝓝 x, HasFDerivAt w (shiftOf (RawVacuumAt.twist Q v α) y) y) : VacuumAt Q v (-w) α x := by
  have hw : ContDiffAt ℝ ((2:WithTop ℕ∞) + 1) w x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hp,fun _ h => h⟩,h.regular⟩
  refine ⟨h.positive,h.lapse,h.metric,h.norm,hw.neg.of_le (by norm_num),h.shift,?_,h.ricci⟩
  intro i j
  change _ = -twistComp _ _ _ (-(inCoords w)) _ i j
  rw [twist_opposite,neg_neg]
  exact Twist.shift_identity (Matrix.nonsing_inv_mul _ h.positive.det_pos.ne'.isUnit)
    h.positive.det_pos h.lapse.ne' (gradient_shift hp.self_of_nhds) i j

end FiniteVacuumAt

/-- Falloff of the orbit metric, norm of the Killing field and
curvature of the shift. No twist function occurs in the data. -/
structure RawExterior (n : ℕ) (Q : MetricField) (v : Scalar) (α : Coords → Coords) : Prop where
  vacuum : ∀ᶠ x in infinity, FiniteVacuumAt Q v α x
  metric : MetricDecay n Q
  norm : Completion.Estimate cartesian n (-1) (fun x => v x - 1)
  shift : ShiftDecay (n-1) α

theorem VacuumExterior.raw (h : VacuumExterior n Q v w α) (hn : 0 < n) :
    RawExterior n Q v α := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    exact ⟨h.vacuum.mono fun _ hx => hx.finite,h.metric,h.norm_twist.1,h.shift_decay⟩

theorem RawExterior.exterior (h : RawExterior n Q v α) (hn : 0 < n) :
    ∃ w : Scalar, VacuumExterior n Q v w α := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    obtain ⟨p,hp⟩ := FiniteVacuumAt.primitive h.vacuum
    have hd : Completion.Estimate cartesian n (-2) (fderiv ℝ (-p)) := by
      apply (h.shift.gradient h.metric.lower h.norm.lower).neg.congr
      filter_upwards [hp] with x hx
      exact hx.neg.fderiv.symm
    obtain ⟨d,hw⟩ := Completion.Estimate.normalized (hp.mono fun _ hx =>
      hx.neg.differentiableAt) hd
    have hv := h.vacuum.mono fun _ hx => hx.lapse
    refine ⟨fun y => (-p) y - d,?_,h.metric,(hansen_decay_iff hv).mpr ⟨h.norm,hw⟩⟩
    filter_upwards [h.vacuum,ADM.eventually_local hp] with x hx he
    exact (hx.vacuum he).shift_constant d

/-- Removing the twist from the hypotheses leaves exactly the same
finite-order class of vacuum data. -/
theorem raw_iff_vacuumExterior (hn : 0 < n) :
    RawExterior n Q v α ↔ ∃ w, VacuumExterior n Q v w α :=
  ⟨fun h => h.exterior hn,fun ⟨_,h⟩ => h.raw hn⟩

theorem rawExterior_of_ricci (hn : 3 ≤ n) (hq : MetricDecay n Q)
    (hv : Completion.Estimate cartesian n (-1) (fun x => v x - 1))
    (ha : ShiftDecay (n-1) α)
    (hr : ∀ᶠ x in infinity, (Q x).PosDef ∧ 0 < v x ∧ ContDiffAt ℝ 3 α (vec x) ∧
      ∀ μ ν, StationaryEnds.ricci (stat4 (inCoords v) α (inCoords Q))
        (fun p => (stat4 (inCoords v) α (inCoords Q) p)⁻¹) μ ν
          (Fin.cons (0 : ℝ) (vec x)) = 0) :
    RawExterior n Q v α := by
  have hm : ∀ᶠ x in infinity, ∀ i j, ContDiffAt ℝ 3 (fun y => Q y i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      simpa using! ((hq.bound i j).of_le hn).smooth
  refine ⟨?_,hq,hv,ha⟩
  filter_upwards [hm,hr,((hv.of_difference (by norm_num)).of_le hn).smooth] with x hx hy hz
  exact ⟨hy.1,hy.2.1,hx,by simpa using hz,hy.2.2.1,hy.2.2.2⟩

theorem RawExterior.radial (h : RawExterior 5 Q v α)
    (hr : ∀ᶠ y in infinity, Q y *ᵥ vec y = vec y) :
    ∃ w, VacuumExterior 5 Q v w α ∧ AnalyticEnd Q (hansenPair v w) id := by
  obtain ⟨w,hw⟩ := h.exterior (by decide)
  exact ⟨w,hw,theorem2_radial hw hr⟩

theorem RawExterior.cartesian (h : RawExterior 7 Q v α)
    (hs : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y) :
    ∃ w d, VacuumExterior 7 Q v w α ∧ Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      AnalyticEnd Q (hansenPair v w) (displaced d) := by
  obtain ⟨w,hw⟩ := h.exterior (by decide)
  obtain ⟨d,hd,he⟩ := theorem2_cartesian hw hs
  exact ⟨w,d,hw,hd,he⟩

end StationaryEnds.Completion.Coupled.Ernst
