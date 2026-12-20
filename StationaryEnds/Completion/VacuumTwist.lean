module

public import StationaryEnds.Completion.VacuumTwistClosed
public import StationaryEnds.Completion.StationaryOrbit

/-!
# A global twist potential from four-dimensional vacuum

The mixed Einstein equations give a closed one-form without choosing
a twist potential. Integration on the entire spatial exterior yields
a single primitive, with the sign fixed by the physical orientation.
The resulting norm and twist satisfy the stationary equations.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open Matrix
open StationaryEnds.Punctured (shiftOf shift_comp basis_ext)
open StationaryEnds.Completion.Twist (dual derivatives)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3}

theorem form_smooth {m : WithTop ℕ∞} (h : ∀ i, ContDiffAt ℝ m (fun y => α y i) (vec x)) :
    ContDiffAt ℝ m (shiftOf α) x := by
  unfold shiftOf
  exact ContDiffAt.sum fun i _ =>
    ((h i).comp x ofLpL.contDiff.contDiffAt).smul contDiffAt_const

theorem form_derivative (hd : DifferentiableAt ℝ (shiftOf α) x) (i j : Fin 3) :
    fderiv ℝ (shiftOf α) x (ev i) (ev j) = derivatives α (vec x) i j := by
  have h := pd_shiftComp (α:=shiftOf α) (z:=vec x) hd i j
  rw [shift_comp] at h
  exact h.symm

theorem form_primitive
    (hc : ∀ᶠ y in infinity, DifferentiableAt ℝ (shiftOf α) y ∧
      ∀ i j, derivatives α (vec y) i j = derivatives α (vec y) j i) :
    ∃ p : Scalar, ∀ᶠ y in infinity, HasFDerivAt p (shiftOf α y) y := by
  obtain ⟨R,hR,h⟩ := ADM.eventually_iff.mp hc
  have hb : Exterior.Closed (shiftOf α) {y | R < ‖y‖} := by
    refine ⟨fun y hy => (h y hy).1.differentiableWithinAt,?_⟩
    intro y hy
    obtain ⟨hd,he⟩ := h y hy
    refine basis_ext (A:=fderiv ℝ (shiftOf α) y) (B:=(fderiv ℝ (shiftOf α) y).flip)
      fun i j => ?_
    exact ((form_derivative hd i j).trans (he i j)).trans (form_derivative hd j i).symm
  obtain ⟨p,hp⟩ := Exterior.exact_exterior coordMap.symm hR.le hb
  exact ⟨p,(ADM.eventually_gt R).mono fun y hy => hp y hy⟩

theorem gradient_shift (h : HasFDerivAt w (shiftOf α x) x) :
    grad (inCoords w) (vec x) = α (vec x) := by
  funext i
  rw [grad,pd_inCoords]
  change fderiv ℝ w x (ev i) = _
  rw [h.fderiv]
  exact congrFun (congrFun (shift_comp α) (vec x)) i

/-- The original spacetime data before introducing a twist potential.
The orbit metric needs only three derivatives for the curvature identity.
All fields are taken on the given physical end. -/
structure RawVacuumAt (Q : MetricField) (v : Scalar) (α : Coords → Coords) (x : R3) : Prop where
  positive : (Q x).PosDef
  lapse : 0 < v x
  metric : ∀ i j, ContDiffAt ℝ 3 (fun y => Q y i j) x
  norm : ContDiffAt ℝ ∞ v x
  shift : ContDiffAt ℝ ∞ α (vec x)
  ricci : ∀ μ ν, StationaryEnds.ricci (stat4 (inCoords v) α (inCoords Q))
    (fun p => (stat4 (inCoords v) α (inCoords Q) p)⁻¹) μ ν (Fin.cons (0 : ℝ) (vec x)) = 0

namespace RawVacuumAt

noncomputable def twist (Q : MetricField) (v : Scalar) (α : Coords → Coords) : Coords → Coords :=
  dual (inCoords Q) (inCoords v) α

theorem regular (h : ∀ᶠ y in 𝓝 x, RawVacuumAt Q v α y) :
    MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (vec x) := by
  apply metricC3_inCoords h.self_of_nhds.metric
  · exact h.mono fun _ e => Matrix.mul_nonsing_inv _ e.positive.det_pos.ne'.isUnit
  · exact h.mono fun _ e => by simpa using e.positive.isHermitian.eq

theorem closed (h : ∀ᶠ y in 𝓝 x, RawVacuumAt Q v α y) (i j : Fin 3) :
    derivatives (twist Q v α) (vec x) i j = derivatives (twist Q v α) (vec x) j i := by
  let p : Fin 4 → ℝ := Fin.cons (0 : ℝ) (vec x)
  have hs : spat p = vec x := by funext k; simp only [spat,p,Fin.cons_succ]
  have hx := h.self_of_nhds
  unfold twist
  rw [← hs]
  refine Twist.closed_of_vacuum (p:=p) (γi:=inCoords (fun y => (Q y)⁻¹))
    ?_ ?_ ?_ ?_ ?_ hx.ricci i j
  · rw [hs]
    exact (hx.norm.of_le (show (3:WithTop ℕ∞) ≤ ∞ by simp)).comp _ coordMap.contDiff.contDiffAt
  · rw [hs]
    exact contDiffAt_pi.mp (hx.shift.of_le (by simp))
  · rw [hs]
    exact regular h
  · rw [hs]
    exact hx.lapse
  · rw [hs]
    exact hx.positive

theorem twist_smooth {m : WithTop ℕ∞} (h : RawVacuumAt Q v α x) (hm : m ≤ ∞)
    (hg : ∀ i j, ContDiffAt ℝ m (fun y => Q y i j) x) :
    ContDiffAt ℝ m (shiftOf (twist Q v α)) x := by
  apply form_smooth
  intro i
  exact Twist.dual_smooth (m:=m) (γ:=inCoords Q) (V:=inCoords v) (α:=α) (x:=vec x)
    (contDiffAt_pi.mp (h.shift.of_le (show m+1 ≤ ∞ by
      exact (add_le_add_left hm 1).trans (by simp))))
    ((h.norm.of_le hm).comp (vec x) coordMap.contDiff.contDiffAt)
    (fun j k => (hg j k).comp (vec x) coordMap.contDiff.contDiffAt) h.positive.det_pos i

theorem twist_finite (h : RawVacuumAt Q v α x) :
    ContDiffAt ℝ 3 (shiftOf (twist Q v α)) x :=
  h.twist_smooth (by simp) h.metric

theorem primitive (h : ∀ᶠ y in infinity, RawVacuumAt Q v α y) :
    ∃ p : Scalar, ∀ᶠ y in infinity, HasFDerivAt p (shiftOf (twist Q v α) y) y := by
  apply form_primitive
  filter_upwards [ADM.eventually_local h] with x hx
  exact ⟨hx.self_of_nhds.twist_finite.differentiableAt (by norm_num),closed hx⟩

theorem vacuum_of_primitive (h : RawVacuumAt Q v α x)
    (hp : ∀ᶠ y in 𝓝 x, HasFDerivAt w (shiftOf (twist Q v α) y) y) : VacuumAt Q v (-w) α x := by
  have hw : ContDiffAt ℝ ((3:WithTop ℕ∞) + 1) w x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hp,fun _ h => h⟩,h.twist_finite⟩
  refine ⟨h.positive,h.lapse,h.metric,h.norm.of_le (by simp),hw.neg.of_le (by norm_num),
    h.shift.of_le (by simp),?_,h.ricci⟩
  intro i j
  change _ = -twistComp _ _ _ (-(inCoords w)) _ i j
  rw [twist_opposite,neg_neg]
  exact Twist.shift_identity (Matrix.nonsing_inv_mul _ h.positive.det_pos.ne'.isUnit)
    h.positive.det_pos h.lapse.ne' (gradient_shift hp.self_of_nhds) i j

theorem smooth_of_primitive (h : RawVacuumAt Q v α x)
    (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x)
    (hp : ∀ᶠ y in 𝓝 x, HasFDerivAt w (shiftOf (twist Q v α) y) y) :
    ContDiffAt ℝ ∞ w x := by
  rw [contDiffAt_infty]
  intro n
  have he : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) w x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨_,⟨_,hp,fun _ h => h⟩,(h.twist_smooth le_rfl hq).of_le (by simp)⟩
  exact he.of_le le_self_add

/-- On the physical exterior the sign of the twist is the negative of
the positive-coordinate Hodge dual used in the normalized jet calculation. -/
theorem vacuum (h : ∀ᶠ x in infinity, RawVacuumAt Q v α x) :
    ∃ w : Scalar, ∀ᶠ x in infinity, VacuumAt Q v w α x := by
  obtain ⟨p,hp⟩ := primitive h
  exact ⟨-p,(h.and (ADM.eventually_local hp)).mono fun _ hx =>
    hx.1.vacuum_of_primitive hx.2⟩

/-- Smooth stationary vacuum yields a single smooth twist on the entire
tail and all three orbit equations there. -/
theorem stationary (h : ∀ᶠ x in infinity, RawVacuumAt Q v α x)
    (hq : ∀ᶠ x in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) :
    ∃ w : Scalar, ∀ᶠ x in infinity, VacuumAt Q v w α x ∧ StationaryAt Q v w x := by
  obtain ⟨p,hp⟩ := primitive h
  have he := h.and (ADM.eventually_local hp)
  have hv : ∀ᶠ x in infinity, VacuumAt Q v (-p) α x :=
    he.mono fun _ hx => hx.1.vacuum_of_primitive hx.2
  exact ⟨-p,hv.and (stationary_of_vacuum hv
    ((he.and hq).mono fun _ hx =>
      ⟨hx.1.1.norm,(hx.1.1.smooth_of_primitive hx.2 hx.1.2).neg⟩))⟩

end RawVacuumAt

end StationaryEnds.Completion.Coupled.Ernst
