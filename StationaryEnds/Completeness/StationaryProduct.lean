module

public import StationaryEnds.Completeness.AtlasConformal
public import StationaryEnds.Completeness.VacuumAffine

/-!
# A stationary product in arbitrary spatial coordinates

The norm is a single positive scalar and the local shifts obey the
one-form transformation law. The field equations are the literal
spacetime Ricci equations, in each interior coordinate patch. No
global primitive for the twist is part of the data.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Punctured Spacetime
variable {D : Core A}

structure ProductMetric (G : Riemannian A) where
  norm : X → ℝ
  shift : I → Coords → Coords
  vacuum : ∀ i, ∀ v ∈ (A.patch i).source,
    RawVacuumAt (chartMetric (G.form i)) (norm ∘ A.patch i) (shift i) v
  change : ∀ i j, ∀ v ∈ A.overlap i j, ∀ u,
    shiftOf (shift i) v u =
      shiftOf (shift j) (A.change i j v) (fderiv ℝ (A.change i j) v u)

namespace ProductMetric

variable (S : ProductMetric G)

def lapse (i : I) := S.norm ∘ A.patch i

def form (i : I) := shiftOf (S.shift i)

def spacetime (i : I) := metric (G.form i) (S.lapse i) (S.form i)

lemma smooth : SmoothScalar A S.norm := fun i _ hv => (S.vacuum i _ hv).norm

lemma positive (hx : x ∉ A.boundary) : 0 < S.norm x := by
  obtain ⟨i,hi⟩ := A.cover x hx
  have hp := (S.vacuum i _ ((A.patch i).map_target hi)).lapse
  rwa [Function.comp_apply,(A.patch i).right_inv hi] at hp

lemma smooth_form (hv : v ∈ (A.patch i).source) : ContDiffAt ℝ ∞ (S.form i) v :=
  shift_smooth (S.vacuum i v hv).shift

lemma vacuumTail (D : Core A) : VacuumTail G D S.norm := by
  refine ⟨S.smooth,fun _ hx => S.positive hx,?_⟩
  intro i z hz _
  exact ⟨S.shift i,(eventually_mem_set.mpr ((A.patch i).open_source.mem_nhds hz)).mono
    (S.vacuum i)⟩

lemma smooth_log : SmoothScalar A (lapseLog S.norm) := by
  intro i y hy
  exact logLapse_smooth (S.smooth i _ hy) (S.vacuum i _ hy).lapse

def conformal (p : ℝ) := scale G S.smooth_log p

def restSpace := S.conformal 1

lemma rest_eq (i : I) (hv : v ∈ (A.patch i).source) :
    S.restSpace.form i v = Spacetime.rest (G.form i) (S.lapse i) v := by
  change Completeness.conformal (G.form i) (logLapse (S.lapse i)) 1 v = _
  rw [Completeness.conformal,logLapse,sq,← Real.exp_add,
    show -(1:ℝ) * (Real.log (S.lapse i v)/2) + -1 * (Real.log (S.lapse i v)/2) =
      -Real.log (S.lapse i v) by ring,Real.exp_neg,Real.exp_log (show 0 < S.lapse i v from
        (S.vacuum i _ hv).lapse)]
  rfl

lemma lapse_change (hv : v ∈ A.overlap i j) :
    S.lapse j (A.change i j v) = S.lapse i v :=
  congrArg S.norm (Atlas.change_near hv).self_of_nhds

def travelLog := lapseLog (fun x => 1 + S.norm x)

lemma smooth_travel : SmoothScalar A S.travelLog := by
  intro i x hx
  have hp : 0 < S.norm (A.patch i x) := (S.vacuum i x hx).lapse
  exact logLapse_smooth (v := fun y => 1 + S.norm (A.patch i y))
    (contDiffAt_const.add (S.smooth i x hx)) (add_pos zero_lt_one hp)

/-- A metric in which the spatial part of every affine geodesic has
bounded speed, independently of upper or lower bounds on the lapse. -/
def travel := scale G S.smooth_travel 1

lemma travel_eq (i : I) (hv : v ∈ (A.patch i).source) :
    S.travel.form i v = (1 + S.lapse i v)⁻¹ • G.form i v := by
  have hp : 0 < S.lapse i v := (S.vacuum i _ hv).lapse
  change Completeness.conformal (G.form i) (logLapse (fun y => 1 + S.lapse i y)) 1 v = _
  rw [Completeness.conformal,logLapse,sq,← Real.exp_add,
    show -(1:ℝ) * (Real.log (1+S.lapse i v)/2) + -1 * (Real.log (1+S.lapse i v)/2) =
      -Real.log (1+S.lapse i v) by ring,Real.exp_neg,Real.exp_log (add_pos zero_lt_one hp)]

variable [T2Space X] [PreconnectedSpace X]

lemma norm_growth [ProperSpace (Point G D)] :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Point G D, 1 ≤ dist P (base G D) →
      S.norm P.val ≤ M * (1 + dist P (base G D)) := by
  obtain ⟨B,hB⟩ := (S.vacuumTail D).growth
  refine ⟨exp (2*B),exp_pos _,fun P hp => ?_⟩
  have hn : P ≠ base G D := dist_pos.mp (zero_lt_one.trans_le hp)
  have hv := S.positive (D.outside ((outside_iff _).mpr hn))
  have hh : Real.log (S.norm P.val) ≤ 2*B + Real.log (1 + dist P (base G D)) := by
    have hw := (le_abs_self _).trans (hB _ hp)
    unfold lapseLog at hw
    linarith
  have hd : 0 < 1 + dist P (base G D) := by linarith
  simpa only [Real.exp_add,Real.exp_log hv,Real.exp_log hd] using Real.exp_le_exp.mpr hh

lemma travel_growth (D : Core A) [ProperSpace (Point G D)] :
    ∃ M, Growth G D S.travelLog M := by
  obtain ⟨M,hM,hm⟩ := S.norm_growth (D := D)
  refine ⟨log (1+M)/2,fun P hp => ?_⟩
  have hn : P ≠ base G D := dist_pos.mp (zero_lt_one.trans_le hp)
  have hv := S.positive (D.outside ((outside_iff _).mpr hn))
  have hd : 0 < 1 + dist P (base G D) := by linarith
  have he : 1 + S.norm P.val ≤ (1+M) * (1 + dist P (base G D)) := by
    linarith [hm _ hp]
  have hl := Real.log_le_log (add_pos one_pos hv) he
  rw [Real.log_mul (add_pos one_pos hM).ne' hd.ne'] at hl
  rw [travelLog,lapseLog,abs_of_nonneg (div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right hv.le)) (by norm_num))]
  linarith

variable [LocallyCompactSpace X]

lemma travel_complete (D : Core A) (hc : Complete G) : Complete S.travel := by
  have := proper_of_complete D hc
  obtain ⟨M,hM⟩ := S.travel_growth D
  exact hM.complete_scale S.smooth_travel (by norm_num : |(1:ℝ)| ≤ 2)

theorem conformal_iff (D : Core A) {p : ℝ} (hp : |p| < 2) :
    Complete (S.conformal p) ↔ Complete G :=
  (S.vacuumTail D).iff_scale hp

theorem conformal_endpoint (D : Core A) {p : ℝ} (hp : |p| ≤ 2) (h : Complete G) :
    Complete (S.conformal p) :=
  (S.vacuumTail D).complete_scale hp h

theorem rest_iff (D : Core A) : Complete S.restSpace ↔ Complete G :=
  S.conformal_iff D (by norm_num : |(1:ℝ)| < 2)

end ProductMetric

end StationaryEnds.Completeness.Full
