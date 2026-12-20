module

public import StationaryEnds.RiemannianAppendix.SpinCylinderFrame

/-!
# Meeting two transverse axes

A common orthogonal vector is transported across the interpolation
of transverse unit fields. The derivative vanishes outside the band.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Degree hiding triple det3
open FacePatch

def TorusMap {E : Type*} (f : Plane → E) : Prop :=
  Function.Periodic f (1,0) ∧ Function.Periodic f (0,1)

def meet (ν n : E3) := normal (cross ν n)

def sweepAxis (n ν : Plane → E3) (q : ℝ × Plane) :=
  normal ((1-q.1) • n q.2 + q.1 • ν q.2)

def common (n ν : Plane → E3) (z : Plane) := meet (ν z) (n z)

structure Meeting (R : Ramp) (f : Plane → ℝ) (n ν : Plane → E3) : Prop where
  first : TorusMap n
  second : TorusMap ν
  main : ∀ z, R.active (f z) → ContDiffAt ℝ 2 n z
  aux : ContDiff ℝ 2 ν
  unit : ∀ z, R.active (f z) → ‖n z‖ = 1
  other : ∀ z, ‖ν z‖ = 1
  transverse : ∀ z, R.active (f z) → cross (ν z) (n z) ≠ 0

variable {R : Ramp} {a b : ℤ} {f : Plane → ℝ} {n ν : Plane → E3}

lemma cross_smul_add (u v : E3) (a b : ℝ) :
    cross u (a • v + b • u) = a • cross u v := by
  ext i
  fin_cases i <;> simp [cross,Surface.cross] <;> ring

lemma meet_pair {u v : E3} (h : cross u v ≠ 0) (hu : ‖u‖ = 1) :
    Pair u (meet u v) := by
  refine ⟨hu,normal_unit h,?_⟩
  rw [real_inner_comm,meet,normal,real_inner_smul_left,cross_dot_left,mul_zero]

lemma sweep_nonzero {u v : E3} (h : cross u v ≠ 0) (hu : ‖u‖ = 1) (t : ℝ) :
    (1-t) • v + t • u ≠ 0 := by
  by_cases ht : t = 1
  · simpa [ht] using norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  intro he
  have hz := cross_smul_add u v (1-t) t
  rw [he] at hz
  have h0 : cross u 0 = 0 := by
    ext i
    fin_cases i <;> simp [cross,Surface.cross]
  rw [h0] at hz
  exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm ht)) h hz.symm

lemma Meeting.smooth (h : Meeting R f n ν) (z : Plane) (ha : R.active (f z)) :
    ContDiffAt ℝ 2 (common n ν) z :=
  ((smooth_normal (h.transverse z ha)).of_le (by simp)).comp z
    (((smooth_cross.of_le (by simp)).contDiffAt).comp z
      (h.aux.contDiffAt.prodMk (h.main z ha)))

lemma sweep_pair {u v : E3} (h : cross u v ≠ 0) (hu : ‖u‖ = 1) (t : ℝ) :
    Pair (normal ((1-t) • v + t • u)) (meet u v) := by
  refine ⟨normal_unit (sweep_nonzero h hu t),normal_unit h,?_⟩
  rw [real_inner_comm]
  simp [meet,normal,real_inner_smul_left,inner_smul_right,inner_add_right,
    cross_dot_left,cross_dot_right]

lemma Meeting.sweep (h : Meeting R f n ν) (q : ℝ × Plane) (ha : R.active (f q.2)) :
    ContDiffAt ℝ 2 (sweepAxis n ν) q := by
  have hs := sweep_nonzero (h.transverse _ ha) (h.other q.2) q.1
  have hn := (h.main _ ha).comp q contDiffAt_snd
  have hν := h.aux.contDiffAt.comp q contDiffAt_snd
  exact ((smooth_normal hs).of_le (by simp)).comp q
    (((contDiffAt_const.sub contDiffAt_fst).smul hn).add (contDiffAt_fst.smul hν))

lemma Meeting.homotopy (h : Meeting R f n ν) :
    CylinderFrame R f (sweepAxis n ν) (fun q => common n ν q.2) := by
  have hp {v : Plane} (h₁ : Function.Periodic n v) (h₂ : Function.Periodic ν v) :
      Function.Periodic (sweepAxis n ν) (0,v) ∧
        Function.Periodic (fun q : ℝ × Plane => common n ν q.2) (0,v) := by
    constructor
    · intro q; simp [sweepAxis,h₁ _,h₂ _]
    · intro q; simp [common,h₁ _,h₂ _]
  obtain ⟨h₁,h₂⟩ := hp h.first.1 h.second.1
  obtain ⟨h₃,h₄⟩ := hp h.first.2 h.second.2
  exact ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩,h.sweep,fun q ha => (h.smooth _ ha).comp q contDiffAt_snd,
    fun q ha => sweep_pair (h.transverse _ ha) (h.other q.2) _⟩

lemma Ramp.code_congr {s : ℝ} {n m : E3} (h : R.active s → n = m) :
    R.code s n = R.code s m := by
  rcases R.cases s with ⟨_,_,ha,_⟩ | ⟨_,_,hr⟩
  · rw [h ha.self_of_nhds.1]
  · rw [hr.self_of_nhds.2,hr.self_of_nhds.2 m]

lemma Ramp.edge_congr {m : Plane → E3} (hf : Continuous f)
    (h : ∀ z, R.active (f z) → n z = ν z) (z : Plane) :
    R.edge f n m z = R.edge f ν m z := by
  rcases R.support (hf.continuousAt (x := z)) with ha | he
  · simp only [edge,wedge,alpha,h z ha]
  · simp [edge,wedge,he.self_of_nhds]

lemma Meeting.first_at (h : Meeting R f n ν) (z) (ha : R.active (f z)) :
    sweepAxis n ν (0,z) = n z := by
  simp [sweepAxis,normal_eq (h.unit z ha)]

lemma Meeting.last_at (h : Meeting R f n ν) (z) :
    sweepAxis n ν (1,z) = ν z := by
  simp [sweepAxis,normal_eq (h.other z)]

theorem Meeting.cylinder (h : Meeting R f n ν) (hf : PeriodicLift f a b) :
    ∃ U : ℝ × Plane → Quat, CylinderMap U ∧
      (∀ z, U (0,z) = R.code (f z) (n z)) ∧
      (∀ z, U (1,z) = R.code (f z) (ν z)) ∧
      (∫ x in cube, chartJac3 (U ∘ splitL) x) =
        (π/2) * (R.cap f ν (common n ν) - R.cap f n (common n ν)) := by
  refine ⟨R.cylinder f (sweepAxis n ν),h.homotopy.maps hf,
    fun z => Ramp.code_congr (h.first_at z),?_,?_⟩
  · intro z; simp [Ramp.cylinder,h.last_at]
  rw [h.homotopy.integral hf,funext h.last_at]
  have he := Ramp.edge_congr (m := common n ν) hf.smooth.continuous h.first_at
  unfold Ramp.cap
  rw [funext he]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
