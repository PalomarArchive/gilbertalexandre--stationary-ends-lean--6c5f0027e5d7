module

public import StationaryEnds.RiemannianAppendix.SpinFiber

/-!
# The first coordinate as a reference direction

The reference constructed from chords agrees in angular integral
with the first coordinate tangent. When the phase equals that
coordinate, the reference contribution cancels the tangential one.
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

open Surface

variable {S : Set E3} {R : Ramp} {f k u : E3 → ℝ} {D : Stokes.Form E3}
    {Y Z : Plane → E3} {F : Plane → ℝ} {a b : ℤ} {z v w : Plane}
    {g : E3 → Bil3} (C : MetricConnection g)

def direction (Y : Plane → E3) (z : Plane) :=
  normal (fderiv ℝ Y z (1,0))

lemma Defining.ne (h : Defining S Y k) (z : Plane) :
    fderiv ℝ Y z (1,0) ≠ 0 := by
  intro he
  have hh := h.immersion z (he.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hh)

lemma Defining.direction_frame (h : Defining S Y k) (F : Plane → ℝ) (R : Ramp) :
    BandFrame R F (inward Y k) (direction Y) := by
  have hd := h.smooth.differentiable (by norm_num)
  have hp {v : Plane} (hv : Function.Periodic Y v) : Function.Periodic (direction Y) v := by
    intro z; rw [direction,direction,periodic_derivative hv (hd _)]
  refine ⟨⟨h.inward_first,h.inward_second⟩,⟨hp h.first,hp h.second⟩,
    fun _ _ => h.inward_smooth.contDiffAt.of_le (by norm_num),?_,?_⟩
  · intro z _
    have he : ContDiffAt ℝ 1 (fun x => fderiv ℝ Y x (1,0)) z :=
      (h.smooth.contDiffAt.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact ((smooth_normal (h.ne z)).of_le (by simp)).comp z he
  · intro z _
    exact ⟨h.unit z,normal_unit (h.ne _),
      by rw [direction,normal,real_inner_smul_right,h.orth,mul_zero]⟩

lemma Defining.periodic (h : Defining S Y k) : TorusMap Y :=
  ⟨h.first,h.second⟩

lemma metricUnit_scale {G : Bil3} {c : ℝ} (hc : 0 < c) (V : E3) :
    metricUnit G (c • V) = metricUnit G V := by
  simp only [metricUnit,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two c,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_pos hc,
    smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

lemma Defining.coordinate (h : Defining S Y k) :
    metricField g Y (direction Y) = coordinateTangent g Y := by
  funext z
  exact metricUnit_scale (inv_pos.mpr (norm_pos_iff.mpr (h.ne z))) _

lemma flux_direction (h : Defining S Y k) (hf : PeriodicLift F a b)
    (hZ : Reference Y (inward Y k) Z) :
    R.flux F C Y (liftPair g Y (inward Y k) Z) =
      R.flux F C Y (liftPair g Y (inward Y k) (direction Y)) := by
  apply flux_switch C hf (h.smooth.of_le (by norm_num))
    (h.direction_frame F R) (hZ.boundary h R F)
  left
  intro z _
  rw [direction,normal,real_inner_smul_left,real_inner_comm]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (h.ne z))) (hZ.positive z).ne'

lemma RegularTrace.oblique (T : RegularTrace S f D Y k F a b R)
    (hF : fderiv ℝ F z (1,0) ≠ 0) (hz : R.active (F z)) :
    ⟪cross (inward Y k z) (lineField Y D k z),direction Y z⟫ ≠ 0 := by
  have ht := T.outer.pair z hz
  have hp := T.inner.pair z hz
  have hx := T.boundary.mem z
  obtain ⟨u,hu,_⟩ := T.smooth.representative _ hx
  have he := hp.orth
  rw [Function.comp_apply,phase_dot hu] at he
  have hh := (mul_eq_zero.mp he).resolve_left (inv_ne_zero
    (norm_ne_zero_iff.mpr (T.valid _ hx (T.active hz))))
  intro hn
  have hv := ht.expand (direction Y z)
  rw [hn,((T.boundary.direction_frame F R).pair z hz).orth,zero_smul,zero_add,zero_smul,add_zero] at hv
  have hw := congrArg (D (Y z)) hv
  rw [map_smul,smul_eq_mul,hh,mul_zero,direction,normal,map_smul,smul_eq_mul,
    ← T.pull] at hw
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (T.boundary.ne z))) hF hw

def innerAxis (g : E3 → Bil3) (Y : Plane → E3) (D : Stokes.Form E3) (k : E3 → ℝ) :=
  aligned g Y (phaseNormal D ∘ Y) (lineField Y D k)

theorem RegularTrace.coordinate_rim (T : RegularTrace S f D Y k F a b R)
    (hZ : Reference Y (inward Y k) Z)
    (hF : ∀ z, R.active (F z) → fderiv ℝ F z (1,0) ≠ 0) :
    metricRim C R F Y (phaseNormal D ∘ Y) (inward Y k) Z =
      -R.flux F C Y (innerAxis g Y D k) := by
  have hy := T.boundary.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have hv := flux_switch C T.lift hy T.outer (T.boundary.direction_frame F R)
    (.inr fun z hz => T.oblique (hF z hz) hz)
  unfold metricRim innerAxis
  rw [flux_direction C T.boundary T.lift hZ,hv,T.inner.flux_aligned C T.lift hy T.boundary.periodic]
  unfold lineField
  ring

def outerAxis (g : E3 → Bil3) (Y : Plane → E3) (D : Stokes.Form E3) (k : E3 → ℝ) :=
  aligned g Y (inward Y k) (lineField Y D k)

def referenceAxis (g : E3 → Bil3) (Y : Plane → E3) (k : E3 → ℝ) :=
  aligned g Y (inward Y k) (direction Y)

theorem RegularTrace.physical_rim (T : RegularTrace S f D Y k F a b R)
    (hZ : Reference Y (inward Y k) Z) :
    metricRim C R F Y (phaseNormal D ∘ Y) (inward Y k) Z =
      R.flux F C Y (outerAxis g Y D k) - R.flux F C Y (innerAxis g Y D k) -
        R.flux F C Y (referenceAxis g Y k) := by
  have hy := T.boundary.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have hp := T.boundary.periodic
  unfold metricRim innerAxis outerAxis referenceAxis
  rw [flux_direction C T.boundary T.lift hZ,
    T.outer.flux_aligned C T.lift hy hp,T.inner.flux_aligned C T.lift hy hp,
    (T.boundary.direction_frame F R).flux_aligned C T.lift hy hp]
  rfl

end Spin

end StationaryEnds.RiemannianAppendix.Cut
