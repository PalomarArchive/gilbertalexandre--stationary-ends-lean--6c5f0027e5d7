module

public import StationaryEnds.RiemannianAppendix.SpinSuspension

/-!
# Calibrated phase windows

The forward turn sweeps a three-sphere over the regular interval.
A return turn with fixed axis has zero Jacobian. Normalize the
integrated polar density to make the phase increment exactly one.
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

abbrev north : E3 := EuclideanSpace.single 0 1

lemma north_unit : ‖north‖ = 1 := by simp [north]

structure Ramp where
  a : ℝ
  b : ℝ
  lower : 0 ≤ a
  ordered : a < b
  upper : b ≤ 1

namespace Ramp

variable (R : Ramp)

def width := R.b - R.a

lemma width_pos : 0 < R.width := sub_pos.mpr R.ordered

def lo := R.a + R.width / 8

def mid := (R.a + R.b) / 2

def hi := R.b - R.width / 8

def forward (s : ℝ) := π * smoothTransition ((s-R.lo)/(R.width/4))

def back (s : ℝ) := π * smoothTransition ((R.hi-s)/(R.width/4))

def rawValue (s : ℝ) := (R.forward s - sin (R.forward s) * cos (R.forward s)) / π

def rawCode (s : ℝ) (n : E3) :=
  if s < R.mid then suspension (R.forward s) n else suspension (R.back s) north

def degree (s : ℝ) := (⌊s⌋:ℝ) + R.rawValue (Int.fract s)

def code (s : ℝ) (n : E3) := R.rawCode (Int.fract s) n

def active (s : ℝ) := Int.fract s ∈ Ioo R.a R.b

lemma lo_pos : 0 < R.lo := add_pos_of_nonneg_of_pos R.lower (div_pos R.width_pos (by norm_num))

lemma hi_lt : R.hi < 1 := (sub_lt_self _ (div_pos R.width_pos (by norm_num))).trans_le R.upper

lemma before (s : ℝ) (h : s ≤ R.lo) : R.forward s = 0 := by
  rw [forward,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (div_pos R.width_pos (by norm_num)).le),mul_zero]

lemma after (s : ℝ) (h : R.hi ≤ s) : R.back s = 0 := by
  rw [back,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (div_pos R.width_pos (by norm_num)).le),mul_zero]

lemma upper_forward (s : ℝ) (h : R.lo + R.width/4 ≤ s) : R.forward s = π := by
  rw [forward,smoothTransition.one_of_one_le
    ((one_le_div (div_pos R.width_pos (by norm_num))).mpr (by linarith)),mul_one]

lemma upper_back (s : ℝ) (h : s ≤ R.hi - R.width/4) : R.back s = π := by
  rw [back,smoothTransition.one_of_one_le
    ((one_le_div (div_pos R.width_pos (by norm_num))).mpr (by linarith)),mul_one]

lemma low_mid : R.lo + R.width/4 < R.mid := by
  unfold lo mid width
  linarith [R.ordered]

lemma high_mid : R.mid < R.hi - R.width/4 := by
  unfold hi mid width
  linarith [R.ordered]

lemma raw_forward (s : ℝ) (h : s ≤ R.mid) (n : E3) :
    R.rawCode s n = suspension (R.forward s) n := by
  rcases h.eq_or_lt with rfl|h
  · rw [rawCode,ite_eq_right (lt_irrefl _),R.upper_back _ R.high_mid.le,
      R.upper_forward _ R.low_mid.le]
    simp [suspension]
  exact ite_eq_left h

lemma raw_back (s : ℝ) (h : R.lo + R.width/4 ≤ s) (n : E3) :
    R.rawCode s n = suspension (R.back s) north := by
  unfold rawCode
  split_ifs with ht
  · rw [R.upper_forward s h,R.upper_back s (ht.trans R.high_mid).le]
    simp [suspension]
  rfl

lemma early (s : ℝ) (h : s ≤ R.lo) : R.rawValue s = 0 ∧
    ∀ n, R.rawCode s n = suspension 0 north := by
  have hl : s ≤ R.mid := by linarith [R.width_pos,R.low_mid]
  simp [rawValue,R.raw_forward s hl,R.before s h,suspension]

lemma late_value (s : ℝ) (h : R.lo + R.width/4 ≤ s) : R.rawValue s = 1 := by
  simp [rawValue,R.upper_forward s h,Real.pi_ne_zero]

lemma late (s : ℝ) (h : R.hi ≤ s) : R.rawValue s = 1 ∧
    ∀ n, R.rawCode s n = suspension 0 north := by
  have hl : R.lo + R.width/4 ≤ s := by linarith [R.width_pos,R.low_mid,R.high_mid]
  exact ⟨R.late_value s hl,fun n => by rw [R.raw_back s hl,R.after s h]⟩

lemma smooth_forward : ContDiff ℝ ∞ R.forward := by
  have hu : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold forward
  fun_prop

lemma smooth_back : ContDiff ℝ ∞ R.back := by
  have hu : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold back
  fun_prop

lemma smooth_raw : ContDiff ℝ ∞ R.rawValue := by
  have hu := R.smooth_forward
  unfold rawValue
  fun_prop

lemma raw_derivative (s : ℝ) : (π/2) * deriv R.rawValue s =
    sin (R.forward s)^2 * deriv R.forward s := by
  have hd := (R.smooth_forward.differentiable (by simp) s).hasDerivAt
  have he := (hd.sub (hd.sin.mul hd.cos)).div_const π
  change HasDerivAt R.rawValue _ s at he
  rw [he.deriv]
  field_simp
  linear_combination -(deriv R.forward s) * Real.sin_sq_add_cos_sq (R.forward s)

theorem raw_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : Ramp, ∀ s,
    R.width * |deriv R.rawValue s| ≤ C := by
  have hu : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (hu.continuous_deriv (by simp)).continuousOn
  have h₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr zero_le_one))
  have hb (s : ℝ) : |deriv smoothTransition s| ≤ D := by
    by_cases hs : s ∈ Icc (0:ℝ) 1
    · exact hD s hs
    rw [mem_Icc,not_and_or] at hs
    rcases hs with h | h
    · have he : smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
        (eventually_lt_nhds (not_le.mp h)).mono fun _ h => smoothTransition.zero_of_nonpos h.le
      simpa [he.deriv_eq] using h₀
    have he : smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
      (eventually_gt_nhds (not_le.mp h)).mono fun _ h => smoothTransition.one_of_one_le h.le
    simpa [he.deriv_eq] using h₀

  refine ⟨1+8*D,by linarith,?_⟩
  intro R s
  let t := (s-R.lo)/(R.width/4)
  have hx := (hu.differentiable (by simp) t).hasDerivAt
  have hd := (hx.comp s (((hasDerivAt_id' s).sub_const R.lo).div_const (R.width/4))).const_mul π
  change HasDerivAt R.forward _ s at hd
  have hw := R.width_pos
  have he : R.width * deriv R.rawValue s =
      8 * sin (R.forward s)^2 * deriv smoothTransition t := by
    have ht := R.raw_derivative s
    rw [hd.deriv] at ht
    field_simp at ht
    linarith
  have hi : sin (R.forward s)^2 ≤ 1 :=
    by nlinarith [Real.sin_sq_add_cos_sq (R.forward s),sq_nonneg (cos (R.forward s))]
  rw [← abs_of_pos hw,← abs_mul,he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (8:ℝ) * sin (R.forward s)^2)]
  exact (mul_le_mul (show 8 * sin (R.forward s)^2 ≤ 8 by linarith)
    (hb t) (abs_nonneg _) (by norm_num)).trans (by linarith)

lemma code_shift (s : ℝ) (k : ℤ) (n : E3) : R.code (s+k) n = R.code s n := by
  rw [code,code,Int.fract_add_intCast]

lemma active_shift (s : ℝ) (k : ℤ) : R.active (s+k) ↔ R.active s := by
  rw [active,active,Int.fract_add_intCast]

lemma degree_shift (s : ℝ) (k : ℤ) : R.degree (s+k) = R.degree s + k := by
  rw [degree,degree,Int.fract_add_intCast,Int.floor_add_intCast,Int.cast_add]
  ring

lemma degree_core {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    R.degree s = R.rawValue s ∧ ∀ n, R.code s n = R.rawCode s n := by
  have hf : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr hs
  simp [degree,code,hf,Int.fract_eq_self.mpr hs]

lemma degree_near {s : ℝ} (hs : R.hi - 1 < s) (hs' : s < 1) :
    R.degree s = R.rawValue s ∧ ∀ n, R.code s n = R.rawCode s n := by
  rcases le_or_gt 0 s with hs₀|hs₀
  · exact R.degree_core ⟨hs₀,hs'⟩
  have hx : R.hi ≤ s+(1:ℤ) := by norm_num; linarith
  have hy := hs₀.le.trans R.lo_pos.le
  have hb := R.degree_core (s := s+(1:ℤ)) ⟨by
    exact le_trans (by linarith [R.lo_pos,R.low_mid,R.high_mid,R.width_pos]) hx,
    by norm_num; exact hs₀⟩
  have he := hb.1
  rw [R.degree_shift,(R.late _ hx).1,Int.cast_one] at he
  refine ⟨by rw [(R.early _ hy).1]; linarith,?_⟩
  intro n
  rw [← R.code_shift s 1,hb.2,(R.late _ hx).2,(R.early _ hy).2]

lemma degree_germ (s : ℝ) :
    ∀ᶠ t in 𝓝 s, R.degree t = (⌊s⌋:ℝ) + R.rawValue (t - ⌊s⌋) ∧
      ∀ n, R.code t n = R.rawCode (t - ⌊s⌋) n := by
  have hl : R.hi - 1 < s - ⌊s⌋ := by
    rw [Int.self_sub_floor]
    linarith [R.hi_lt,Int.fract_nonneg s]
  have hr : s - ⌊s⌋ < 1 := by rw [Int.self_sub_floor]; exact Int.fract_lt_one _
  have hc : ContinuousAt (fun t => t - (⌊s⌋:ℝ)) s := by fun_prop
  filter_upwards [hc (lt_mem_nhds hl),hc (gt_mem_nhds hr)] with t h₁ h₂
  have he := R.degree_near h₁ h₂
  have hv := R.degree_shift (t-⌊s⌋) ⌊s⌋
  rw [sub_add_cancel] at hv
  refine ⟨hv.trans ((congrArg (fun z => z+(⌊s⌋:ℝ)) he.1).trans (add_comm _ _)),?_⟩
  intro n
  have hh := R.code_shift (t-⌊s⌋) ⌊s⌋ n
  rw [sub_add_cancel] at hh
  exact hh.trans (he.2 n)

lemma degree_smooth : ContDiff ℝ ∞ R.degree := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hs := R.smooth_raw
  have he : R.degree =ᶠ[𝓝 s] fun t => (⌊s⌋:ℝ) + R.rawValue (t-⌊s⌋) :=
    (R.degree_germ s).mono fun _ h => h.1
  exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) he

lemma degree_derivative (s : ℝ) : deriv R.degree s = deriv R.rawValue (s - ⌊s⌋) := by
  have he : R.degree =ᶠ[𝓝 s] fun t => (⌊s⌋:ℝ) + R.rawValue (t-⌊s⌋) :=
    (R.degree_germ s).mono fun _ h => h.1
  have h := (R.smooth_raw.differentiable (by simp) (s-⌊s⌋)).hasDerivAt
  rw [he.deriv_eq]
  simpa [Function.comp_def] using
    ((h.comp s ((hasDerivAt_id' s).sub_const (⌊s⌋:ℝ))).const_add (⌊s⌋:ℝ)).deriv

theorem uniform_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ R : Ramp, ∀ s,
    R.width * |deriv R.degree s| ≤ C := by
  obtain ⟨C,hC,h⟩ := raw_bound
  exact ⟨C,hC,fun R s => R.degree_derivative s ▸ h _ _⟩

end Ramp

end Spin

end StationaryEnds.RiemannianAppendix.Cut
