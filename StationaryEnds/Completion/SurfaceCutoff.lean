module

public import StationaryEnds.Completion.SurfaceBounds

/-!
# A logarithmic radial profile with decreasing flux

The smooth adjustment leaves the singular logarithm unchanged to leading
order. Its derivative makes the radial flux vanish outside a prescribed
distance while preserving strict decrease close to zero.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

def cap (B s : ℝ) := (1-B*s) * (1 - Real.smoothTransition (4*B*s-1))

def correction (B s : ℝ) :=
  if s = 0 then -B/2 else (cap B s - 1)/(2*s)

def adjust (B s : ℝ) := ∫ z in (0:ℝ)..s, correction B z

variable {B s : ℝ}

theorem cap_smooth (B : ℝ) : ContDiff ℝ ∞ (cap B) := by
  unfold cap
  fun_prop

theorem cap_one (h : 4*B*s ≤ 1) : cap B s = 1-B*s := by
  simp [cap,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

theorem cap_zero (h : 2 ≤ 4*B*s) : cap B s = 0 := by
  simp [cap,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*B*s-1 by linarith)]

theorem cap_pos (h : B*s ≤ 1/2) : 0 ≤ cap B s := by
  exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

theorem cap_nonneg (B s : ℝ) : 0 ≤ cap B s := by
  by_cases h : 2 ≤ 4*B*s
  · rw [cap_zero h]
  · exact cap_pos (by linarith)

theorem cap_vanish (h : 2 < 4*B*s) : deriv (cap B) s = 0 := by
  have he : cap B =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
      (lt_mem_nhds h)] with z hz
    exact cap_zero (le_of_lt hz)
  rw [he.deriv_eq,deriv_const']

theorem cap_deriv (hb : 0 < B) (hs : 0 ≤ s) : deriv (cap B) s ≤ -B * cap B s := by
  by_cases h : 2 < 4*B*s
  · rw [cap_vanish h,cap_zero h.le,mul_zero]
  have hc : ContDiff ℝ ∞ (fun z => Real.smoothTransition (4*B*z-1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd : 0 ≤ deriv (fun z => Real.smoothTransition (4*B*z-1)) s :=
    Monotone.deriv_nonneg (fun _ _ e => Real.smoothTransition.monotone
      (sub_le_sub (mul_le_mul_of_nonneg_left e (by positivity)) le_rfl))
  have hm := ((hasDerivAt_id' s).const_mul B).const_sub 1
  have hh := ((hc.differentiable (by simp) s).hasDerivAt).const_sub 1
  have he : HasDerivAt (cap B)
      (-(B*1)*(1-Real.smoothTransition (4*B*s-1)) +
        (1-B*s)*(-deriv (fun z => Real.smoothTransition (4*B*z-1)) s)) s :=
    hm.fun_mul hh
  rw [he.deriv,cap,mul_one]
  calc
    _ ≤ -B * (1-Real.smoothTransition (4*B*s-1)) :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) (neg_nonpos.mpr hd))
    _ ≤ _ := mul_le_mul_of_nonpos_left
      (mul_le_of_le_one_left (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (sub_le_self _ (mul_nonneg hb.le hs))) (neg_nonpos.mpr hb.le)

theorem correction_smooth (B : ℝ) : ContDiff ℝ ∞ (correction B) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : u = 0
  · have he : correction B =ᶠ[𝓝 u] fun _ => -B/2 := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
        (gt_mem_nhds (show 4*B*u < 1 by rw [h]; simp))] with z hz
      change 4*B*z < 1 at hz
      dsimp only [correction]
      split
      · rfl
      · rw [cap_one (le_of_lt hz)]
        field_simp
        ring
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have he : correction B =ᶠ[𝓝 u] fun z => (cap B z - 1)/(2*z) :=
      (eventually_ne_nhds h).mono fun _ hz => ite_eq_right hz
    exact (((cap_smooth B).contDiffAt.sub contDiffAt_const).div
      (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) h)).congr_of_eventuallyEq he

theorem adjust_deriv (B s : ℝ) : HasDerivAt (adjust B) (correction B s) s := by
  have h := (correction_smooth B).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem adjust_smooth (B : ℝ) : ContDiff ℝ ∞ (adjust B) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun z => (adjust_deriv B z).differentiableAt,
    (show deriv (adjust B) = correction B from funext fun z => (adjust_deriv B z).deriv).symm ▸
    correction_smooth B⟩

theorem cap_adjust (B : ℝ) :
    cap B = fun s => 1 + 2*s * deriv (adjust B) s := by
  funext s
  rw [(adjust_deriv B s).deriv,correction]
  split
  · next h => rw [h,cap_one (by simp)]; ring
  · field_simp
    ring

theorem cap_adjust_deriv (B s : ℝ) :
    deriv (cap B) s = 2 * deriv (adjust B) s + 2*s * deriv (deriv (adjust B)) s := by
  have hd := (contDiff_infty_iff_deriv.mp (adjust_smooth B)).2
  have he := (((hasDerivAt_id' s).const_mul (2:ℝ)).fun_mul
    (hd.differentiable (by simp) s).hasDerivAt).const_add 1
  rw [cap_adjust]
  simpa only [mul_one] using he.deriv

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
