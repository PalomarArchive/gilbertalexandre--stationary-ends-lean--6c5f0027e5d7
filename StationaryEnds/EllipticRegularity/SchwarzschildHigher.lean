module

public import StationaryEnds.EllipticRegularity.EinsteinErnstAnalyticity
public import StationaryEnds.CoordinateHansen

/-!
# The higher Schwarzschild multipoles

After subtraction of its value at zero the compactified Schwarzschild
potential is the squared radius times an analytic function. Every
positive-rank STF Taylor coefficient therefore vanishes.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open Filter Topology Metric CoordinateHansen

theorem schwarzschild_higher_zero (m : ℝ) {n : ℕ} (hn : 0 < n) :
    stfProj n (taylorTensor n (schwPot m ∘ eqv.symm)) = 0 := by
  let F := schwPot m ∘ eqv.symm
  have han := (schwarzschild_potential_witness m).2.2.1
  have hF : AnalyticAt ℝ F 0 :=
    (han 0 (mem_ball_self (schwRad_pos m))).comp_of_eq
      ((eqv.symm : (Fin 3 → ℝ) →L[ℝ] R3).analyticAt 0) (by simp)
  have hr (x : Fin 3 → ℝ) : ‖eqv.symm x‖ ^ 2 = sqR x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  have hc : Continuous (fun x : Fin 3 → ℝ => 1 - m^2 * sqR x) := by
    unfold sqR
    fun_prop
  have hnz : ∀ᶠ x : Fin 3 → ℝ in 𝓝 0, 1 - m^2 * sqR x ≠ 0 :=
    hc.continuousAt.eventually_ne (by simp [sqR])
  have h : (fun x => F x - 1 * m) =ᶠ[𝓝 0] fun x => sqR x * (m^2 * F x) := by
    filter_upwards [hnz] with x hx
    simp only [F,Function.comp_apply,schwPot,hr]
    field_simp
    ring
  have heq : taylorTensor n (fun x => F x - 1 * m) =
      taylorTensor n (fun x => sqR x * (m^2 * F x)) := by
    ext i
    simp only [taylorTensor]
    rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  have hz : taylorTensor n (fun _ => m) = 0 := by
    ext i
    simp [taylorTensor,iteratedFDeriv_const_of_ne hn.ne']
  rw [taylorTensor_sub_smul hF analyticAt_const 1 n,hz,smul_zero,sub_zero] at heq
  change stfProj n (taylorTensor n F) = _
  rw [heq]
  exact stfProj_taylorTensor_sqR_mul (analyticAt_const.mul hF) n

end StationaryEnds.Elliptic
