module

public import StationaryEnds.EikonalUniqueness
public import StationaryEnds.Theorem1Classification

/-!
# Conformal Ricci equation in the initial chart

Write the orbit metric as Ω⁻² h in arbitrary coordinates. The identity below
specializes the full coordinate conformal Ricci formula before taking any limit
at the added point. In particular it does not assume a radial gauge for Ω.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Unrestricted Matrix

noncomputable section

variable {Ω : Point → ℝ} {g H : Point → Mat} {x : Point}

/-- The multiplier taking the completion metric to the physical orbit metric. -/
def factor (Ω : Point → ℝ) (x : Point) : ℝ := (Ω x ^ 2)⁻¹

/-- Coordinate Hessian for an arbitrary metric and inverse. -/
def hessian (Ω : Point → ℝ) (g H : Point → Mat) (i j : Fin 3) (x : Point) : ℝ :=
  pd i (pd j Ω) x - ∑ m, christoffel g H m i j x * pd m Ω x

def lap (Ω : Point → ℝ) (g H : Point → Mat) (x : Point) : ℝ :=
  ∑ i, ∑ j, H x i j * hessian Ω g H i j x

def energy (Ω : Point → ℝ) (H : Point → Mat) (x : Point) : ℝ :=
  ∑ i, ∑ j, H x i j * (pd i Ω x * pd j Ω x)

private theorem factor_ne (hn : Ω x ≠ 0) : factor Ω x ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ hn)

private theorem factor_analytic (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0) :
    AnalyticAt ℝ (factor Ω) x := (ha.pow 2).inv (pow_ne_zero _ hn)

theorem factor_phi (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0) (i : Fin 3) :
    confPhi (factor Ω) i x = -(pd i Ω x) / Ω x := by
  have he : (fun y => factor Ω y * (Ω y * Ω y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [ha.continuousAt.eventually_ne hn] with y hy
    simp [factor, ← sq, hy]
  have hh := pd_eventually_const he i
  have hd := ha.differentiableAt
  rw [pd_mul (factor_analytic ha hn).differentiableAt (hd.fun_mul hd), pd_mul hd hd] at hh
  simp only [confPhi, factor] at hh ⊢
  field_simp at hh ⊢
  linear_combination hh

private theorem factor_pd_phi (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0) (i j : Fin 3) :
    pd i (confPhi (factor Ω) j) x =
      -(pd i (pd j Ω) x) / Ω x + pd i Ω x * pd j Ω x / Ω x ^ 2 := by
  have he : (fun y => confPhi (factor Ω) j y * Ω y) =ᶠ[𝓝 x] fun y => -1 * pd j Ω y := by
    filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually_ne hn] with y h hy
    rw [factor_phi h hy]
    field_simp
  have hh := pd_congr he i
  have hf := (contDiffAt_confPhi (factor_analytic ha hn).contDiffAt (factor_ne hn) j)
    |>.differentiableAt (by norm_num)
  rw [pd_mul hf ha.differentiableAt, factor_phi ha hn, pd_const_mul
    (analyticAt_pd ha j).differentiableAt] at hh
  field_simp at hh ⊢
  linear_combination hh

private theorem factor_hess (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0) (g H : Point → Mat)
    (i j : Fin 3) :
    pd i (confPhi (factor Ω) j) x -
        ∑ m, christoffel g H m i j x * confPhi (factor Ω) m x =
      -(hessian Ω g H i j x) / Ω x + pd i Ω x * pd j Ω x / Ω x ^ 2 := by
  have hsum : ∑ m, christoffel g H m i j x * confPhi (factor Ω) m x =
      -(∑ m, christoffel g H m i j x * pd m Ω x) / Ω x := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by rw [factor_phi ha hn]; ring
  rw [hsum, factor_pd_phi ha hn, hessian]
  ring

private theorem factor_trace (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0) (g H : Point → Mat) :
    (∑ i, ∑ j, H x i j * (pd i (confPhi (factor Ω) j) x -
       ∑ m, christoffel g H m i j x * confPhi (factor Ω) m x)) +
      (∑ m, confPhi (factor Ω) m x * (H x *ᵥ fun l => confPhi (factor Ω) l x) m) =
      -(lap Ω g H x) / Ω x + 2 * energy Ω H x / Ω x ^ 2 := by
  simp only [factor_hess ha hn]
  simp only [factor_phi ha hn, mulVec, dotProduct,
    lap, energy, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Ω times the orbit Ricci tensor has one Hessian term and one pure-trace term. -/
theorem conformal_ricci (hg : MetricC3 g H x) (ha : AnalyticAt ℝ Ω x) (hn : Ω x ≠ 0)
    (i j : Fin 3) :
    Ω x * ricci (confMetric (factor Ω) g) (confInv (factor Ω) H) j i x =
    Ω x * ricci g H j i x + hessian Ω g H i j x +
      (lap Ω g H x - 2 * energy Ω H x / Ω x) * g x i j := by
  rw [hg.ricci_conf (factor_analytic ha hn).contDiffAt (factor_ne hn)]
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) - 2 = 1 by norm_num, one_mul]
  rw [factor_trace ha hn, factor_hess ha hn, factor_phi ha hn, factor_phi ha hn]
  field_simp
  ring

end

end StationaryEnds.Eikonal
