module

public import StationaryEnds.RiemannianAppendix.SpinGeodesicCost

/-!
# Scaled curvature and edge estimates for a regular phase
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open MetricConnection Blowdown

def volumeBudget (M H δ : ℝ) := M * H + 2 * H^2 / δ

def edgeBudget (H D w L : ℝ) := H + H * (9 * L * (10 * D / w))

theorem volumeBudget_nonneg {M H δ : ℝ} (hM : 0 < M) (hH : 0 ≤ H) (hδ : 0 < δ) :
    0 ≤ volumeBudget M H δ := by unfold volumeBudget; positivity

theorem edgeBudget_nonneg {H D w L : ℝ} (hH : 0 ≤ H) (hD : 0 < D)
    (hw : 0 < w) (hL : 0 < L) : 0 ≤ edgeBudget H D w L := by unfold edgeBudget; positivity

private theorem scaled_curvature {R M δ H q a b c s : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hl : δ ≤ R * q) (hq : R * q ≤ H)
    (hs : |s| ≤ M/R^2) (ha : R^2 * |a| ≤ H) (hb : R^2 * |b| ≤ H)
    (hc : R^2 * |c| ≤ H) :
    q * |s + (a*b-c^2)/q^2| ≤ volumeBudget M H δ / R^3 := by
  have hq₀ := pos_of_mul_pos_right (hδ.trans_le hl) hR.le
  have hH := (hδ.trans_le hl).trans_le hq
  have ht : q ≤ H/R := (le_div_iff₀ hR).mpr (by rwa [mul_comm])
  have hd : δ/R ≤ q := (div_le_iff₀' hR).mpr hl
  have h₁ : |a| ≤ H/R^2 := (le_div_iff₀' (by positivity)).mpr ha
  have h₂ : |b| ≤ H/R^2 := (le_div_iff₀' (by positivity)).mpr hb
  have h₃ : |c| ≤ H/R^2 := (le_div_iff₀' (by positivity)).mpr hc
  have hdet : |a*b-c^2| ≤ 2*(H/R^2)^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_pow]
    have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    linarith
  calc
    _ ≤ q * (|s| + |(a*b-c^2)/q^2|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hq₀.le
    _ = q * |s| + |a*b-c^2|/q := by
      rw [abs_div,abs_of_nonneg (sq_nonneg q)]
      field_simp
    _ ≤ (H/R)*(M/R^2) + 2*(H/R^2)^2/(δ/R) :=
      add_le_add (mul_le_mul ht hs (abs_nonneg _) (by positivity))
        (div_le_div₀ (by positivity) hdet (by positivity) hd)
    _ = _ := by unfold volumeBudget; field_simp

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {x : E3} {u k : E3 → ℝ} {D₁ : Stokes.Form E3} {R H : ℝ}

theorem Representative.derivative_estimate (hu : Representative D₁ x u)
    (hj : ∀ v w, g x v v = 1 → g x w w = 1 → R * |D₁ x v| ≤ H ∧
      R^2 * |fderiv ℝ D₁ x v w - D₁ x (C.Γ x v w)| ≤ H) :
    R * √(C.gradientSq u x) ≤ H := by
  have hh := (hj (C.axis u x 2) (C.axis u x 2)
    (by simp [C.axis_pair]) (by simp [C.axis_pair])).1
  rwa [← hu.2.self_of_nhds,← C.gradient_pair,C.normal_pair,ite_eq_left rfl,
    abs_of_nonneg (sqrt_nonneg _)] at hh

theorem Representative.hessian_estimate (hu : Representative D₁ x u)
    (hj : ∀ v w, g x v v = 1 → g x w w = 1 → R * |D₁ x v| ≤ H ∧
      R^2 * |fderiv ℝ D₁ x v w - D₁ x (C.Γ x v w)| ≤ H)
    (v w : E3) (hv : g x v v = 1) (hw : g x w w = 1) :
    R^2 * |C.hessian u x v w| ≤ H := by
  rw [C.hessian_eq hu.1,hu.2.fderiv_eq,hu.2.self_of_nhds]
  exact (hj v w hv hw).2

theorem volume_cost {M δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hs : |C.sectionCurvature u x| ≤ M/R^2)
    (hj : ∀ v w, g x v v = 1 → g x w w = 1 → R * |D₁ x v| ≤ H ∧
      R^2 * |fderiv ℝ D₁ x v w - D₁ x (C.Γ x v w)| ≤ H)
    (hlow : ∃ v, g x v v = 1 ∧ δ ≤ R * |D₁ x v|) (hu : Representative D₁ x u) :
    bulkCost C u x ≤ volumeBudget M H δ * density (g x) / R^3 := by
  obtain ⟨v,hv,hd⟩ := hlow
  rw [← hu.2.self_of_nhds] at hd
  have hl := hd.trans (mul_le_mul_of_nonneg_left (derivative_bound C hv) hR.le)
  have h (i j : Fin 3) : R^2 * |C.components u x i j| ≤ H :=
    hu.hessian_estimate C hj (C.axis u x i) (C.axis u x j)
      (by simp [C.axis_pair]) (by simp [C.axis_pair])
  have he := scaled_curvature hR hδ hl (hu.derivative_estimate C hj) hs
    (h 0 0) (h 1 1) (h 0 1)
  rw [sq_sqrt (C.gradientSq_nonneg _ _)] at he
  rw [bulkCost,mul_assoc,mul_comm (volumeBudget _ _ _),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (sqrt_nonneg _)

theorem edge_cost {B : ℝ} {v : E3} (hR : 0 < R)
    (hj : ∀ v w, g x v v = 1 → g x w w = 1 → R * |D₁ x v| ≤ H ∧
      R^2 * |fderiv ℝ D₁ x v w - D₁ x (C.Γ x v w)| ≤ H)
    (hB : |C.hessian k x v v| / √(C.gradientSq k x) ≤ B / R)
    (hu : Representative D₁ x u) (hv : g x v v = 1) :
    boundaryCost C u k x v ≤ (H + H * B) / R^2 := by
  have hh : |C.hessian u x v v| ≤ H/R^2 :=
    (le_div_iff₀' (by positivity)).mpr (hu.hessian_estimate C hj _ _ hv hv)
  have hd : √(C.gradientSq u x) ≤ H/R :=
    (le_div_iff₀' hR).mpr (hu.derivative_estimate C hj)
  refine (add_le_add hh (mul_le_mul hd hB (by positivity) ((sqrt_nonneg _).trans hd))).trans_eq ?_
  field_simp

end StationaryEnds.RiemannianAppendix.Cut.Spin
