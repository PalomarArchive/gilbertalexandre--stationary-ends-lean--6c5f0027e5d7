module

public import StationaryEnds.RiemannianAppendix.PhaseBand
public import StationaryEnds.RiemannianAppendix.SpinScaledCost

/-!
# Physical second fundamental form of a signed cut
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {R a D w L : ℝ} {T : RegularCut o R a D w}

namespace Spin

/-- Translating the defining level and scaling it with either sign
preserves the absolute normal curvature. -/
theorem signed_curvature (C : MetricConnection g) {u : E3 → ℝ}
    {x : E3} (hu : ContDiffAt ℝ ∞ u x) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (v : E3) :
    let k := fun y => c * (u y - t)
    |C.hessian k x v v| / √(C.gradientSq k x) =
      |C.hessian u x v v| / √(C.gradientSq u x) := by
  let k := fun y => c * (u y - t)
  have hk : ContDiffAt ℝ ∞ k x := contDiffAt_const.mul (hu.sub contDiffAt_const)
  have he : fderiv ℝ k =ᶠ[𝓝 x] c • fderiv ℝ u := by
    filter_upwards [(hu.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    unfold k
    rw [fderiv_const_mul ((hy.differentiableAt one_ne_zero).sub_const t),fderiv_sub_const]
    rfl
  have hg : C.gradient k x = c • C.gradient u x := by
    rw [MetricConnection.gradient,he.self_of_nhds,Pi.smul_apply,map_smul]
    rfl
  have hh : C.hessian k x v v = c * C.hessian u x v v := by
    rw [C.hessian_eq hk,C.hessian_eq hu,he.fderiv_eq,he.self_of_nhds,
      fderiv_const_smul ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
    simp [mul_sub]
  have hs : C.gradientSq k x = c^2 * C.gradientSq u x := by
    simp only [gradientSq,hg,map_smul,smul_apply,smul_eq_mul]
    ring
  dsimp only
  rw [hh,hs,abs_mul,sqrt_mul (sq_nonneg c),sqrt_sq_eq_abs]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

end Spin

theorem GradientFlow.unit_second_form (F : GradientFlow C Φ T)
    (hR : 0 < R) (hw : 0 < w) (hD : 0 < D) (hL : 0 < L)
    (hb : T.Bounds C Φ L) {x : E3} (hx : x ∈ T.strip Φ)
    {v : E3} (hv : g x v v = 1) :
    |C.hessian (T.pull Φ) x v v| / √(C.gradientSq (T.pull Φ) x) ≤
      (9 * L * (10 * D / w)) / R := by
  have hcomp (i j : Fin 3) : |C.components (T.pull Φ) x i j| ≤ L/R^2 := by
    have he := hb.hessian x hx i j
    rw [RegularCut.metricHessian,Φ.symm_apply_apply,abs_mul,
      abs_of_pos (by positivity : 0 < R^2)] at he
    exact (le_div_iff₀' (by positivity)).mpr he
  have hh := C.adapted_bound (f := T.pull Φ) (C.gradient (T.pull Φ)) hcomp v
  rw [hv,mul_one] at hh
  have ht := (Collars.gradient (C := T) hw hD (x := Φ x) hx).2
  rw [F.grad x hx] at ht
  calc
    _ = |C.hessian (T.pull Φ) x v v| * (1/(R * √(C.gradientSq (T.pull Φ) x))) * R := by
      field_simp
    _ ≤ (9*(L/R^2)) * (10*D/w) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul hh ht (by positivity) (by positivity)) hR.le
    _ = _ := by field_simp

variable [BorelSpace X] [LocallyConnectedSpace X]

theorem Angles.unit_second_form {P : Side T.core}
    (Y : Angles Φ P) (B : MetricFace C Φ μ P) (Q : Truncation.Controls g Φ D L)
    (hb : T.Bounds C Φ L) (z : Plane) {v : E3} (hv : g (Y.u z) v v = 1) :
    let k := fun y => T.t - T.pull Φ y
    |C.hessian k (Y.u z) v v| / √(C.gradientSq k (Y.u z)) ≤ (9 * L * (10 * D / w)) / R := by
  have hx : Y.u z ∈ T.strip Φ := by
    simpa using GradientFlow.face_strip (Φ := Φ) B.scale B.regular
      (P.frontier_subset (T.closed B.scale) (Y.mem z))
  dsimp only
  rw [show (fun y => T.t - T.pull Φ y) =
      (fun y => (-1:ℝ) * (T.pull Φ y - T.t)) from funext fun _ => by ring,
    Spin.signed_curvature C (B.F.regular _ hx) (by norm_num)]
  exact B.F.unit_second_form B.scale B.regular Q.D_pos Q.L_pos hb hx hv

namespace Truncation

variable {r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G) (Q : Controls g Φ D L)

include Q

theorem unit_second_form {i : J.Index} (Y : J.Orient i)
    (z : Plane) {v : E3} (hv : g (Y.A.u z) v v = 1) :
    |C.hessian (J.defining i ∘ Φ) (Y.A.u z) v v| /
      √(C.gradientSq (J.defining i ∘ Φ) (Y.A.u z)) ≤
      (9 * L * (10 * D / w)) / decade n J.k := by
  let T := A.T (J.level i)
  have hx : Y.A.u z ∈ T.strip Φ := by
    simpa using J.surface_strip (i := i) (Y.A.mem z)
  have hc : J.direction i * 10 ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mp (by rw [J.factor]; norm_num)) (by norm_num)
  have he : J.defining i ∘ Φ = fun x => (J.direction i * 10) * (T.pull Φ x - T.t) := by
    funext x
    exact (mul_assoc _ _ _).symm
  rw [he,Spin.signed_curvature C ((A.F _).regular _ hx) hc]
  have hD := Q.D_pos
  have hL := Q.L_pos
  refine ((A.F _).unit_second_form (decade_pos _ _) hw hD hL (A.bounds _) hx hv).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (decade_pos _ _) (J.scale_bound i).1

open Spin

theorem edge_bound {D₁ : Stokes.Form E3} {H : ℝ}
    (hj : ∀ x ∈ Φ ⁻¹' J.S, ∀ u v, g x u u = 1 → g x v v = 1 →
      decade n J.k * |D₁ x u| ≤ H ∧
      decade n J.k ^ 2 * |fderiv ℝ D₁ x u v - D₁ x (C.Γ x u v)| ≤ H)
    {i : J.Index} (Y : J.Orient i) :
    BoundaryBound C Y.A.u (J.defining i ∘ Φ) D₁
      (fun z => edgeBudget H D w L * areaElement g Y.A.u z / (decade n J.k)^2) := by
  intro z _ u hu v hv
  have ht := J.unit_second_form Q Y z hv.1
  have hh := edge_cost C (decade_pos _ _) (hj _ ((J.spinDefining Y).mem z)) ht hu hv.1
  dsimp only
  rw [mul_comm (edgeBudget _ _ _ _),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
