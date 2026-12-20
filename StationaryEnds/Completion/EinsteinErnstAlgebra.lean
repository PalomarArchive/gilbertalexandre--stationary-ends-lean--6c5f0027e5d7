module

public import StationaryEnds.Completion.EinsteinErnstContraction
public import StationaryEnds.InnerContraction
public import StationaryEnds.RadialGauge

/-!
# Pointwise Einstein–Ernst equations and analytic reconstruction

The two algebraic fixed-point equations recover the reciprocal and inverse
in the physical system. Evaluating the factored metric equations recovers
the unfactored radial equation pointwise and removes the trace quotient.
The last theorem lifts every controlled formula to the nested scale.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def vec (y : R3) : Fin 3 → ℝ := fun i => y i

noncomputable def atPoint (D : Tensor) (V : State) (y : R3) : Mat3 :=
  Matrix.of fun i j => D i j V y

noncomputable def W (V : State) (y : R3) : Mat3 :=
  factoredW (atPoint A V y) (z V y) (vec y)

theorem atPoint_apply (D : Tensor) (V : State) (y : R3) (i j : Fin 3) :
    atPoint D V y i j = D i j V y := rfl

theorem s_rad (V : State) (y : R3) : s V y = radS (vec y) := by
  simp only [s, x, Finset.sum_apply, Pi.mul_apply, cproj_apply, vec, radS, dotProduct]

theorem radS_norm (y : R3) : radS (vec y) = ‖y‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [radS, vec, dotProduct, sq]

theorem s_norm (V : State) (y : R3) : s V y = ‖y‖^2 :=
  (s_rad V y).trans (radS_norm y)

theorem s_smul (V : State) (t : ℝ) (y : R3) : s V (t • y) = t^2 * s V y := by
  simp [s_norm, norm_smul, mul_pow, sq_abs]

theorem at_g (V : State) (y : R3) : atPoint g V y = 1 + atPoint h V y := by
  ext i j
  simp only [atPoint_apply, g, eye, num, Pi.add_apply, Matrix.add_apply, Matrix.one_apply]

theorem at_gi (V : State) (y : R3) :
    atPoint gi V y = 1 + (atPoint corr V y - atPoint h V y) := by
  ext i j
  simp only [atPoint_apply, gi, eye, num, invH, Pi.add_apply, Pi.sub_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]

theorem at_nextCorr (V : State) (y : R3) :
    atPoint nextCorr V y = atPoint h V y * (atPoint h V y - atPoint corr V y) := by
  ext i j
  simp only [atPoint_apply, nextCorr, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply,
    Matrix.mul_apply, Matrix.sub_apply]

theorem tr_eval (D : Tensor) (V : State) (y : R3) :
    tr D V y = (atPoint gi V y * atPoint D V y).trace := by
  simp only [tr, Matrix.trace, Matrix.diag_apply, Finset.sum_apply, Pi.mul_apply,
    Matrix.mul_apply, atPoint_apply]

theorem HX_eval (V : State) (y : R3) (i : Fin 3) :
    HX i V y = (atPoint H V y *ᵥ vec y) i := by
  simp only [HX, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply, x,
    cproj_apply, atPoint_apply, vec]

theorem HXX_eval (V : State) (y : R3) :
    HXX V y = vec y ⬝ᵥ (atPoint H V y *ᵥ vec y) := by
  simp only [HXX, dotProduct, Finset.sum_apply, Pi.mul_apply, HX_eval, x, cproj_apply, vec]

theorem at_KH (V : State) (y : R3) :
    atPoint KH V y = KopR (s V y) (vec y) (atPoint g V y) (atPoint gi V y) (atPoint H V y) := by
  ext i j
  simp only [atPoint_apply, KH, KopR, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, tr_eval, HXX_eval,
    HX_eval, x, cproj_apply, num, vec]
  ring

theorem at_quadratic (V : State) (y : R3) :
    atPoint quadratic V y = atPoint A V y * atPoint gi V y * atPoint A V y := by
  ext i j
  simp only [atPoint_apply, quadratic, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem H_symm (V : State) (y : R3) : (atPoint H V y)ᵀ = atPoint H V y := by
  ext i j
  simp only [Matrix.transpose_apply, atPoint_apply, H, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]
  rw [mul_comm (v j V y) (v i V y)]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem p_nonneg (V : State) (y : R3) : 0 ≤ p V y := by
  simp only [p, Finset.sum_apply, Pi.mul_apply]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem density_pos (V : State) (y : R3) : 0 < 1 + 4 * s V y * p V y := by
  rw [s_norm]
  have := p_nonneg V y
  positivity

theorem inverse_iff (V : State) (y : R3) :
    atPoint g V y * atPoint gi V y = 1 ↔ atPoint nextCorr V y = atPoint corr V y := by
  rw [at_g, at_gi, at_nextCorr]
  generalize atPoint h V y = a
  generalize atPoint corr V y = b
  rw [show (1+a) * (1+(b-a)) = 1 + (b - a*(a-b)) by noncomm_ring]
  rw [add_eq_left, sub_eq_zero, eq_comm]

theorem reciprocal_iff (V : State) (y : R3) :
    invD V y = (1 + 4 * s V y * p V y)⁻¹ ↔ nextRecip V y = recip V y := by
  have hpos := (density_pos V y).ne'
  rw [← one_div, eq_div_iff hpos]
  simp only [invD, num, nextRecip, Pi.add_apply, Pi.mul_apply]
  constructor <;> intro h <;> linarith

theorem sigma_eval (V : State) (y : R3) (hgi : atPoint gi V y *ᵥ vec y = vec y) :
    (atPoint gi V y * W V y).trace = s V y * sigma V y := by
  rw [W, factoredW, radXXT, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_vecMulVec, hgi, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, sigma, Pi.add_apply, Pi.add_apply, tr_eval, s_rad, radS]
  simp only [smul_eq_mul]
  ring

/-- The integrands in the two radial averages. -/
noncomputable def rawA (i j : Fin 3) : Expr :=
  num (-2) * PiE * g i j - num 4 * KH i j + num (1/2) * s * quadratic i j

noncomputable def rawZ : Expr := num 2 * PiE - num (1/2) * s * (z * z)

theorem at_rawA (V : State) (y : R3) :
    atPoint rawA V y = rhsAR (s V y) (vec y) (PiE V y) (atPoint A V y) (atPoint g V y)
      (atPoint gi V y) (atPoint H V y) := by
  rw [rhsAR, ← at_KH, ← at_quadratic]
  ext i j
  simp only [atPoint_apply, rawA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, num]

theorem rawZ_eval (V : State) (y : R3) :
    rawZ V y = rhsZR (s V y) (PiE V y) (z V y) := rfl

variable {V : State} {b : Fields (Fin 2)} {y : R3}

theorem inverse (he : Equations system b V) (hy : y ∈ B) :
    atPoint g V y * atPoint gi V y = 1 := by
  rw [inverse_iff]
  ext i j
  exact he.2 (.inv i j) hy

theorem inverse_left (he : Equations system b V) (hy : y ∈ B) :
    atPoint gi V y * atPoint g V y = 1 :=
  mul_eq_one_comm.mp (inverse he hy)

theorem reciprocal (he : Equations system b V) (hy : y ∈ B) :
    invD V y = (1 + 4 * s V y * p V y)⁻¹ :=
  (reciprocal_iff V y).mpr (he.2 .recip hy)

theorem A_averages (he : Equations system b V) (hy : y ∈ B) (i j : Fin 3) :
    radAvg 1 (rawA i j V) y = A i j V y := he.2 (.mat i j) hy

theorem z_averages (he : Equations system b V) (hy : y ∈ B) :
    radAvg 1 (rawZ V) y = z V y := he.2 .z hy

/-- The full, unfactored right hand side of the radial Einstein equation. -/
noncomputable def rhsW (s P : ℝ) (X : Fin 3 → ℝ) (g gi H W : Mat3) : Mat3 :=
  -(2 : ℝ) • (P • (s • g - vecMulVec X X) + (2 : ℝ) • (s • KopR s X g gi H)) +
    (1 / 2 : ℝ) • (W * gi * W)

theorem at_rhsW (V : State) (y : R3)
    (hA : atPoint A V y *ᵥ vec y = -z V y • vec y)
    (hAs : (atPoint A V y)ᵀ = atPoint A V y)
    (hgi : atPoint gi V y *ᵥ vec y = vec y)
    (hgis : (atPoint gi V y)ᵀ = atPoint gi V y) :
    factoredW (atPoint rawA V y) (rawZ V y) (vec y) =
      rhsW (s V y) (PiE V y) (vec y) (atPoint g V y) (atPoint gi V y) (atPoint H V y) (W V y) := by
  rw [at_rawA, rawZ_eval, W, factoredW, factoredW, radXXT, ← s_rad V]
  exact radial_metric_identity _ _ _ _ _ _ _ _ (s_rad V y).symm hA hAs hgi hgis

end Ernst

theorem Bound.analytic {μ D : ℝ} {lo : 0 < μ} {hi : μ < 1} {hD : 1 ≤ D}
    {j : ℕ} {u : Scalar} {C : ℝ} (hu : Bound (.nested lo hi hD) j C u) :
    AnalyticOnNhd ℝ u (ball 0 (1/2)) :=
  analyticOnNhd_of_xNorm (μ := μ) (j := j) (zero_lt_one.trans_le hD)
    hu.nonneg hu.regular hu.size

/-- Lift every finite solution to the nested scale. This supplies analytic
control of the radial averages used in the metric reconstruction. -/
theorem nested_of_small {α β : Type} [Fintype α] [Fintype β]
    {F : System α β} {μ : ℝ} (lo : 0 < μ) (hi : μ < 1)
    (hF : ∀ i, Estimate level (output i) 2 (F i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U, InBall (.finite lo hi) level δ U → ∀ b, Equations F b U →
      ∃ D R : ℝ, ∃ hD : 1 ≤ D, 0 < R ∧ R ≤ 1 ∧ InBall (.nested lo hi hD) level R U := by
  obtain ⟨P,D,hD,hL,hX⟩ := linear_estimates lo hi
  obtain ⟨K,hK,hE⟩ := common_estimate hF
  obtain ⟨δ,H,h⟩ := choose_radius hL.one hK
  refine ⟨min δ H, lt_min h.pos h.trace, fun U hu b he => ?_⟩
  have hb : ∀ i, traceNorm μ (b i) ≤ ENNReal.ofReal H := by
    intro i
    have e := he.1 i
    exact (traceNorm_le e.regular e.continuous e.trace).trans
      (((hu (.inl i)).mono (min_le_right _ _)).size)
  have hx : Data (.nested lo hi hD) F b P K δ H := ⟨hX _ le_rfl hD,h,hE,hb⟩
  have hc : Data (.finite lo hi) F b P K δ H := ⟨hL,h,hE,hb⟩
  obtain ⟨V,hv,e⟩ := hx.solve
  exact ⟨D,δ,hD,h.pos,h.le,hv.congr (hc.unique (hu.mono (min_le_left _ _)) hv.finite he e)⟩

namespace Ernst

theorem analytic_formulas {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V, InBall (.finite lo hi) level δ V →
      ∀ b, Equations system b V →
      ∀ j k F, Est j k F → AnalyticOnNhd ℝ (F V) (ball 0 (1/2)) := by
  obtain ⟨δ,hδ,h⟩ := nested_of_small lo hi system_est
  refine ⟨δ,hδ,fun V hv b he j k F hF => ?_⟩
  obtain ⟨D,R,hD,hR,hR1,hv'⟩ := h V hv b he
  obtain ⟨C,hC⟩ := hF
  exact (hC.size _ _ hR hR1 V hv').analytic

end Ernst

end StationaryEnds.Completion.Coupled
