module

public import StationaryEnds.Completion.EinsteinErnstAlgebra

/-!
# The closed radial gauge in the coupled fixed point

Symmetric matrices and the constraint A x = −z x are preserved by radial
averaging and by the two metric integrands. Updating the correction by
h g⁻¹ h preserves symmetry throughout the iteration. Pointwise convergence
then gives the constraints for the limiting metric.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

variable {V : State} {y : R3} {t : ℝ}

theorem vec_smul (t : ℝ) (y : R3) : vec (t • y) = t • vec y := rfl

theorem ray_mem (hy : y ∈ B) (ht : t ∈ Ioo (0:ℝ) 1) : t • y ∈ B :=
  smul_mem_ball_zero hy ht.1.le ht.2.le

theorem ray_integrable {u : Scalar} (c : ℕ) (hu : ContinuousOn u B) (hy : y ∈ B) :
    IntervalIntegrable (fun t : ℝ => t^(c-1) * u (t • y)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ((continuous_pow _).continuousOn.mul
    (hu.comp (continuous_id.smul continuous_const).continuousOn ?_))
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact smul_mem_ball_zero hy ht.1 ht.2

/-- The coupled linear constraint on a factor pair. -/
structure Factored (V : State) (D : Tensor) (u : Expr) : Prop where
  symm : ∀ y ∈ B, (atPoint D V y)ᵀ = atPoint D V y
  axis : ∀ y ∈ B, atPoint D V y *ᵥ vec y = -u V y • vec y

variable {D : Tensor} {u : Expr}

theorem Factored.averaged (hf : Factored V D u) (hd : ∀ i j, ContinuousOn (D i j V) B)
    (c : ℕ) : Factored V (fun i j => radial c (D i j)) (radial c u) := by
  constructor
  · intro y hy
    ext i j
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have he := hf.symm _ (ray_mem hy ht)
    exact congrArg (t^(c-1) * ·) (congrArg (fun M : Mat3 => M i j) he)
  · intro y hy
    ext i
    simp only [Matrix.mulVec, dotProduct, atPoint_apply, radial, radAvg,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum (fun j _ =>
      (ray_integrable c (hd i j) hy).mul_const ((vec y) j)), neg_mul,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have he := hf.axis _ (ray_mem hy ht)
    rw [vec_smul, Matrix.mulVec_smul, smul_comm] at he
    have he' := congrFun (smul_right_injective _ ht.1.ne' he) i
    simp only [Matrix.mulVec, dotProduct, atPoint_apply, Pi.smul_apply, smul_eq_mul] at he'
    simp only [mul_assoc, ← Finset.mul_sum, he']
    ring

/-- Along every iterate the inverse correction is symmetric and radial-null. -/
structure Gauge (V : State) : Prop extends Factored V A z where
  corr_symm : ∀ y ∈ B, (atPoint corr V y)ᵀ = atPoint corr V y
  corr_radial : ∀ y ∈ B, atPoint corr V y *ᵥ vec y = 0

theorem Factored.W_symmetric (hf : Factored V D u) (hy : y ∈ B) :
    (factoredW (atPoint D V y) (u V y) (vec y))ᵀ = factoredW (atPoint D V y) (u V y) (vec y) := by
  simp only [factoredW, radXXT, Matrix.transpose_add, Matrix.transpose_smul, hf.symm y hy,
    Matrix.transpose_vecMulVec]

theorem Factored.W_radial (hf : Factored V D u) (hy : y ∈ B) :
    factoredW (atPoint D V y) (u V y) (vec y) *ᵥ vec y = 0 :=
  factoredW_mulVec_self _ _ _ (hf.axis y hy)

theorem h_factored (V : State) (y : R3) :
    atPoint h V y = factoredW (atPoint (fun i j => radial 2 (A i j)) V y)
      (radial 2 z V y) (vec y) := by
  ext i j
  simp only [atPoint_apply, h, factoredW, radXXT, s_rad, x, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, cproj_apply, vec]
  ring

variable {S : Scale} {δ : ℝ}

theorem Gauge.h_symm (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    (atPoint h V y)ᵀ = atPoint h V y := by
  rw [h_factored]
  exact (hf.toFactored.averaged (fun i j => (hv (.inr (.mat i j))).cont) 2).W_symmetric hy

theorem Gauge.h_radial (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    atPoint h V y *ᵥ vec y = 0 := by
  rw [h_factored]
  exact (hf.toFactored.averaged (fun i j => (hv (.inr (.mat i j))).cont) 2).W_radial hy

theorem Gauge.g_symm (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    (atPoint g V y)ᵀ = atPoint g V y := by
  rw [at_g, Matrix.transpose_add, Matrix.transpose_one, hf.h_symm hv hy]

theorem Gauge.gi_symm (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    (atPoint gi V y)ᵀ = atPoint gi V y := by
  rw [at_gi, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    hf.h_symm hv hy, hf.corr_symm _ hy]

theorem Gauge.g_radial (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    atPoint g V y *ᵥ vec y = vec y := by
  rw [at_g, Matrix.add_mulVec, Matrix.one_mulVec, hf.h_radial hv hy, add_zero]

theorem Gauge.gi_radial (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    atPoint gi V y *ᵥ vec y = vec y := by
  rw [at_gi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, hf.h_radial hv hy,
    hf.corr_radial _ hy, sub_zero, add_zero]

theorem Gauge.KH_symm (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    (atPoint KH V y)ᵀ = atPoint KH V y := by
  rw [at_KH, KopR]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, H_symm, hf.g_symm hv hy]
  abel

theorem Gauge.KH_radial (hf : Gauge V) (hv : InBall S level δ V) (hy : y ∈ B) :
    atPoint KH V y *ᵥ vec y = 0 := by
  rw [at_KH, KopR_mulVec _ _ _ _ _ (s_rad V y).symm 0
    (by rw [hf.g_radial hv hy, smul_zero, add_zero]), smul_zero, smul_zero]

theorem Gauge.integrands (hf : Gauge V) (hv : InBall S level δ V) : Factored V rawA rawZ := by
  constructor
  · intro y hy
    rw [at_rawA, rhsAR, ← at_KH]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, hf.g_symm hv hy, hf.KH_symm hv hy, hf.gi_symm hv hy,
      hf.symm y hy, Matrix.mul_assoc]
  · intro y hy
    rw [at_rawA, rhsAR, ← at_KH, rawZ_eval, rhsZR, s_rad]
    simp only [smul_eq_mul, one_div, inv_mul_eq_div, ← sq]
    exact factored_constraint_preserved _ _ _ _ _ _ _ (hf.axis y hy) (hf.g_radial hv hy)
      (hf.gi_radial hv hy) (hf.KH_radial hv hy)

theorem rawA_est (i j : Fin 3) : Est 1 2 (rawA i j) :=
  ((((num_est _ _).mul pi_est).mul (g_est i j)).sub ((num_est _ _).mul (KH_est i j))).add
    (((num_est _ _).mul s_est).mul (quadratic_est i j))

theorem rawZ_est : Est 1 2 rawZ :=
  ((num_est _ _).mul pi_est).sub (((num_est _ _).mul s_est).mul (z_est.mul z_est))

theorem est_cont (hv : InBall S level δ V) (hδ : 0 < δ) (hle : δ ≤ 1)
    {F : Expr} {j k : ℕ} (he : Est j k F) : ContinuousOn (F V) B := by
  obtain ⟨C,hC⟩ := he
  exact (hC.size S δ hδ hle V hv).cont

/-- The inverse identity h g⁻¹ h = g⁻¹ − I + h is convenient during Picard
iteration because this update is symmetric even when h and g⁻¹ do not commute. -/
noncomputable def sandwich (i j : Fin 3) : Expr := ∑ a, ∑ b, h i a * gi a b * h b j

theorem sandwich_est (i j : Fin 3) : Est 1 2 (sandwich i j) :=
  Estimate.sum _ _ fun a => Estimate.sum _ _ fun b =>
    ((h_est i a).mul (gi_est a b)).mul (h_est b j)

theorem at_sandwich (V : State) (y : R3) :
    atPoint sandwich V y = atPoint h V y * atPoint gi V y * atPoint h V y := by
  ext i j
  simp only [atPoint_apply, sandwich, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

noncomputable def inner : Aux → Expr
  | .mat i j => nextA i j
  | .z => nextZ
  | .inv i j => sandwich i j
  | .recip => nextRecip

theorem inner_est : ∀ i, Est 1 2 (inner i)
  | .mat i j => nextA_est i j
  | .z => nextZ_est
  | .inv i j => sandwich_est i j
  | .recip => nextRecip_est

/-- Update only the metric and reciprocal fields. -/
noncomputable def step (U : Fields (Fin 2)) (V : State) : State
  | .inl i => U i
  | .inr i => inner i V

theorem Gauge.step_closed (hf : Gauge V) (hv : InBall S level δ V)
    (hδ : 0 < δ) (hle : δ ≤ 1) (U : Fields (Fin 2)) : Gauge (step U V) := by
  have ha := (hf.integrands hv).averaged
    (fun i j => est_cont hv hδ hle (rawA_est i j)) 1
  refine ⟨⟨ha.symm,ha.axis⟩, ?_, ?_⟩
  · intro y hy
    change (atPoint sandwich V y)ᵀ = _
    change _ = atPoint sandwich V y
    rw [at_sandwich, Matrix.transpose_mul, Matrix.transpose_mul, hf.h_symm hv hy,
      hf.gi_symm hv hy, Matrix.mul_assoc]
  · intro y hy
    change atPoint sandwich V y *ᵥ vec y = _
    rw [at_sandwich, ← Matrix.mulVec_mulVec, hf.h_radial hv hy, Matrix.mulVec_zero]

theorem gauge_zero : Gauge 0 := by
  have hz : ∀ y, atPoint A 0 y = 0 ∧ atPoint corr 0 y = 0 ∧ z 0 y = 0 :=
    fun _ => ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun y _ => ?_, fun y _ => ?_⟩, fun y _ => ?_, fun y _ => ?_⟩
  all_goals simp [(hz y).1, (hz y).2.1, (hz y).2.2]

theorem gauge_limit {G : ℕ → State}
    (hg : ∀ n, Gauge (G n))
    (ht : ∀ i y, y ∈ B → Tendsto (fun n => G n i y) atTop (𝓝 (V i y))) :
    Gauge V := by
  have h1 : ∀ i j y, y ∈ B → Tendsto (fun n => atPoint A (G n) y i j)
      atTop (𝓝 (atPoint A V y i j)) := fun i j y hy => ht (.inr (.mat i j)) y hy
  have h2 : ∀ i j y, y ∈ B → Tendsto (fun n => atPoint corr (G n) y i j)
      atTop (𝓝 (atPoint corr V y i j)) := fun i j y hy => ht (.inr (.inv i j)) y hy
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro y hy
    ext i j
    refine tendsto_nhds_unique (h1 j i y hy) ((h1 i j y hy).congr ?_)
    exact (fun n =>
      congrArg (fun M : Mat3 => M i j) (hg n |>.symm y hy).symm)
  · intro y hy
    ext i
    apply tendsto_nhds_unique (l := atTop) (f := fun n => (atPoint A (G n) y *ᵥ vec y) i)
    · exact tendsto_finsetSum Finset.univ (fun j _ => (h1 i j y hy).mul_const (vec y j))
    · refine (((ht (.inr .z) y hy).neg).mul_const (vec y i)).congr ?_
      exact (fun n => congrFun (hg n |>.axis y hy).symm i)
  · intro y hy
    ext i j
    refine tendsto_nhds_unique (h2 j i y hy) ((h2 i j y hy).congr ?_)
    exact (fun n =>
      congrArg (fun M : Mat3 => M i j) (hg n |>.corr_symm y hy).symm)
  · intro y hy
    ext i
    apply tendsto_nhds_unique (l := atTop) (f := fun n => (atPoint corr (G n) y *ᵥ vec y) i)
    · exact tendsto_finsetSum Finset.univ (fun j _ => (h2 i j y hy).mul_const (vec y j))
    · exact (tendsto_const_nhds (x := (0:ℝ))).congr
        ((fun n => congrFun (hg n |>.corr_radial y hy).symm i))

end Ernst

/-- Picard iterates converge componentwise to the fixed field. In particular
pointwise closed algebraic constraints pass to the solution. -/
theorem Contracts.picard {ι : Type} {S : Scale} {L : ι → ℕ} {δ : ℝ}
    {T : Fields ι → Fields ι} {U : Fields ι}
    (hc : Contracts S L δ T) (hδ : 0 < δ)
    (hi : ∀ V, InBall S L δ V → InBall S L δ (T V))
    (hU : InBall S L δ U) (hu : Agree (T U) U) (i : ι) (y : R3) (hy : y ∈ B) :
    Tendsto (fun n => T^[n] 0 i y) atTop (𝓝 (U i y)) := by
  have ha : ∀ n : ℕ, InBall S L δ (T^[n] 0) ∧
      InBall S L ((δ+δ)*(1/2:ℝ)^n) (T^[n] 0 - U) := by
    intro n
    induction n with
    | zero =>
      have hz := InBall.zero S L hδ.le
      simpa using And.intro hz (hz.sub hU)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hi _ ih.1, ?_⟩
      have h := hc _ _ ih.1 hU _ (by positivity) ih.2
      refine (h.mono ?_).congr ?_
      · ring_nf; exact le_rfl
      · intro j x hx
        exact congrArg (_ - ·) (hu j hx).symm
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (geometric_decay (δ+δ))
  rw [Real.dist_eq]
  exact ((ha n).2 i).abs_le hy

namespace Ernst

variable {S : Scale} {K δ : ℝ} {U : Fields (Fin 2)}

theorem step_fixed (hδ : 0 < δ) (hle : δ ≤ 1)
    (he : ∀ i, EstimateWith level 1 2 (inner i) K) (hk : K*δ ≤ 1/2)
    (hu : ∀ i, Bound S 2 δ (U i)) :
    ∃ V, InBall S level δ V ∧ Agree (step U V) V ∧ Gauge V ∧
      ∀ V', InBall S level δ V' → Agree (step U V') V' → Agree V' V := by
  have hi : ∀ V, InBall S level δ V → InBall S level δ (step U V) := by
    intro V hv i
    cases i with
    | inl i => exact hu i
    | inr i =>
      refine ((he i).size S δ hδ hle V hv).mono ?_
      linarith [mul_le_mul_of_nonneg_right hk hδ.le]
  have hc : Contracts S level δ (step U) := by
    intro V W hv hw r hr hd i
    cases i with
    | inl i =>
      change Bound S 2 (r/2) (U i - U i)
      rw [sub_self]
      exact (Bound.zero _ _).mono (by positivity)
    | inr i =>
      have h := (he i).diff S δ hδ hle V W hv hw r hr hd
      simp only [show (2:ℕ)-1 = 1 by rfl, pow_one] at h
      exact h.mono (by linarith [mul_le_mul_of_nonneg_right hk hr])
  obtain ⟨V,hv,hf,hq⟩ := fixed_point hδ hi hc
  refine ⟨V,hv,hf,?_,hq⟩
  have hg : ∀ n : ℕ, InBall S level δ ((step U)^[n] 0) ∧ Gauge ((step U)^[n] 0) := by
    intro n
    induction n with
    | zero => exact ⟨InBall.zero S level hδ.le,gauge_zero⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hi _ ih.1, ih.2.step_closed ih.1 hδ hle U⟩
  exact gauge_limit (fun n => (hg n).2) (hc.picard hδ hi hv hf)

end Ernst

end StationaryEnds.Completion.Coupled
