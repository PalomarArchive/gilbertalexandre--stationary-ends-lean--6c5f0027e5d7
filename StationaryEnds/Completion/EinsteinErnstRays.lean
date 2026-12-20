module

public import StationaryEnds.Completion.EinsteinErnstInverse
public import StationaryEnds.Completion.RemovableSingularity

/-!
# Integral form of the physical radial metric equations

Both the factored fixed point and a physical Euler solution satisfy the
same pair of ray integrals. All kernels are shown integrable. For the
Euler solution the bounds on the forcing and the condition Z = o(r) are
derived from entrywise quadratic decay.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

abbrev MetricField := R3 → Mat3

noncomputable def drive (P : Scalar) (D G I Z : MetricField) (y : R3) : Mat3 :=
  rhsW (‖y‖^2) (P y) (vec y) (G y) (I y) (D y) (Z y)

/-- An integral equation along the rays. The integrability clause is part
of the equation and will be proved for both solutions. -/
structure RayIntegral (κ : ℝ → ℝ) (F R : MetricField) : Prop where
  integrable : ∀ y ∈ punct 1, ∀ i j : Fin 3,
    IntervalIntegrable (fun t : ℝ => κ t * F (t • y) i j) volume 0 1
  value : ∀ y ∈ punct 1, ∀ i j : Fin 3,
    R y i j = ∫ t in (0:ℝ)..1, κ t * F (t • y) i j

/-- The integral form of the full radial metric equation for prescribed
matter variables P = Π and D = H, with Z = E G. -/
structure RaySolution (P : Scalar) (D G I Z : MetricField) : Prop where
  origin : G 0 = 1
  inverse : ∀ y ∈ B, G y * I y = 1
  metric : RayIntegral (fun t => t⁻¹) Z (fun y => G y - 1)
  radial : RayIntegral (fun t => (t^2)⁻¹) (drive P D G I Z) Z

variable {V : State} {D : Tensor} {u : Expr} {S : Scale} {δ : ℝ}

theorem factored_ray {κ : ℝ → ℝ} {c : ℕ}
    (hk : ∀ t : ℝ, 0 < t → κ t * t^2 = t^(c-1))
    (hD : ∀ i j, ContinuousOn (D i j V) B) (hu : ContinuousOn (u V) B)
    {F R : MetricField}
    (hF : ∀ y ∈ punct 1, F y = factoredW (atPoint D V y) (u V y) (vec y))
    (hR : ∀ y ∈ punct 1, R y = factoredW (atPoint (fun i j => radial c (D i j)) V y)
      (radial c u V y) (vec y)) :
    RayIntegral κ F R := by
  let f (y : R3) (i j : Fin 3) (t : ℝ) := radS (vec y) * (t^(c-1) * D i j V (t • y)) +
    (vec y i * vec y j) * (t^(c-1) * u V (t • y))
  have he (y : R3) (hy : y ∈ punct 1) (i j : Fin 3) :
      EqOn (f y i j) (fun t : ℝ => κ t * F (t • y) i j) (Ioo 0 1) := by
    intro t ht
    change f y i j t = κ t * F (t • y) i j
    rw [hF _ (smul_mem_punct hy ht.1 ht.2.le)]
    simp only [f, factoredW, radXXT, radS_norm]
    simp only [Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, vec_smul, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg ht.1.le, atPoint_apply]
    rw [← hk t ht.1]
    ring
  have h1 (y : R3) (hy : y ∈ punct 1) (i j : Fin 3) :=
    (ray_integrable c (hD i j) hy.1).const_mul (radS (vec y))
  have h2 (y : R3) (hy : y ∈ punct 1) (i j : Fin 3) :=
    (ray_integrable c hu hy.1).const_mul (vec y i * vec y j)
  constructor
  · intro y hy i j
    have h : IntervalIntegrable (f y i j) volume 0 1 :=
      (h1 y hy i j).add (h2 y hy i j)
    exact h.congr_uIoo (by rw [uIoo_of_le zero_le_one]; exact he y hy i j)
  · intro y hy i j
    rw [← intervalIntegral.integral_congr_Ioo_of_le zero_le_one (he y hy i j), hR _ hy]
    unfold f
    rw [intervalIntegral.integral_add (h1 y hy i j) (h2 y hy i j),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [factoredW, radXXT, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, atPoint_apply, radial, radAvg]
    ring

theorem metric_rays {U : Fields (Fin 2)}
    (hv : InBall S level δ V) (hd : 0 < δ) (hle : δ ≤ 1)
    (he : MetricSolution U V) (hg : Gauge V) :
    RaySolution (PiE V) (atPoint H V) (atPoint g V) (atPoint gi V) (W V) := by
  refine ⟨?_, fun _ => he.inverse, ?_, ?_⟩
  · rw [at_g]
    have h0 := h_le hv (show (0:R3) ∈ B from mem_ball_self zero_lt_one)
    have hx : atPoint h V 0 = 0 := by
      ext i j
      exact abs_nonpos_iff.mp (by simpa using h0.le i j)
    rw [hx, add_zero]
  · refine factored_ray (c := 2) (V := V) (D := A) (u := z) ?_
      (fun i j => (hv (.inr (.mat i j))).cont) (hv (.inr .z)).cont (fun _ _ => rfl) ?_
    · intro t ht
      norm_num
      field_simp
    · intro y _
      rw [at_g, add_sub_cancel_left, h_factored]
  · refine factored_ray (c := 1) (V := V) (D := rawA) (u := rawZ) ?_
      (fun i j => est_cont hv hd hle (rawA_est i j)) (est_cont hv hd hle rawZ_est) ?_ ?_
    · intro t ht
      norm_num
      field_simp
    · intro y hy
      rw [drive, ← s_norm V]
      exact (at_rhsW V y (hg.axis y hy.1) (hg.symm y hy.1)
        (hg.gi_radial hv hy.1) (hg.gi_symm hv hy.1)).symm
    · intro y hy
      have ha : atPoint A V y = atPoint (fun i j => radial 1 (rawA i j)) V y := by
        ext i j
        exact (he.auxiliary (.mat i j) hy.1).symm
      have hz : z V y = radial 1 rawZ V y := (he.auxiliary .z hy.1).symm
      rw [W, ha, hz]

section Bounds

variable {a : ℝ} {M G I Z : Mat3} {P : ℝ} {y : R3}

theorem Entries.on_vec (h : Entries M a) (y : R3) (i : Fin 3) :
    |(M *ᵥ vec y) i| ≤ 3*(a*‖y‖) := by
  refine Entries.sum_bound (f := fun j => M i j * vec y j) (fun j => ?_)
  rw [abs_mul]
  exact mul_le_mul (h.le i j) (vec_le y j) (abs_nonneg _) h.nn

theorem Entries.on_vec_twice (h : Entries M a) (y : R3) :
    |vec y ⬝ᵥ M *ᵥ vec y| ≤ 9*a*‖y‖^2 := by
  rw [show 9*a*‖y‖^2 = 3*(‖y‖*(3*(a*‖y‖))) by ring]
  exact sum_bound (fun i => by
    rw [abs_mul]
    exact mul_le_mul (vec_le y i) (h.on_vec y i) (abs_nonneg _) (norm_nonneg _))

theorem Entries.outer (h : Entries M a) (y : R3) :
    Entries (vecMulVec (vec y) (M *ᵥ vec y)) (3*a*‖y‖^2) := by
  have ha := h.nn
  refine ⟨by positivity, fun i j => ?_⟩
  rw [vecMulVec_apply, abs_mul, show 3*a*‖y‖^2 = ‖y‖ * (3*(a*‖y‖)) by ring]
  exact mul_le_mul (vec_le y i) (h.on_vec y j) (abs_nonneg _) (norm_nonneg _)

theorem Entries.transpose (h : Entries M a) : Entries Mᵀ a :=
  ⟨h.nn, fun i j => h.le j i⟩

theorem projection_le (hg : Entries G 2) (y : R3) :
    Entries (‖y‖^2 • G - vecMulVec (vec y) (vec y)) (3*‖y‖^2) := by
  exact ((hg.smul (abs_of_nonneg (sq_nonneg _)).le).sub (xx_le y)).mono (le_of_eq (by ring))

theorem K_le (hm : Entries M a) (hg : Entries G 2) (hi : Entries I 2) (y : R3) :
    Entries (KopR (‖y‖^2) (vec y) G I M) (52*a*‖y‖^2) := by
  have hh := (hm.outer y).transpose
  rw [Matrix.transpose_vecMulVec] at hh
  have ht : |(1/2:ℝ) • (I*M).trace| ≤ 9*a := by
    rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [(hi.mul hm).trace]
  refine (((((hm.smul (abs_of_nonneg (sq_nonneg _)).le).add
    (hg.smul (hm.on_vec_twice y))).sub (hm.outer y)).sub hh).sub
    ((projection_le hg y).smul ht)).mono ?_
  exact le_of_eq (by ring)

theorem drive_le (hm : Entries M a) (hp : |P| ≤ a)
    (hg : Entries G 2) (hi : Entries I 2) (hy : y ∈ B)
    (hz : Entries Z (a*‖y‖^2)) :
    Entries (rhsW (‖y‖^2) P (vec y) G I M Z) ((214*a+9*a*a)*‖y‖^2) := by
  have ha := hm.nn
  have hk := (K_le hm hg hi y).smul (abs_of_nonneg (sq_nonneg ‖y‖)).le
  have ht := (((projection_le hg y).smul hp).add (hk.smul
    (show |(2:ℝ)| ≤ 2 by norm_num))).smul (show |(-2:ℝ)| ≤ 2 by norm_num)
  have hq := ((hz.mul hi).mul hz).smul (show |(1/2:ℝ)| ≤ 1/2 by norm_num)
  refine (ht.add hq).mono ?_
  have hs := radius_le hy
  linarith [mul_le_of_le_one_right (show 0 ≤ a*‖y‖^2 by positivity) hs,
    mul_le_of_le_one_right (show 0 ≤ a*a*‖y‖^2 by positivity) hs]

end Bounds

/-- A physical metric which solves the two radial Euler equations on the
punctured ball. Only first derivatives occur in this statement. -/
structure RadialODE (R : ℝ) (P : Scalar) (D G I Z : MetricField) : Prop where
  origin : G 0 = 1
  continuous : ∀ i j, ContinuousAt (fun y => G y i j) 0
  inverse : ∀ y ∈ ball (0:R3) R, G y * I y = 1
  gDiff : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) (punct R)
  wDiff : ∀ i j, ContDiffOn ℝ 1 (fun y => Z y i j) (punct R)
  metric : ∀ y ∈ punct R, ∀ i j, fderiv ℝ (fun x => G x i j) y y = Z y i j
  radial : ∀ y ∈ punct R, ∀ i j,
    fderiv ℝ (fun x => Z x i j) y y - Z y i j = drive P D G I Z y i j

theorem RadialODE.rays {P : Scalar} {D G I Z : MetricField} {a : ℝ}
    (h : RadialODE 1 P D G I Z)
    (hp : ∀ y ∈ punct 1, |P y| ≤ a) (hd : ∀ y ∈ punct 1, Entries (D y) a)
    (hg : ∀ y ∈ punct 1, Entries (G y) 2) (hi : ∀ y ∈ punct 1, Entries (I y) 2)
    (hz : ∀ y ∈ punct 1, Entries (Z y) (a*‖y‖^2)) : RaySolution P D G I Z := by
  have hw (i j : Fin 3) : ∀ y ∈ punct 1, ‖Z y i j‖ ≤ a*‖y‖^2 :=
    fun y hy => by rw [Real.norm_eq_abs]; exact (hz y hy).le i j
  have hf (i j : Fin 3) : ∀ y ∈ punct 1, ‖drive P D G I Z y i j‖ ≤ (214*a+9*a*a)*‖y‖^2 :=
    fun y hy => by
      rw [Real.norm_eq_abs]
      exact (drive_le (hd y hy) (hp y hy) (hg y hy) (hi y hy) hy.1 (hz y hy)).le i j
  have hfc (i j : Fin 3) : ContinuousOn (fun y => drive P D G I Z y i j) (punct 1) :=
    ((((h.wDiff i j).continuousOn_fderiv_of_isOpen (isOpen_punct _) le_rfl).clm_apply
      continuousOn_id).sub (h.wDiff i j).continuousOn).congr (fun y hy => (h.radial y hy i j).symm)
  refine ⟨h.origin,h.inverse,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro y hy i j
    exact intervalIntegrable_ray_inv (h.wDiff i j).continuousOn (hw i j) hy
  · intro y hy i j
    have h0 := (h.continuous i j).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}:Set R3)ᶜ))
    rw [h.origin] at h0
    exact euler_integral_rep
      (g' := fderiv ℝ (fun x => G x i j))
      (fun x hx => ((h.gDiff i j).differentiableAt
        ((isOpen_punct _).mem_nhds hx)).hasFDerivAt)
      (fun x hx => h.metric x hx i j) (h.wDiff i j).continuousOn (hw i j) h0 hy
  · intro y hy i j
    exact intervalIntegrable_ray_inv_sq hy (hfc i j) (hf i j) zero_le_one le_rfl
  · intro y hy i j
    exact radial_ode_integral_rep
      (W' := fderiv ℝ (fun x => Z x i j))
      (fun x hx => (((h.wDiff i j).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_punct _).mem_nhds hx)).hasFDerivAt)
      (fun x hx => h.radial x hx i j) (hfc i j) (hf i j)
      (tendsto_of_quad_bound zero_lt_one (hw i j)) hy

end Ernst

end StationaryEnds.Completion.Coupled
