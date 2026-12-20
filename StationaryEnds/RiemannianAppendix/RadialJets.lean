module

public import StationaryEnds.RiemannianAppendix.JetResolvent

/-!
# Uniform derivative estimates for radial systems

The Euler operator commutes with differentiation up to one unit of
weight. Integrating each resulting equation along a radius gives
a bound for every derivative with the same constant. This allows
the highest derivative of a coupled system to be absorbed uniformly
at every order.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Radial

open Set Filter Topology MeasureTheory Metric JetAt
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U L : E → F} {n k : ℕ} {B M : ℝ}

/-- Euler equation with the positive integer weight n+1. -/
def Equation (n : ℕ) (U L : E → F) : Prop :=
  ∀ x, fderiv ℝ U x x + ((n : ℝ)+1) • U x = L x

theorem Equation.deriv (h : Equation n U L) (hu : ContDiff ℝ ∞ U) :
    Equation (n+1) (fderiv ℝ U) (fderiv ℝ L) := by
  intro x
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h₁ := hd.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have h₂ := (hu.differentiable (by simp) x).hasFDerivAt.const_smul ((n : ℝ)+1)
  have he := (h₁.add h₂).congr_of_eventuallyEq
    (show L =ᶠ[𝓝 x] _ from Eventually.of_forall fun y => (h y).symm)
  have hs := hu.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [he.fderiv]
  ext v : 1
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply,id_eq,Nat.cast_add,Nat.cast_one,hs v x,add_smul,one_smul]
  abel

theorem Equation.weighted (h : Equation n U L) (hu : ContDiff ℝ ∞ U) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^(n+1) • U (s • x)) (t^n • L (t • x)) t := by
  have hd : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  have he := (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
  refine (((hasDerivAt_id' t).pow (n+1)).smul he).congr_deriv ?_
  rw [←h]
  simp only [Pi.pow_apply,Function.comp_apply, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one,mul_one,pow_succ, map_smul, smul_add, smul_smul]
  rw [mul_comm ((n:ℝ)+1)]

variable [CompleteSpace F]

theorem Equation.point (h : Equation n U L) (hu : ContDiff ℝ ∞ U) (hl : ContDiff ℝ ∞ L)
    (hb : ∀ y ∈ closedBall (0:E) B, ‖L y‖ ≤ M) (x : E) (hx : x ∈ closedBall (0:E) B) :
    ‖U x‖ ≤ M := by
  have hf : Continuous (fun t : ℝ => t^n • L (t • x)) :=
    (continuous_id'.pow n).smul (hl.continuous.comp (continuous_id'.smul continuous_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => h.weighted hu x t) (hf.intervalIntegrable _ _)
  have hm : ∀ t ∈ uIoc (0:ℝ) 1, ‖t^n • L (t • x)‖ ≤ M := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hm : t • x ∈ closedBall (0:E) B := by
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hx
    rw [norm_smul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht')).trans (hb _ hm)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hm
  rw [he] at hh
  simpa using hh

theorem Equation.jet (h : Equation n U L) (hu : ContDiff ℝ ∞ U) (hl : ContDiff ℝ ∞ L)
    (hb : ∀ y ∈ closedBall (0:E) B, ‖iteratedFDeriv ℝ k L y‖ ≤ M) (x : E)
    (hx : x ∈ closedBall (0:E) B) :
    ‖iteratedFDeriv ℝ k U x‖ ≤ M := by
  induction k generalizing F U L n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact h.point hu hl hb x hx
  | succ k ih =>
    rw [←norm_iteratedFDeriv_fderiv]
    refine ih (h.deriv hu) (hu.fderiv_right (by simp)) (hl.fderiv_right (by simp))
      (fun y hy => ?_)
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y hy

variable [ProperSpace E] {D : ℝ} {A : E → F →L[ℝ] F} {Q : E → F}

theorem step (hu : ContDiff ℝ ∞ U) (ha : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ Q)
    (he : Equation 0 U (Q + fun y => A y (U y)))
    (hs : ∀ y ∈ closedBall (0:E) B, ‖A y‖ ≤ 1/2)
    (ja : ∀ y ∈ closedBall (0:E) B, JetAt k D A y)
    (jq : ∀ y ∈ closedBall (0:E) B, JetAt k D Q y)
    (ju : ∀ y ∈ closedBall (0:E) B, ∀ j < k, ‖iteratedFDeriv ℝ j U y‖ ≤ M)
    (x : E) (hx : x ∈ closedBall (0:E) B) :
    ‖iteratedFDeriv ℝ k U x‖ ≤ 2 * (D + tailBound k D M) := by
  have hc := (hu.continuous_iteratedFDeriv (m := k) (by simp)).norm
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:E) B).exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  let R := ‖iteratedFDeriv ℝ k U z‖
  have hh (y : E) (hy : y ∈ closedBall (0:E) B) :
      ‖iteratedFDeriv ℝ k (Q + fun y => A y (U y)) y‖ ≤ D + (1/2 * R + tailBound k D M) := by
    have hp := product_top (F := F) (G := F →L[ℝ] F)
      (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) (ContinuousLinearMap.norm_id_le)
      ha hu (ja _ hy) (hs _ hy) (ju y hy)
    have ha' := ha.clm_apply hu
    rw [iteratedFDeriv_add_apply (hq.contDiffAt.of_le (by simp))
      (ha'.contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add ((jq _ hy).bound _ le_rfl)
      (hp.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm hy) (by norm_num)) _)))
  have hz' : R ≤ D + (1/2 * R + tailBound k D M) :=
    he.jet hu (hq.add (ha.clm_apply hu)) hh z hz
  exact (show ‖iteratedFDeriv ℝ k U x‖ ≤ R from hm hx).trans (by linarith)

def estimate (D : ℝ) : ℕ → ℝ
  | 0 => max 1 (2 * D)
  | k+1 => max (estimate D k) (2 * (D + tailBound (k+1) D (estimate D k)))

theorem estimate_ge_one (D : ℝ) (k : ℕ) : 1 ≤ estimate D k := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih => exact ih.trans (le_max_left _ _)

/-- A uniform contraction of the zeroth-order coefficient suffices
to control an arbitrary number of derivatives on the same ball. -/
theorem coupled (hu : ContDiff ℝ ∞ U) (ha : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ Q)
    (he : Equation 0 U (Q + fun y => A y (U y)))
    (hs : ∀ y ∈ closedBall (0:E) B, ‖A y‖ ≤ 1/2)
    (ja : ∀ y ∈ closedBall (0:E) B, JetAt k D A y)
    (jq : ∀ y ∈ closedBall (0:E) B, JetAt k D Q y)
    (x : E) (hx : x ∈ closedBall (0:E) B) :
    JetAt k (estimate D k) U x := by
  induction k generalizing x with
  | zero =>
    refine ⟨hu.contDiffAt,fun j hj => ?_⟩
    have hb := step (M := 1) hu ha hq he hs ja jq (fun _ _ j hj => by omega) x hx
    rw [Nat.eq_zero_of_le_zero hj]
    simp only [tailBound,Finset.range_zero,Finset.sum_empty,add_zero] at hb
    exact hb.trans (le_max_right _ _)
  | succ k ih =>
    have hb := ih (fun _ hy => (ja _ hy).mono (Nat.le_succ _) le_rfl)
      (fun _ hy => (jq _ hy).mono (Nat.le_succ _) le_rfl)
    refine ⟨hu.contDiffAt,fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact (step hu ha hq he hs ja jq
        (fun _ hy j hj => (hb _ hy).bound j (by omega)) x hx).trans (le_max_right _ _)
    · exact ((hb _ hx).bound j (by omega)).trans (le_max_left _ _)

omit [CompleteSpace F] [ProperSpace E] in
theorem of_deriv {x : E} (hu : ContDiff ℝ ∞ U) (hu' : JetAt k D (fderiv ℝ U) x)
    (h : ‖U x‖ ≤ M) : JetAt (k+1) (max M D) U x := by
  refine ⟨hu.contDiffAt,fun j hj => ?_⟩
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]; exact h.trans (le_max_left _ _)
  | succ i =>
    rw [←norm_iteratedFDeriv_fderiv]
    exact (hu'.bound i (by omega)).trans (le_max_right _ _)

omit [CompleteSpace F] in
theorem composition {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : E → F} (hQ : ContDiff ℝ ∞ Q) (k : ℕ) (hD : 1 ≤ D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (f : G → E) (x : G), JetAt k D f x →
      JetAt k M (Q ∘ f) x := by
  obtain ⟨M,_,hm⟩ := JetAt.compose_compact (E := G) (isCompact_closedBall (0:E) D)
    (fun _ _ => hQ.contDiffAt) k hD
  refine ⟨max 1 M,le_max_left _ _,fun f x hx => (hm f x hx ?_).mono le_rfl (le_max_right _ _)⟩
  rw [mem_closedBall, dist_zero_right]
  exact hx.value

end StationaryEnds.RiemannianAppendix.Radial
