module

public import StationaryEnds.RiemannianAppendix.FiniteJets

/-!
# Uniform derivatives of a contracted implicit equation

For the equation y = b + T(y) the only occurrence of the top derivative
on the right is multiplied by the first derivative of T. Absorbing it
leaves an estimate in terms of lower orders. This argument works on
Banach spaces and needs no compactness of balls in the solution space.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric
open scoped ContDiff

namespace JetAt

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {x : E} {C D : ℝ}

theorem linear {f : E → F} (h : JetAt k D f x) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ C) :
    JetAt k (C * D) (L ∘ f) x := by
  refine ⟨L.contDiff.contDiffAt.comp _ h.smooth,fun j hj => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left h.smooth (by simp)).trans ?_
  exact mul_le_mul hL (h.bound _ hj) (norm_nonneg _) ((norm_nonneg L).trans hL)

theorem sum {f g : E → F} (h : JetAt k C f x) (hg : JetAt k D g x) :
    JetAt k (C+D) (f + g) x := by
  refine ⟨h.smooth.add hg.smooth,fun j hj => ?_⟩
  rw [iteratedFDeriv_add_apply (h.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h.bound _ hj) (hg.bound _ hj))

def tailBound (k : ℕ) (Q M : ℝ) :=
  ∑ i ∈ Finset.range k, (k.choose (i+1) : ℝ) * Q * M

theorem product_top (L : G →L[ℝ] F →L[ℝ] F) (hL : ‖L‖ ≤ 1) {A : E → G} {V : E → F} {M : ℝ}
    (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ V) (hA : JetAt k D A x)
    (hsmall : ‖A x‖ ≤ C)
    (hV : ∀ j < k, ‖iteratedFDeriv ℝ j V x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun u => L (A u) (V u)) x‖ ≤
      C * ‖iteratedFDeriv ℝ k V x‖ + tailBound k D M := by
  apply (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one ha hv x (by simp) hL).trans
  rw [Finset.sum_range_succ', add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
  · simp only [Nat.choose_zero_right,Nat.cast_one,one_mul, norm_iteratedFDeriv_zero,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  · have hi' := Finset.mem_range.mp hi
    have hd := (norm_nonneg (A x)).trans hA.value
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA.bound _ (by omega)) (by positivity))
      (hV _ (by omega)) (norm_nonneg _) (by positivity)

variable {b y : E → F} {T : F → F}

theorem resolvent_equation (hb : ContDiff ℝ ∞ b) (ht : ContDiff ℝ ∞ T)
    (hy : ContDiff ℝ ∞ y) (he : ∀ x, y x = b x + T (y x)) :
    fderiv ℝ y = fderiv ℝ b + fun x => (fderiv ℝ T (y x)).comp (fderiv ℝ y x) := by
  ext x : 1
  have hd := (hb.differentiable (by simp) x).hasFDerivAt.add
    ((ht.differentiable (by simp) (y x)).hasFDerivAt.comp x
      (hy.differentiable (by simp) x).hasFDerivAt)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall he)).fderiv

theorem resolvent_step {M : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    (hb : ContDiff ℝ ∞ b) (ht : ContDiff ℝ ∞ T) (hy : ContDiff ℝ ∞ y)
    (he : ∀ x, y x = b x + T (y x)) (hsmall : ‖fderiv ℝ T (y x)‖ ≤ 1/2)
    (hb' : JetAt (k+1) D b x) (ht' : JetAt (k+1) D T (y x)) (hy' : JetAt k M y x) :
    ‖iteratedFDeriv ℝ (k+1) y x‖ ≤ 2 * (D + tailBound k (k.factorial * D * M^k) M) := by
  have hA := ht'.deriv.comp hy' (zero_le_one.trans hD) hM
  have hV : ContDiff ℝ ∞ (fderiv ℝ y) := hy.fderiv_right (by simp)
  have hZ : ContDiff ℝ ∞ (fderiv ℝ T ∘ y) := (ht.fderiv_right (by simp)).comp hy
  have hp := product_top (F := E →L[ℝ] F) (G := F →L[ℝ] F)
    (ContinuousLinearMap.compL ℝ E F F) (ContinuousLinearMap.norm_compL_le ℝ E F F) hZ hV hA
    hsmall (fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hy'.bound _ hj)
  simp only [ContinuousLinearMap.compL_apply,Function.comp_apply] at hp
  have h₁ : ContDiffAt ℝ k (fderiv ℝ b) x := hb'.deriv.smooth.of_le (by simp)
  have h₂ : ContDiffAt ℝ k (fun u => (fderiv ℝ T (y u)).comp (fderiv ℝ y u)) x :=
    (hZ.clm_comp hV).contDiffAt.of_le (by simp)
  have hu := (norm_add_le _ _).trans (add_le_add (hb'.deriv.bound k le_rfl) hp)
  rw [← iteratedFDeriv_add_apply h₁ h₂, ← resolvent_equation hb ht hy he,
    norm_iteratedFDeriv_fderiv] at hu
  linarith

def solutionBound (D : ℝ) : ℕ → ℝ
  | 0 => max 1 (2 * D)
  | k+1 =>
    let M := solutionBound D k
    max M (2 * (D + tailBound k (k.factorial * D * M^k) M))

theorem solutionBound_ge_one (D : ℝ) (k : ℕ) : 1 ≤ solutionBound D k := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem of_resolvent (hD : 1 ≤ D) (hb : ContDiff ℝ ∞ b) (ht : ContDiff ℝ ∞ T)
    (hy : ContDiff ℝ ∞ y) (he : ∀ x, y x = b x + T (y x))
    (hsmall : ‖fderiv ℝ T (y x)‖ ≤ 1/2)
    (hb' : JetAt k D b x) (ht' : JetAt k D T (y x)) :
    JetAt k (solutionBound D k) y x := by
  induction k with
  | zero =>
    refine ⟨hy.contDiffAt,fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,he x]
    exact (norm_add_le _ _).trans ((add_le_add hb'.value ht'.value).trans
      ((two_mul D).symm.le.trans (le_max_right _ _)))
  | succ k ih =>
    have h := ih (hb'.mono (Nat.le_succ _) le_rfl) (ht'.mono (Nat.le_succ _) le_rfl)
    refine ⟨hy.contDiffAt,fun j hj => ?_⟩
    rcases (Nat.le_succ_iff.mp hj) with hh|hh
    · exact (h.bound _ hh).trans (le_max_left _ _)
    · subst j
      exact (resolvent_step (solutionBound_ge_one _ _) hD hb ht hy he hsmall hb' ht' h).trans
        (le_max_right _ _)

end JetAt

end StationaryEnds.RiemannianAppendix
