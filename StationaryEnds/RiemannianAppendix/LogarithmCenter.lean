module

public import StationaryEnds.RiemannianAppendix.LiftTransition

/-!
# Centre of a finite configuration in an exponential lift

The logarithm in a lifted chart differs from subtraction by a
strict contraction in either variable. Its sum over a nonempty
finite set therefore vanishes at exactly one point. This will rule
out finite orbits of small changes of sheet.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.BoundaryEvolution.Family

open Set Filter Topology Metric Evolutions
open scoped ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : C(E × E,E)} (F : Family A)

theorem log_self (hs : ContDiff ℝ ∞ A) (hb : ∀ x, JetAt 1 (1/32) A x)
    (hz : ∀ x, A (x,0) = 0) (x : E) :
    F.log (x,x) = 0 := by
  let T := fun Y : C(I,E × E) => greenL (A.comp Y)
  have ht : ContDiff ℝ ∞ T := greenL.contDiff.comp (smooth_postcomp hs)
  have ht' (Y : C(I,E × E)) : JetAt 1 (2 * (1/32)) T Y :=
    (jet_postcomp hs (by norm_num) hb Y).linear greenL norm_greenL
  have hl : LipschitzWith (1/16 : ℝ≥0) T := by
    refine lipschitzWith_of_nnNorm_fderiv_le (ht.differentiable (by simp)) fun Y => ?_
    change ‖fderiv ℝ T Y‖ ≤ ((1/16 : ℝ≥0) : ℝ)
    exact ((ht' Y).deriv.value).trans (by norm_num)
  have h₀ : A.comp (straight (x,x)) = 0 := by
    ext t
    simp [straight,hz]
  have hh := hl.dist_le_mul (F.Y (x,x)) (straight (x,x))
  have h₁ : T (straight (x,x)) = 0 := by unfold T; rw [h₀,map_zero]
  have h₂ : T (F.Y (x,x)) = F.Y (x,x) - straight (x,x) :=
    (sub_eq_iff_eq_add'.mpr (F.equation (x,x))).symm
  rw [h₁,h₂,dist_zero_right,dist_eq_norm] at hh
  norm_num at hh
  have he : F.Y (x,x) = straight (x,x) :=
    sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (F.Y (x,x) - straight (x,x))]))
  simp [log,he,straight]

theorem moving_center (x y z : E) :
    ‖F.remainder x z - F.remainder y z‖ ≤ (1/4) * ‖x-y‖ := by
  rw [F.remainder_eq,F.remainder_eq,←map_sub]
  apply (atZero_norm _).trans
  simpa [Prod.norm_def] using F.difference (x,z) (y,z)

variable (h₀ : ∀ x, F.log (x,x) = 0)

include h₀ in
theorem error_bound (x z : E) : ‖F.remainder x z‖ ≤ (1/4) * ‖z-x‖ := by
  have he : F.remainder x x = 0 := by simp [remainder,h₀]
  simpa only [he,sub_zero] using F.remainder_delta x z x

include h₀ in
theorem log_upper (x z : E) : ‖F.log (x,z)‖ ≤ (5/4) * ‖z-x‖ := by
  have he := F.error_bound h₀ x z
  unfold remainder at he
  linarith [norm_le_norm_sub_add (F.log (x,z)) (z-x)]

include h₀ in
theorem log_lower (x z : E) : ‖z-x‖ ≤ (4/3) * ‖F.log (x,z)‖ := by
  have he := F.error_bound h₀ x z
  unfold remainder at he
  linarith [norm_le_norm_sub_add (z-x) (F.log (x,z)),norm_sub_rev (z-x) (F.log (x,z))]

variable (s : Finset E)

def meanStep (x : E) : E :=
  (s.card : ℝ)⁻¹ • ∑ z ∈ s, (z + F.remainder x z)

theorem meanStep_bound (hs : s.Nonempty) (x y : E) :
    ‖F.meanStep s x - F.meanStep s y‖ ≤ 1/4 * ‖x-y‖ := by
  have h : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [meanStep,meanStep,←smul_sub,←Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg
    (by positivity),inv_mul_le_iff₀ h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => ?_).trans
    (show (∑ _z ∈ s, 1/4 * ‖x-y‖) ≤ _ from le_of_eq (by simp)))
  rw [add_sub_add_left_eq_sub]
  exact F.moving_center x y z

theorem meanStep_fixed (hs : s.Nonempty) (x : E) :
    F.meanStep s x = x ↔ ∑ z ∈ s, F.log (x,z) = 0 := by
  have h : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have he (z : E) : z + F.remainder x z = F.log (x,z) + x := by rw [remainder]; abel
  simp only [meanStep,he,Finset.sum_add_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, inv_smul_smul₀ h.ne', add_eq_right, smul_eq_zero, inv_eq_zero, h.ne', false_or]

include h₀ in
theorem meanStep_zero (hs : s.Nonempty) {r : ℝ} (hr : ∀ z ∈ s, ‖z‖ ≤ r) :
    ‖F.meanStep s 0‖ ≤ 5/4*r := by
  have h : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [meanStep,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z hz => ?_).trans
    (show (∑ _z ∈ s, 5/4*r) ≤ _ from le_of_eq (by simp)))
  have he := F.error_bound h₀ 0 z
  rw [sub_zero] at he
  linarith [hr z hz,norm_add_le z (F.remainder 0 z)]

include h₀ in
theorem center (hs : s.Nonempty) {r : ℝ} (hr : ∀ z ∈ s, ‖z‖ ≤ r) :
    ∃ x : E, ‖x‖ ≤ 2*r ∧ ∀ y, (∑ z ∈ s, F.log (y,z)) = 0 ↔ y = x := by
  have hc : ContractingWith (1/4 : ℝ≥0) (F.meanStep s) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [dist_eq_norm] using F.meanStep_bound s hs x y
  let x := ContractingWith.fixedPoint (F.meanStep s) hc
  have he : F.meanStep s x = x := ContractingWith.fixedPoint_isFixedPt hc
  refine ⟨x,?_,fun y => ?_⟩
  · have hh := F.meanStep_bound s hs x 0
    rw [he,sub_zero] at hh
    linarith [F.meanStep_zero h₀ s hs hr,norm_le_norm_sub_add x (F.meanStep s 0),norm_nonneg x]
  · rw [←F.meanStep_fixed s hs]
    refine ⟨fun hy => ?_,fun hy => by rw [hy,he]⟩
    have hh := F.meanStep_bound s hs y x
    rw [he,hy] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

end StationaryEnds.RiemannianAppendix.BoundaryEvolution.Family
