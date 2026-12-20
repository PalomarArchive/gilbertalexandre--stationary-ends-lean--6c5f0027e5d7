module

public import StationaryEnds.RiemannianAppendix.JetResolvent
public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# Quantitative smooth equations on continuous profiles

Evaluation intertwines all derivatives of the superposition operator
with pointwise derivatives. The resulting estimates are uniform in the
profile on which the operator is evaluated.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Evolutions

open Set Filter Topology Metric
open scoped ContDiff NNReal

variable {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace K] [CompactSpace K] {k : ℕ} {D : ℝ}

theorem eval_derivative {f : C(E,F)} (hf : ContDiff ℝ ∞ f) (Y : C(K,E))
    (m : Fin k → C(K,E)) (t : K) :
    iteratedFDeriv ℝ k (f.comp : C(K,E) → C(K,F)) Y m t =
      iteratedFDeriv ℝ k f (Y t) (fun i => m i t) := by
  let a := ContinuousMap.evalCLM ℝ (M := E) t
  let b := ContinuousMap.evalCLM ℝ (M := F) t
  have he : b ∘ (f.comp : C(K,E) → C(K,F)) = f ∘ a := rfl
  have hh := congrArg (fun u : C(K,E) → F => iteratedFDeriv ℝ k u Y) he
  rw [b.iteratedFDeriv_comp_left (smooth_postcomp hf).contDiffAt (by simp),
    a.iteratedFDeriv_comp_right hf _ (by simp)] at hh
  exact congrArg (fun u => u m) hh

theorem jet_postcomp {f : C(E,F)} (hf : ContDiff ℝ ∞ f)
    (hD : 0 ≤ D) (hb : ∀ x, JetAt k D f x) (Y : C(K,E)) :
    JetAt k D (f.comp : C(K,E) → C(K,F)) Y := by
  refine ⟨(smooth_postcomp hf).contDiffAt,fun j hj =>
    ContinuousMultilinearMap.opNorm_le_bound hD fun m => ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [eval_derivative hf]
  refine ((iteratedFDeriv ℝ j f (Y t)).le_opNorm _).trans ?_
  gcongr
  · exact (hb _).bound _ hj
  · exact ContinuousMap.norm_coe_le_norm _ _

theorem norm_eval (t : K) : ‖ContinuousMap.evalCLM ℝ (M := E) t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact u.norm_coe_le_norm _

variable [CompleteSpace E]

theorem profile_equation {f : C(E,F)} (hf : ContDiff ℝ ∞ f)
    (hsmall : ∀ x, JetAt 1 (1/32) f x)
    {L : C(K,F) →L[ℝ] C(K,E)} (hL : ‖L‖ ≤ 2)
    {b : G → C(K,E)} (hb : ContDiff ℝ ∞ b) :
    ∃ y : G → C(K,E), ContDiff ℝ ∞ y ∧
      (∀ x, y x = b x + L (f.comp (y x))) ∧
      (∀ x, ‖y x - b x‖ ≤ 1/16) ∧
      (∀ x z, ‖(y x - b x) - (y z - b z)‖ ≤ (1/8) * ‖b x - b z‖) ∧
      ∀ k : ℕ, ∀ D : ℝ, 1 ≤ D → (∀ v, JetAt k D f v) →
        ∀ x, JetAt k D b x → JetAt k (JetAt.solutionBound (2*D) k) y x := by
  let T := fun Y : C(K,E) => L (f.comp Y)
  have ht : ContDiff ℝ ∞ T := L.contDiff.comp (smooth_postcomp hf)
  have ht' (Y : C(K,E)) : JetAt 1 (2 * (1/32)) T Y :=
    (jet_postcomp hf (by norm_num) hsmall Y).linear L hL
  have hl : LipschitzWith (1/16 : ℝ≥0) T := by
    refine lipschitzWith_of_nnNorm_fderiv_le (ht.differentiable (by simp)) fun Y => ?_
    change ‖fderiv ℝ T Y‖ ≤ ((1/16 : ℝ≥0) : ℝ)
    exact ((ht' Y).deriv.value).trans (by norm_num)
  obtain ⟨V, hv, he⟩ := exists_smooth_resolvent ht ⟨by norm_num,hl⟩
  let y := V ∘ b
  have hy : ContDiff ℝ ∞ y := hv.comp hb
  have eq (x : G) : y x = b x + T (y x) := (he _).symm
  have err (x : G) : y x - b x = T (y x) := sub_eq_iff_eq_add'.mpr (eq _)
  refine ⟨y,hy,eq,fun x => ?_,fun x z => ?_,fun k D hD hd x hx => ?_⟩
  · rw [err]
    exact (ht' _).value.trans (by norm_num)
  · have hh := hl.dist_le_mul (y x) (y z)
    rw [dist_eq_norm,dist_eq_norm] at hh
    norm_num at hh
    rw [err,err]
    have hu : ‖y x-y z‖ ≤ ‖b x-b z‖ + ‖T (y x)-T (y z)‖ := by
      convert norm_add_le (b x-b z) (T (y x)-T (y z)) using 2
      rw [← add_sub_add_comm,← eq,← eq]
    linarith [norm_nonneg (b x-b z)]
  · exact JetAt.of_resolvent (by linarith) hb ht hy eq
      ((ht' _).deriv.value.trans (by norm_num)) (hx.mono le_rfl (by linarith))
      ((jet_postcomp hf (by linarith) hd _).linear L hL)

end StationaryEnds.RiemannianAppendix.Evolutions
