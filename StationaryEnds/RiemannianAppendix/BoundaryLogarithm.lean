module

public import StationaryEnds.RiemannianAppendix.BoundaryEvolution

/-!
# The lifted logarithm

Initial velocity in the Dirichlet problem gives a logarithm on the
covering chart. The perturbation from the difference of the endpoints
is small and contracting in the second variable. This yields a fixed
coverage radius, orientation and uniform jet bounds.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.BoundaryEvolution

open Set Filter Topology Metric Evolutions
open scoped ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : C(E × E,E)}

namespace Family

variable (F : Family A)

def log (p : E × E) := (F.Y p start).2

def curve (p : E × E) := path p (A.comp (F.Y p))
def velocity (p : E × E) := speed p (A.comp (F.Y p))

theorem initial (p : E × E) : F.curve p 0 = p.1 := path_start _ _
theorem terminal (p : E × E) : F.curve p 1 = p.2 := path_stop _ _

theorem phase (p : E × E) (t : I) : (F.curve p t, F.velocity p t) = F.Y p t := by
  exact (extended_pair _ _ t).trans (congrArg (fun u : C(I,E × E) => u t) (F.equation p).symm)

theorem initial_velocity (p : E × E) : F.velocity p 0 = F.log p :=
  congrArg Prod.snd (F.phase p start)

theorem tangent (p : E × E) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (F.curve p) (F.velocity p t) t :=
  path_deriv _ _ ⟨t,ht⟩

theorem motion (p : E × E) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (F.velocity p) (A (F.curve p t,F.velocity p t)) t := by
  rw [F.phase p ⟨t,ht⟩]
  exact speed_deriv _ _ ⟨t,ht⟩

theorem phase_bound (p : E × E) (t : ℝ) (ht : t ∈ I) :
    ‖(F.curve p t,F.velocity p t)‖ ≤ 2 * ‖p‖ + 1/16 := by
  rw [F.phase p ⟨t,ht⟩]
  apply ((F.Y p).norm_coe_le_norm _).trans
  linarith [norm_le_norm_sub_add (F.Y p) (straight p),F.close p,straight_norm p]

def atZero : C(I,E × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (ContinuousMap.evalCLM ℝ start)

omit [CompleteSpace E] in
theorem atZero_norm (u : C(I,E × E)) : ‖atZero u‖ ≤ ‖u‖ := by
  apply le_trans _ (u.norm_coe_le_norm start)
  rw [Prod.norm_def]
  exact le_max_right _ _

theorem smooth_log : ContDiff ℝ ∞ F.log :=
  (atZero (E := E)).contDiff.comp F.smooth

def remainder (x z : E) := F.log (x,z) - (z-x)

theorem remainder_eq (x z : E) :
    F.remainder x z = atZero (F.Y (x,z) - straight (x,z)) := rfl

theorem remainder_norm (x z : E) : ‖F.remainder x z‖ ≤ 1/16 := by
  rw [F.remainder_eq]
  exact (atZero_norm _).trans (F.close _)

theorem remainder_delta (x z y : E) :
    ‖F.remainder x z - F.remainder x y‖ ≤ (1/4) * ‖z-y‖ := by
  rw [F.remainder_eq,F.remainder_eq,← map_sub]
  apply (atZero_norm _).trans
  simpa [Prod.norm_def] using F.difference (x,z) (x,y)

theorem injective (x : E) : Function.Injective (fun z => F.log (x,z)) := by
  intro z y he
  change F.log (x,z) = F.log (x,y) at he
  have hh := F.remainder_delta x z y
  have hz : F.remainder x z - F.remainder x y = -(z-y) := by
    rw [remainder,remainder,he];abel
  rw [hz,norm_neg] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-y)]))

theorem surjects (x v : E) : ∃ z, F.log (x,z) = v ∧ ‖z‖ ≤ ‖x‖ + ‖v‖ + 1/16 := by
  let T := fun z => x + v - F.remainder x z
  have hc : ContractingWith (1/4 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z y => ?_⟩
    simp only [T,dist_eq_norm,sub_sub_sub_cancel_left]
    norm_num
    simpa [norm_sub_rev z y] using F.remainder_delta x y z
  let z := ContractingWith.fixedPoint T hc
  have he : x + v - F.remainder x z = z := ContractingWith.fixedPoint_isFixedPt hc
  refine ⟨z,?_,?_⟩
  · rw [remainder] at he
    apply sub_eq_zero.mp
    calc
      _ = z - (x + v - (F.log (x,z) - (z-x))) := by abel
      _ = 0 := by rw [he,sub_self]
  · exact (congrArg norm he.symm).le.trans ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) (F.remainder_norm _ _)))

theorem covers {x v : E} (hx : ‖x‖ ≤ 5/2) (hv : ‖v‖ ≤ 1/4) :
    v ∈ (fun z => F.log (x,z)) '' closedBall 0 3 := by
  obtain ⟨z,he,hu⟩ := F.surjects x v
  exact ⟨z,mem_closedBall.mpr (by rw [dist_zero_right];linarith),he⟩

theorem differential_error (x z : E) :
    ‖fderiv ℝ (fun y => F.log (x,y)) z - ContinuousLinearMap.id ℝ E‖ ≤ 1/4 := by
  have hd : DifferentiableAt ℝ (fun y => F.log (x,y)) z :=
    (F.smooth_log.differentiable (by simp) (x,z)).comp (f := fun y => (x,y)) z (by fun_prop)
  have hu := hd.hasFDerivAt.sub ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)
  exact hu.le_of_lip' (by norm_num) (Eventually.of_forall fun y => F.remainder_delta x y z)

theorem log_jet (k : ℕ) (D : ℝ) (hD : 1 ≤ D) (hA : ∀ v, JetAt k D A v)
    (p : E × E) (hp : JetAt k D straight p) :
    JetAt k (JetAt.solutionBound (2*D) k) F.log p :=
  (F.bounds k D hD hA p hp).postcomp atZero
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]; exact atZero_norm u)

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
theorem det_near {L : E →L[ℝ] E}
    (h : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1/4) : 0 < L.det := by
  let B := L - ContinuousLinearMap.id ℝ E
  let M := fun t : ℝ => ContinuousLinearMap.id ℝ E + t • B
  have hc : Continuous (fun t => (M t).det) :=
    ContinuousLinearMap.continuous_det.comp (by unfold M; fun_prop)
  by_contra! hh
  have h₀ : (M 0).det = 1 := by
    rw [show M 0 = ContinuousLinearMap.id ℝ E by simp [M]]
    exact LinearMap.det_id
  have h₁ : (M 1).det ≤ 0 := by simpa [M,B] using hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show 0 ∈ Icc ((M 1).det) ((M 0).det) from ⟨h₁,zero_le_one.trans h₀.ge⟩)
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    (show LinearMap.det (M t).toLinearMap = 0 from he)
  apply LinearMap.ker_eq_bot.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change u + t • B u = 0 at hu
  have hu' : u = -(t • B u) := eq_neg_of_add_eq_zero_left hu
  have he' : ‖u‖ = t * ‖B u‖ := by
    conv_lhs => rw [hu',norm_neg,norm_smul,Real.norm_of_nonneg ht.1]
  have hB : ‖B u‖ ≤ (1/4) * ‖u‖ := (B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  exact norm_eq_zero.mp (by linarith [norm_nonneg u,mul_le_of_le_one_left (norm_nonneg (B u)) ht.2])

theorem orientation (x z : E) : 0 < (fderiv ℝ (fun y => F.log (x,y)) z).det :=
  det_near (F.differential_error x z)

theorem log_bound (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ A : C(E × E,E), (∀ v, JetAt k D A v) → ∀ F : Family A,
      ∀ p ∈ closedBall (0:E × E) 4, JetAt k M F.log p := by
  obtain ⟨Q,hQ,h⟩ := JetAt.compact (isCompact_closedBall (0:E × E) 4)
    (f := straight) (fun _ _ => straight_smooth.contDiffAt) k
  exact ⟨_,JetAt.solutionBound_ge_one (2 * max D Q) k,fun _ hA F p hp =>
    F.log_jet _ _ (hD.trans (le_max_left _ _)) (fun v => (hA v).mono le_rfl (le_max_left _ _))
      p ((h p hp).mono le_rfl (le_max_right _ _))⟩

end Family

end StationaryEnds.RiemannianAppendix.BoundaryEvolution
