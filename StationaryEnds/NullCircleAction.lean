module

public import StationaryEnds.NullHolomorphicPair

/-!
# Unit-circle grading on the complex algebra

Rotating each homogeneous rank defines an isometric complex algebra
automorphism. Multiplicativity follows first on homogeneous real tensors
and extends by the norm-convergent decomposition of every element.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace ComplexSTF
open CanonicalJets

variable {z : ℂ}

/-- Assemble components with rank-dependent phase. -/
def rotate (z : ℂ) (hz : ‖z‖ = 1) (x : ComplexSTF) : ComplexSTF :=
  pair
    (STFAlg.mk' (fun k => (z^k • x).re.cmp k) (fun k => STFAlg.cmp_mem _ k) (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) x.block_summable
      exact (HermitianBlocks.left _ ((z^k • x).im.cmp k)).trans_eq (by
        change (z^k • x).block k = _
        rw [block_smul,norm_pow,hz,one_pow,one_mul])))
    (STFAlg.mk' (fun k => (z^k • x).im.cmp k) (fun k => STFAlg.cmp_mem _ k) (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) x.block_summable
      exact (HermitianBlocks.right ((z^k • x).re.cmp k) _).trans_eq (by
        change (z^k • x).block k = _
        rw [block_smul,norm_pow,hz,one_pow,one_mul])))

variable (hz : ‖z‖ = 1)

lemma rotate_re (x : ComplexSTF) (k : ℕ) :
    (rotate z hz x).re.cmp k = (z ^ k • x).re.cmp k := rfl
lemma rotate_im (x : ComplexSTF) (k : ℕ) :
    (rotate z hz x).im.cmp k = (z ^ k • x).im.cmp k := rfl

lemma rotate_norm (x : ComplexSTF) : ‖rotate z hz x‖ = ‖x‖ := by
  rw [norm_eq,norm_eq x]
  refine tsum_congr fun n => ?_
  change (z^n • x).block n = x.block n
  rw [block_smul,norm_pow,hz,one_pow,one_mul]

lemma rotate_add (x y : ComplexSTF) :
    rotate z hz (x+y) = rotate z hz x + rotate z hz y := by
  apply ext <;> apply STFAlg.ext <;> intro k
  · simp only [add_re,STFAlg.cmp_add,rotate_re,smul_add]
  · simp only [add_im,STFAlg.cmp_add,rotate_im,smul_add]

lemma rotate_smul (a : ℂ) (x : ComplexSTF) :
    rotate z hz (a • x) = a • rotate z hz x := by
  apply ext <;> apply STFAlg.ext <;> intro k
  · rw [rotate_re,smul_comm]
    simp only [smul_re,STFAlg.cmp_sub,STFAlg.cmp_smul,rotate_re,rotate_im]
  · rw [rotate_im,smul_comm]
    simp only [smul_im,STFAlg.cmp_add,STFAlg.cmp_smul,rotate_re,rotate_im]

lemma rotate_comp {a : ℂ} (ha : ‖a‖ = 1) (x : ComplexSTF) (h : z*a = 1) :
    rotate z hz (rotate a ha x) = x := by
  apply ext <;> apply STFAlg.ext <;> intro k
  · rw [rotate_re,← rotate_smul ha,rotate_re,smul_smul,← mul_pow,mul_comm a,h,one_pow,one_smul]
  · rw [rotate_im,← rotate_smul ha,rotate_im,smul_smul,← mul_pow,mul_comm a,h,one_pow,one_smul]

def phase : ComplexSTF →L[ℂ] ComplexSTF :=
  ({ toFun := rotate z hz
     map_add' := rotate_add hz
     map_smul' := rotate_smul hz } : ComplexSTF →ₗ[ℂ] ComplexSTF).mkContinuous 1
    (fun x => by rw [one_mul]; exact (rotate_norm hz x).le)

lemma phase_apply (x : ComplexSTF) : phase hz x = rotate z hz x := rfl

lemma phase_real {n : ℕ} (T : Tensor n) :
    phase hz (includeReal (rank n T)) = z^n • includeReal (rank n T) := by
  rw [phase_apply]
  apply ext <;> apply STFAlg.ext <;> intro k
  · rw [rotate_re]
    by_cases hk : k = n
    · rw [hk]
    have he : (rank n T).cmp k = 0 := STFAlg.isRank_single n T k hk
    simp only [smul_re,include_re,include_im,STFAlg.cmp_sub,STFAlg.cmp_smul,he,
      STFAlg.cmp_zero,smul_zero]
  · rw [rotate_im]
    by_cases hk : k = n
    · rw [hk]
    have he : (rank n T).cmp k = 0 := STFAlg.isRank_single n T k hk
    simp only [smul_im,include_re,include_im,STFAlg.cmp_add,STFAlg.cmp_smul,he,
      STFAlg.cmp_zero,smul_zero]

lemma real_basis_ext (f g : ComplexSTF →L[ℂ] ComplexSTF)
    (he : ∀ n T, f (includeReal (rank n T)) = g (includeReal (rank n T))) : f = g := by
  have ht (x : STFAlg) : f (includeReal x) = g (includeReal x) := by
    have h := (component_sum x).map includeReal.toAddMonoidHom include_isometry.continuous
    have hf := f.hasSum h
    have hg := g.hasSum h
    refine HasSum.unique ?_ hg
    exact hf.congr_fun (fun n => (he n (component n x)).symm)
  apply ContinuousLinearMap.ext
  intro x
  conv_lhs => rw [← split x]
  conv_rhs => rw [← split x]
  rw [map_add,map_add,map_smul,map_smul,ht,ht]

lemma phase_mul (x y : ComplexSTF) :
    phase hz (x*y) = phase hz x * phase hz y := by
  let M := ContinuousLinearMap.mul ℂ ComplexSTF
  have h₁ {i j : ℕ} (S : Tensor i) (T : Tensor j) :
      phase hz (includeReal (rank i S) * includeReal (rank j T)) =
        phase hz (includeReal (rank i S)) * phase hz (includeReal (rank j T)) := by
    rw [← map_mul,← rank_mul,phase_real,phase_real,phase_real,rank_mul,map_mul,
      smul_mul_smul_comm,pow_add]
  have h₂ {i : ℕ} (S : Tensor i) (v : ComplexSTF) :
      phase hz (includeReal (rank i S) * v) =
        phase hz (includeReal (rank i S)) * phase hz v :=
    DFunLike.congr_fun (real_basis_ext
      ((phase hz).comp (M (includeReal (rank i S))))
      ((M (phase hz (includeReal (rank i S)))).comp (phase hz))
      (fun _ T => h₁ S T)) v
  rw [mul_comm x,mul_comm (phase hz x)]
  refine DFunLike.congr_fun (real_basis_ext
    ((phase hz).comp (M y)) ((M (phase hz y)).comp (phase hz)) ?_) x
  intro i S
  exact (congrArg (phase hz) (mul_comm _ _)).trans
    ((h₂ S y).trans (mul_comm _ _))

lemma phase_one : phase hz 1 = 1 := by
  have h := phase_real hz unitT
  change phase hz (includeReal (STFAlg.single 0 unitT)) =
    z^0 • includeReal (STFAlg.single 0 unitT) at h
  rwa [STFAlg.single_unitT,map_one,pow_zero,one_smul] at h

def circleAction : ComplexSTF ≃ₐ[ℂ] ComplexSTF where
  toFun := phase hz
  invFun := phase (z := z⁻¹) (by rw [norm_inv,hz,inv_one])
  left_inv x := rotate_comp (by rw [norm_inv,hz,inv_one]) hz x
    (inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
  right_inv x := rotate_comp hz (by rw [norm_inv,hz,inv_one]) x
    (mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))
  map_add' := map_add _
  map_mul' := phase_mul hz
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,phase_one]

lemma action_isometry : Isometry (circleAction hz) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact rotate_norm hz _

end ComplexSTF

end StationaryEnds
