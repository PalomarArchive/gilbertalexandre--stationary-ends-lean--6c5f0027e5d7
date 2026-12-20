module

public import StationaryEnds.MomentRadius

/-!
# Representing a prescribed analytic germ by a small array

After a sufficiently small dilation, the complete Taylor tensors of
an analytic potential give a convergent representative in `XSpace 2`.
This representation uses no field equations and does not discard the
trace components of any jet.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Highest

open Set Filter Topology XSpace
open scoped ContDiff


open Theorem1 CoordinateHansen Unrestricted MomentRadius Matrix

variable {r ρ : ℝ} {g G : V → H} {u v a b : V → ℝ} {U : Pot2}

def list (u : V → ℝ) (n : ℕ) := taylorTensor n u

lemma factorial (hu : AnalyticAt ℝ u 0) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ Growth C L (list u) := by
  obtain ⟨C,L,hC,hL,hb⟩ := hu.exists_iteratedFDeriv_bound
  refine ⟨C+1,3*L+1,by positivity,by positivity,fun n => ?_⟩
  refine (Elliptic.norm_taylorTensor_le n u).trans ?_
  calc
    _ ≤ 3^n * (C*L^n*n.factorial) := mul_le_mul_of_nonneg_left (hb n) (by positivity)
    _ = C*(3*L)^n*n.factorial := by ring
    _ ≤ (C+1)*(3*L+1)^n*n.factorial := by gcongr <;> linarith

theorem equal_germs (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (h : ∀ n, taylorTensor n u = taylorTensor n v) : u =ᶠ[𝓝 0] v := by
  have hδ : (fun x => u x-v x) =ᶠ[𝓝 (0:V)] 0 := by
    apply eventuallyEq_zero_of_isO_all (hu.sub hv)
    intro N
    rw [isO_iff_jets (hu.sub hv)]
    intro n _
    have ht : taylorTensor n (fun x => u x-v x) = 0 := by
      rw [taylorTensor_sub hu.contDiffAt hv.contDiffAt,h n,sub_self]
    apply cmm_eq_zero_of_basis
    intro i
    have he := congrArg (fun T : Tensor n => T i) ht
    simpa [taylorTensor] using! he
  exact hδ.mono (fun _ hx => sub_eq_zero.mp hx)

lemma undilate {f : XSpace 2} (hρ : 0 < ρ) (he : evalX f =ᶠ[𝓝 0] homPot ρ u) :
    homPot ρ⁻¹ (evalX f) =ᶠ[𝓝 0] u := by
  have ht : Tendsto (fun x : V => ρ⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul (ρ⁻¹) : Continuous (fun x : V => ρ⁻¹ • x)).tendsto 0
  filter_upwards [he.comp_tendsto ht] with y hy
  change evalX f (ρ⁻¹ • y) = ρ * u (ρ • ρ⁻¹ • y) at hy
  rw [homPot,hy,smul_inv_smul₀ hρ.ne',inv_mul_cancel_left₀ hρ.ne']

theorem represent (hu : AnalyticAt ℝ u 0) :
    ∃ R > (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) R, ∃ f : XSpace 2,
      ‖f‖ ≤ delta0/2 ∧ homPot ρ⁻¹ (evalX f) =ᶠ[𝓝 0] u := by
  obtain ⟨C,L,hC,hL,hg⟩ := factorial hu
  refine ⟨scale C L,scale_pos hC hL,?_⟩
  intro ρ hρ
  have hr : 3 * ρ * L ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ.2 (by norm_num : (0:ℝ) ≤ 3))
      hL.le).trans (scale_small hC hL)
  obtain ⟨hn,_,hj⟩ := symmetric_series hC hL (fun n => isSymm_taylorTensor hu n) hg hρ.1 hr
  let f := ρ • harmonicPotential ρ (list u)
  refine ⟨f,?_,undilate hρ.1 (equal_germs (analyticAt_evalX _ zero_mem_openCube) ?_ ?_)⟩
  · unfold f
    rw [norm_smul,Real.norm_of_nonneg hρ.1.le]
    exact (mul_le_mul hρ.2 hn (norm_nonneg _) (scale_pos hC hL).le).trans (scale_seed hC hL)
  · exact analyticAt_const.mul (analyticAt_comp_smul (by rwa [smul_zero]))
  intro n
  rw [taylorTensor_homPot hρ.1.ne' hu.contDiffAt,taylorTensor_evalX]
  change jetL 2 n (ρ • harmonicPotential ρ (fun j => taylorTensor j u)) = _
  rw [map_smul,← jetAtZero,hj n,smul_smul,← pow_succ']

theorem pair (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    ∃ ρ > (0:ℝ), ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      homPot ρ⁻¹ (evalX U.1) =ᶠ[𝓝 0] u ∧ homPot ρ⁻¹ (evalX U.2) =ᶠ[𝓝 0] v := by
  obtain ⟨R,hR,h₁⟩ := represent hu
  obtain ⟨R',hR',h₂⟩ := represent hv
  have hρ := lt_min hR hR'
  obtain ⟨f,hf,hf'⟩ := h₁ _ ⟨hρ,min_le_left _ _⟩
  obtain ⟨g,hg,hg'⟩ := h₂ _ ⟨hρ,min_le_right _ _⟩
  exact ⟨_,hρ,(f,g),norm_prod_le_iff.mpr ⟨hf.trans (half_le_self delta0_pos.le),
    hg.trans (half_le_self delta0_pos.le)⟩,hf',hg'⟩
end StationaryEnds.Highest
