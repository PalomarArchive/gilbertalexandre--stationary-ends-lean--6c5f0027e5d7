module

public import StationaryEnds.GermBanach

/-!
# The sharp Laplace estimate stated entirely in terms of functions

A cost is the weighted sum of absolute coefficients of any convergent
representation of the germ. Taking its infimum gives the quotient norm.
This formulation does not require the user to choose a representative
of the trace ideal.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.GermQuotient

open Set Filter Topology
open scoped ContDiff


open XSpace

variable {p : ℕ} {f g : Point → ℝ}

/-- The attainable weighted representation costs for a germ. -/
def costs (p : ℕ) (f : Point → ℝ) : Set ℝ :=
  {c | ∃ a : QIdx → ℝ, HasSum (fun i => |a i| * idxWeight p i) c ∧
    ∀ᶠ x in 𝓝 0, HasSum (fun i => a i * monoS x i) (f x)}

lemma has_cost_iff {c : ℝ} :
    c ∈ costs p f ↔ ∃ a : XSpace p, value (proj p a) =ᶠ[𝓝 0] f ∧ ‖a‖ = c := by
  constructor
  · rintro ⟨b,hb,he⟩
    let a := ofCoeff p b hb.summable
    have hc : coeff a = b := coeff_ofCoeff _ _
    refine ⟨a,(near_proj zero_mem_openCube a).trans ?_,?_⟩
    · rw [evalX_eq_evalC,hc]
      exact he.mono fun _ h => h.tsum_eq
    rw [norm_eq_tsum,hc]
    exact hb.tsum_eq
  rintro ⟨a,ha,rfl⟩
  refine ⟨coeff a,by rw [norm_eq_tsum]; exact (summable_coeff a).hasSum,?_⟩
  filter_upwards [ha,near_proj zero_mem_openCube a,openCube_mem_nhds zero_mem_openCube]
    with x hx hv hb
  rw [← hx,hv]
  have h := (summable_evalX a (inBox_of_mem_openCube hb)).hasSum
  simpa only [evalX,monoS,mono,radS_eq_sqR] using h

lemma costs_nonempty : (costs p f).Nonempty ↔ ∃ a : X p, value a =ᶠ[𝓝 0] f := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨a,ha,-⟩ := has_cost_iff.mp hc
    exact ⟨_,ha⟩
  rintro ⟨a,ha⟩
  obtain ⟨a,rfl⟩ := proj_surj _ a
  exact ⟨_,has_cost_iff.mpr ⟨a,ha,rfl⟩⟩

lemma norm_costs {a : X p} (ha : value a =ᶠ[𝓝 0] f) : sInf (costs p f) = ‖a‖ := by
  rw [norm_eq]
  refine congrArg sInf (Set.ext fun c => ?_)
  rw [has_cost_iff]
  exact exists_congr fun b => and_congr_left fun _ =>
    ⟨fun h => (eq_iff_germ _ _).mpr (h.trans ha.symm),fun h => h.symm ▸ ha⟩

/-- The flat Laplacian equation with zero harmonic part in every degree. -/
def TraceInverse (f g : Point → ℝ) : Prop :=
  (costs 0 f).Nonempty ∧ (costs 2 g).Nonempty ∧
  (∀ᶠ x in 𝓝 0, flatLap g x = f x) ∧ ∀ n, stfProj n (taylorTensor n g) = 0

lemma harmonic_stf_zero (b : X 2) (hb : laplace b = 0)
    (hj : ∀ n, stfProj n (jet 2 n b) = 0) : b = 0 := by
  obtain ⟨a,rfl⟩ := proj_surj 2 b
  rw [laplace,descend_proj,proj_zero] at hb
  apply proj_zero.mpr
  refine mem_null_of_jets fun n => ?_
  have he : jetAtZero n a ∈ stf n := ⟨isSymm_jetAtZero n _,harmonic_trace hb n⟩
  exact (stfProj_of_mem he).symm.trans (hj n)

lemma inverse_jet_zero (a : X 0) (n : ℕ) : stfProj n (jet 2 n (inverse a)) = 0 := by
  obtain ⟨a,rfl⟩ := proj_surj 0 a
  exact stfProj_jetAtZero_of_isSDivisible (isSDivisible_lapInv a) n

lemma inverse_iff {a : X 0} (ha : value a =ᶠ[𝓝 0] f) :
    TraceInverse f g ↔ value (inverse a) =ᶠ[𝓝 0] g := by
  constructor
  · rintro ⟨-,hg,hl,hj⟩
    obtain ⟨b,hb⟩ := costs_nonempty.mp hg
    have hm : laplace b = a := by
      apply (eq_iff_germ _ _).mpr
      filter_upwards [openCube_mem_nhds zero_mem_openCube,ha,hl,hb.eventually_nhds]
        with x hx hx₁ hx₂ hx₃
      rw [laplace_spec _ hx,hx₁,← hx₂]
      apply Finset.sum_congr rfl
      intro i _
      apply pd_congr
      exact hx₃.eventually_nhds.mono fun _ hy => pd_congr hy i
    have he : b = inverse a := by
      apply sub_eq_zero.mp
      refine harmonic_stf_zero _ (by rw [map_sub,hm,laplace_inverse,sub_self]) ?_
      intro n
      rw [map_sub,map_sub,inverse_jet_zero,sub_zero,jet_value,taylorTensor_congr hb,hj]
    exact he ▸ hb
  intro hb
  refine ⟨costs_nonempty.mpr ⟨_,ha⟩,costs_nonempty.mpr ⟨_,hb⟩,?_,fun n => ?_⟩
  · filter_upwards [openCube_mem_nhds zero_mem_openCube,ha,hb.eventually_nhds]
      with x hx hx₁ hx₂
    rw [← hx₁,← laplace_inverse a,laplace_spec _ hx]
    apply Finset.sum_congr rfl
    intro i _
    apply pd_congr
    exact hx₂.eventually_nhds.mono fun _ hy => (pd_congr hy i).symm
  rw [← taylorTensor_congr hb,← jet_value,inverse_jet_zero]

theorem sharp :
    (∀ f, (costs 0 f).Nonempty → ∃ g, TraceInverse f g ∧
      ∀ h, TraceInverse f h → h =ᶠ[𝓝 0] g) ∧
    (∀ f g, TraceInverse f g → sInf (costs 2 g) ≤ 3/4 * sInf (costs 0 f)) ∧
    (∃ g, TraceInverse 1 g ∧ sInf (costs 0 1) = 1 ∧ sInf (costs 2 g) = 3/4) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨a,ha⟩ := costs_nonempty.mp hf
    exact ⟨_,(inverse_iff ha).mpr EventuallyEq.rfl,fun _ h => ((inverse_iff ha).mp h).symm⟩
  · intro f g h
    obtain ⟨a,ha⟩ := costs_nonempty.mp h.1
    rw [norm_costs ha,norm_costs ((inverse_iff ha).mp h)]
    exact (inverse.le_opNorm a).trans (mul_le_mul_of_nonneg_right norm_inverse_le (norm_nonneg _))
  have h : value (1:X 0) =ᶠ[𝓝 0] 1 := by
    filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
    simp [value,inBox_of_mem_openCube hx]
  refine ⟨_,(inverse_iff h).mpr EventuallyEq.rfl,?_,?_⟩
  · rw [norm_costs h,norm_one]
  exact (norm_costs (a := inverse 1) EventuallyEq.rfl).trans norm_inverse_one

end StationaryEnds.GermQuotient
