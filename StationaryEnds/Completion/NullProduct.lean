module

public import StationaryEnds.Completion.KerrTrace
public import StationaryEnds.STFNullComplete

/-!
# The algebra of trace-free Taylor jets

The Cartesian Taylor map respects multiplication after projection to the
graded symmetric trace-free algebra. It sends the Euler operator to the
formal Euler operator and annihilates analytic multiples of the radius squared.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open Finset

def rank (k : ℕ) : Tensor k →ₗ[ℝ] STFAlg where
  toFun := STFAlg.single k
  map_add' := by
    intro a b
    refine STFAlg.ext fun j => ?_
    by_cases hj : j = k
    · subst j
      simp [STFAlg.single,STFAlg.cmp_add]
    · simp [STFAlg.cmp_add,STFAlg.isRank_single _ _ _ hj]
  map_smul' := STFAlg.single_smul k

theorem rank_component {n : ℕ} (T : Tensor n) :
    (rank n T).cmp n = stfProj n T := by
  simp [rank,STFAlg.single]

theorem rank_eq {n : ℕ} {T U : Tensor n} (h : stfProj n T = stfProj n U) :
    rank n T = rank n U := by
  refine STFAlg.ext fun i => ?_
  by_cases hi : i = n
  · subst i
    rwa [rank_component,rank_component]
  · exact (STFAlg.isRank_single n T i hi).trans (STFAlg.isRank_single n U i hi).symm

theorem rank_stf {n : ℕ} (T : Tensor n) : rank n (stfProj n T) = rank n T :=
  rank_eq (stfProj_idem _)

theorem rank_sym {n : ℕ} (T : Tensor n) : rank n (symz T) = rank n T :=
  rank_eq (stfProj_symz T)

theorem rank_mul {i j : ℕ} (S : Tensor i) (T : Tensor j) :
    rank (i+j) (tprod S T) = rank i S * rank j T := by
  refine STFAlg.ext fun n => ?_
  rw [STFAlg.cmp_mul,gmul_eq_sum_gstf,Finset.sum_eq_single (i,j)]
  · by_cases hn : i+j = n
    · subst n
      rw [rank_component,rank_component,rank_component,gstf_of_eq rfl,castT_rfl,
        stfMul_stfProj_left,stfMul_stfProj_right]
      rfl
    · rw [show (rank (i+j) (tprod S T)).cmp n = 0 from STFAlg.isRank_single _ _ _ (Ne.symm hn),
        gstf,dite_eq_right hn]
  · rintro ⟨k,l⟩ _ h
    by_cases hi : k = i
    · have hj : l ≠ j := fun e => h (Prod.ext hi e)
      exact (congrArg (gstf n k l ((rank i S).cmp k)) (STFAlg.isRank_single j T l hj)).trans
        (gstf_zeroR _ _ _ _)
    · exact (congrArg (fun u => gstf n k l u ((rank j T).cmp l)) (STFAlg.isRank_single i S k hi)).trans
        (gstf_zeroL _ _ _ _)
  · intro h
    have hn : i+j ≠ n := fun e => h (Finset.HasAntidiagonal.mem_antidiagonal.mpr e)
    rw [gstf,dite_eq_right hn]

theorem tensor_apply_sum {n : ℕ} {ι : Type} (s : Finset ι) (T : ι → Tensor n) (u : Fin n → Fin 3) :
    (∑ i ∈ s, T i) u = ∑ i ∈ s, T i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ih]

theorem tensor_sum {n : ℕ} {ι : Type} (s : Finset ι) (T : ι → Tensor n) (v : Point) :
    tensorML (∑ i ∈ s, T i) (fun _ => v) =
      ∑ i ∈ s, tensorML (T i) (fun _ => v) := by
  simp only [tensorML_apply,tensor_apply_sum,sum_mul]
  rw [Finset.sum_comm]

def shifted (n i j : ℕ) (S : Tensor i) (T : Tensor j) : Tensor n :=
  if h : i+j=n then castT h (tprod S T) else 0

theorem shifted_value {i j n : ℕ} (h : i+j=n) (S : Tensor i) (T : Tensor j) (v : Point) :
    tensorML (shifted n i j S T) (fun _ => v) =
      tensorML S (fun _ => v) * tensorML T (fun _ => v) := by
  subst n
  rw [shifted,dite_eq_left rfl,castT_rfl,tensorML_tprod_diag]

theorem rank_shifted {i j n : ℕ} (h : i+j=n) (S : Tensor i) (T : Tensor j) :
    rank n (shifted n i j S T) = rank i S * rank j T := by
  subst n
  rw [shifted,dite_eq_left rfl,castT_rfl,rank_mul]

variable {f g : Point → ℝ}

theorem product_tensor (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    taylorTensor n (fun x => f x * g x) =
    ∑ i ∈ range (n+1), (n.choose i : ℝ) •
      symz (shifted n i (n-i) (taylorTensor i f) (taylorTensor (n-i) g)) := by
  refine eq_of_diag (isSymm_taylorTensor (hf.fun_mul hg) n) ?_ (fun v => ?_)
  · intro e u
    simp only [tensor_apply_sum,PiLp.smul_apply]
    exact sum_congr rfl fun i _ => congrArg ((n.choose i : ℝ) • ·) (isSymm_symz _ _ _)
  · rw [tensorML_taylorTensor_ray (hf.fun_mul hg),tensor_sum,
      iteratedDeriv_fun_mul (analyticAt_ray hf v).contDiffAt (analyticAt_ray hg v).contDiffAt]
    refine sum_congr rfl fun i hi => ?_
    have h : i+(n-i)=n := by simp at hi; omega
    rw [tensorML_smul,tensorML_symz_diag,shifted_value h,
      tensorML_taylorTensor_ray hf,tensorML_taylorTensor_ray hg,mul_assoc]

abbrev Series := PowerSeries STFAlg

/-- Symmetric trace-free coordinate Taylor coefficients, one rank at
a time, embedded in the Banach algebra used by the null-data map. -/
def jet (f : Point → ℝ) : Series := momentSeries (fun n => taylorTensor n f)

theorem coeff_jet (n : ℕ) (f : Point → ℝ) :
    coeff n (jet f) = (n.factorial : ℝ)⁻¹ • rank n (taylorTensor n f) :=
  coeff_momentSeries _ n

theorem jet_product (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x*g x) = jet f * jet g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_jet,product_tensor hf hg,map_sum,Finset.smul_sum,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hl : i ≤ n := by simp at hi; omega
  have h : i+(n-i)=n := by omega
  rw [map_smul,rank_sym,rank_shifted h,smul_smul,coeff_jet,coeff_jet,smul_mul_smul_comm]
  congr 1
  have he : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  field_simp
  linarith

theorem jet_trace (h : Kerr.TraceEq f g) : jet f = jet g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_jet,coeff_jet,rank_eq (h.projection n)]

theorem jet_congr (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_jet,coeff_jet,taylorTensor_congr h n]

theorem jet_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x-g x) = jet f - jet g := by
  refine PowerSeries.ext fun n => ?_
  rw [map_sub,coeff_jet,coeff_jet,coeff_jet,taylorTensor_sub hf.contDiffAt hg.contDiffAt,
    map_sub,smul_sub]

theorem jet_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (fun x => f x+g x) = jet f + jet g := by
  rw [← sub_eq_iff_eq_add,← jet_sub (hf.fun_add hg) hg]
  simp

theorem jet_zero (f : Point → ℝ) : coeff 0 (jet f) = f 0 • (1 : STFAlg) := by
  have he : taylorTensor 0 f = f 0 • unitT := by
    ext i
    simp [taylorTensor,unitT]
  rw [coeff_jet,he,map_smul,show rank 0 unitT = 1 from STFAlg.single_unitT]
  simp

theorem jet_const (c : ℝ) : jet (fun _ => c) = c • (1 : Series) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [jet_zero]
  | succ n =>
    have hc : AnalyticAt ℝ (fun _ : Point => c) 0 := analyticAt_const
    have he : taylorTensor (n+1) (fun _ => c) = 0 := by
      refine eq_of_diag (isSymm_taylorTensor hc _) (isSymm_zero _) fun v => ?_
      rw [tensorML_taylorTensor_ray hc,tensorML_zero]
      simp [iteratedDeriv_const]
    rw [coeff_jet,he,map_zero,smul_zero]
    simp

theorem jet_nat (n : ℕ) : jet (fun _ => (n : ℝ)) = n := by
  rw [jet_const,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]

theorem jet_euler (hf : AnalyticAt ℝ f 0) :
    jet (eulerF f) = X * derivative (jet f) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_jet,taylorTensor_eulerF hf,map_smul,smul_comm,Nat.cast_smul_eq_nsmul,
    ← coeff_jet,nsmul_eq_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]


end

end StationaryEnds.CanonicalJets
