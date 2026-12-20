module

public import StationaryEnds.Completion.NullDataRecovery

/-!
# The null-data image as tensor lists

Only the rank-graded real tensors appear in the final characterization.
The factorial growth bounds use the Frobenius norms on those tensors.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open SeriesL1 Marked

abbrev ListOfRank (k : ℕ) := (n : ℕ) → Tensor (k+n)

variable {k : ℕ} {T U : ListOfRank k} {S : Series}

def encode (T : ListOfRank k) : Series :=
  PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • rank (k+n) (T n)

theorem encoded_jet (T : ListOfRank k) (n : ℕ) :
    psJet (encode T) n = rank (k+n) (T n) := by
  rw [psJet,encode,PowerSeries.coeff_mk,smul_inv_smul₀]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

theorem encoded_rank (T : ListOfRank k) : HasShift k (encode T) := by
  intro j i hi
  have hn : i ≠ k+j := by omega
  rw [encode,PowerSeries.coeff_mk,STFAlg.cmp_smul]
  exact (congrArg ((j.factorial : ℝ)⁻¹ • ·) (STFAlg.isRank_single _ _ i hn)).trans
    (smul_zero _)

theorem encoded_eq (hT : ∀ n, T n ∈ stf (k+n)) (hU : ∀ n, U n ∈ stf (k+n)) :
    encode T = encode U ↔ T = U := by
  refine ⟨fun h => ?_,congrArg encode⟩
  funext n
  have he := congrArg (fun Q => psJet Q n) h
  rw [encoded_jet,encoded_jet] at he
  rw [← stfProj_of_mem (hT n),← stfProj_of_mem (hU n),← rank_component,← rank_component,he]

theorem encoded_factorial (hT : ∀ n, T n ∈ stf (k+n)) :
    FactClass (psJet (encode T)) ↔ FactorialBound (fun n => ‖T n‖) := by
  have he (n : ℕ) : ‖psJet (encode T) n‖ = ‖T n‖ := by
    rw [encoded_jet]
    exact STFAlg.norm_single (hT n)
  simp only [FactClass,FactorialBound,he,abs_norm]
  constructor
  · rintro ⟨C,L,_,h⟩
    exact ⟨C,L,h⟩
  · rintro ⟨C,L,h⟩
    refine ⟨|C|,|L|,abs_nonneg _,fun n => (h n).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← abs_pow,← abs_mul]
    exact le_abs_self _

theorem encoded_zero (hT : ∀ n, T n ∈ stf (k+n)) :
    PowerSeries.coeff 0 (encode T) = 0 ↔ T 0 = 0 := by
  simp only [encode,PowerSeries.coeff_mk,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  rw [← stfProj_of_mem (hT 0),← rank_component,h]
  rfl

def derivatives (g : Point → Eikonal.Mat) (Q : TField k) : ListOfRank k :=
  fun n => stfProj (k+n) (atZero (covDerivIter g (inverse g) Q n))

theorem derivative_mem (g : Point → Eikonal.Mat) (Q : TField k) (n : ℕ) :
    derivatives g Q n ∈ stf (k+n) :=
  stfProj_mem _

theorem encoded_derivatives (g : Point → Eikonal.Mat) (Q : TField k) :
    encode (derivatives g Q) = covSeries g (inverse g) Q := by
  refine PowerSeries.ext fun n => ?_
  rw [encode,PowerSeries.coeff_mk,covSeries,PowerSeries.coeff_mk,derivatives,rank_stf]

def spinList (P : Orbit) (m : ℝ) : ListOfRank 0 :=
  derivatives (metric P m) (scalarTensor (spinField P m))

def ricciList (P : Orbit) (m : ℝ) : ListOfRank 2 :=
  derivatives (metric P m) (tfRicciField (metric P m) (inverse (metric P m)))

theorem encode_lists (P : Orbit) (m : ℝ) :
    (encode (spinList P m),encode (ricciList P m)) = nullData P m := by
  rw [spinList,ricciList,encoded_derivatives,encoded_derivatives]
  rfl

def RegularLists (ψ : ListOfRank 0) (Ψ : ListOfRank 2) : Prop :=
  ψ 0 = 0 ∧ (∀ n, ψ n ∈ stf (0+n) ∧ Ψ n ∈ stf (2+n)) ∧
    FactorialBound (fun n => ‖ψ n‖) ∧ FactorialBound (fun n => ‖Ψ n‖)

theorem list_class {ψ : ListOfRank 0} {Ψ : ListOfRank 2}
    (h : ∀ n, ψ n ∈ stf (0+n) ∧ Ψ n ∈ stf (2+n)) :
    RegularLists ψ Ψ ↔ NullClass (encode ψ,encode Ψ) := by
  have hl := fun n => (h n).1
  have hr := fun n => (h n).2
  rw [RegularLists,← encoded_zero hl,← encoded_factorial hl,← encoded_factorial hr]
  exact ⟨fun ⟨hz,_,hp,hq⟩ => ⟨encoded_rank _,encoded_rank _,hz,hp,hq⟩,
    fun e => ⟨e.zero,h,e.spinBound,e.curvatureBound⟩⟩

theorem regular_lists {P : Orbit} {m : ℝ} (h : Centered P m) :
    RegularLists (spinList P m) (ricciList P m) := by
  have he : ∀ n, spinList P m n ∈ stf (0+n) ∧ ricciList P m n ∈ stf (2+n) :=
    fun _ => ⟨stfProj_mem _,stfProj_mem _⟩
  rw [list_class he,encode_lists]
  exact h.bijection.1

theorem list_isometry {A B : Representative} {m : ℝ}
    (h : Centered A.orbit m) (j : Centered B.orbit m) :
    A.Isometric B ↔ spinList A.orbit m = spinList B.orbit m ∧
      ricciList A.orbit m = ricciList B.orbit m := by
  rw [isometric_iff h j,← encode_lists,← encode_lists,Prod.mk.injEq]
  exact and_congr (encoded_eq (fun _ => stfProj_mem _) (fun _ => stfProj_mem _))
    (encoded_eq (fun _ => stfProj_mem _) (fun _ => stfProj_mem _))

theorem list_image {m : ℝ} (hm : m ≠ 0) (ψ : ListOfRank 0) (Ψ : ListOfRank 2) :
    (∃ A : Representative, Centered A.orbit m ∧ spinList A.orbit m = ψ ∧ ricciList A.orbit m = Ψ)
    ↔ RegularLists ψ Ψ := by
  constructor
  · rintro ⟨A,h,rfl,rfl⟩
    exact regular_lists h
  · intro h
    obtain ⟨A,hc,he,_⟩ := ((list_class h.2.1).mp h).realize hm
    rw [← encode_lists,Prod.mk.injEq] at he
    exact ⟨A,hc,(encoded_eq (fun _ => stfProj_mem _) (fun n => (h.2.1 n).1)).mp he.1,
      (encoded_eq (fun _ => stfProj_mem _) (fun n => (h.2.1 n).2)).mp he.2⟩

end

end StationaryEnds.CanonicalJets
