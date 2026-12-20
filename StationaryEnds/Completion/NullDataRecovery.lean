module

public import StationaryEnds.Completion.NullDataGeometry

/-!
# Recovering a stationary vacuum germ from its geometric null data

Each rank component of the reverse transform gives the corresponding
moment tensor. The marked realization theorem then gives a spacetime
representative, and equality of the geometric covariant data is equivalent
to a marked spacetime isometry.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open SeriesL1 Marked

variable {P : Orbit} {m : ℝ} {S : Series × Series}

def extract (T : Series) : Moments := fun n => (psJet T n).cmp n

theorem extracted_mem (T : Series) (n : ℕ) : extract T n ∈ stf n :=
  STFAlg.cmp_mem _ _

theorem extract_series {M : Moments} (h : ∀ n, M n ∈ stf n) :
    extract (momentSeries M) = M := by
  funext n
  rw [extract,psJet_momentSeries,STFAlg.cmp_single_self (h n)]

theorem scalar_shift {n : ℕ} {T : Series} (h : HasShift n T) (c : ℝ) :
    HasShift n (c • T) := by
  intro j i hi
  rw [PowerSeries.coeff_smul,STFAlg.cmp_smul,h j i hi,smul_zero]

theorem series_extract {T : Series} (h : HasShift 0 T) :
    momentSeries (extract T) = T := by
  refine PowerSeries.ext fun n => ?_
  have hm : STFAlg.single n (extract T n) = psJet T n := by
    refine STFAlg.ext fun i => ?_
    by_cases e : i = n
    · subst i
      exact STFAlg.cmp_single_self (extracted_mem T n)
    · rw [STFAlg.isRank_single n (extract T n) i e,psJet,STFAlg.cmp_smul,h n i e,smul_zero]
  rw [coeff_momentSeries,hm,psJet,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

theorem extracted_factorial {T : Series} (h : HasShift 0 T) (hc : FactClass (psJet T)) :
    FactorialClass (extract T) :=
  (factClass_momentSeries_iff (extracted_mem T)).mp (by rwa [series_extract h])

theorem extracted_zero {T : Series} {n : ℕ} (h : PowerSeries.coeff n T = 0) :
    extract T n = 0 := by
  rw [extract,psJet,h,smul_zero]
  rfl

def recovered (m : ℝ) (S : Series × Series) := pairBwdMass m S.1 S.2

theorem NullClass.rank_recovered (h : NullClass S) (m : ℝ) :
    HasShift 0 (recovered m S).1 ∧ HasShift 0 (recovered m S).2 := by
  have h0 : PowerSeries.coeff 0 (m⁻¹ • S.1) = 0 := by
    rw [PowerSeries.coeff_smul,h.zero,smul_zero]
  obtain ⟨hm,hj⟩ := (pair_rank_preservation_bwd (R:=S.2) h0).mp
    ⟨scalar_shift h.spin _,h.curvature⟩
  exact ⟨scalar_shift hm _,scalar_shift hj _⟩

theorem NullClass.admissible (h : NullClass S) (hm : m ≠ 0) :
    Marked.Admissible (extract (recovered m S).1,extract (recovered m S).2) := by
  obtain ⟨hu,hv,_,hz,_⟩ :=
    (prop_null_pair_bijection_mass hm).2 S.1 S.2 h.zero h.spinBound h.curvatureBound
  obtain ⟨h₁,h₂⟩ := h.rank_recovered m
  exact ⟨extracted_mem _,extracted_mem _,extracted_factorial h₁ hu,extracted_factorial h₂ hv,
    extracted_zero hz⟩

theorem NullClass.realize (h : NullClass S) (hm : m ≠ 0) :
    ∃ A : Representative, Centered A.orbit m ∧ nullData A.orbit m = S ∧ ADM.Scaled 2 A.α := by
  obtain ⟨A,ha,hd⟩ := Marked.realize_admissible (h.admissible hm)
  have hM : A.orbit.mass = extract (recovered m S).1 := congrArg Prod.fst ha
  have hJ : A.orbit.current = extract (recovered m S).2 := congrArg Prod.snd ha
  obtain ⟨_,_,hm0,hj0,hm1,he⟩ :=
    (prop_null_pair_bijection_mass hm).2 S.1 S.2 h.zero h.spinBound h.curvatureBound
  obtain ⟨h₁,h₂⟩ := h.rank_recovered m
  have hm' : jet A.orbit.M = (recovered m S).1 := by rw [← mass_series,hM,series_extract h₁]
  have hj' : jet A.orbit.J = (recovered m S).2 := by rw [← current_series,hJ,series_extract h₂]
  have h1 : (1:STFAlg) ≠ 0 := fun e => by
    have ha := congrArg norm e
    rw [norm_one,norm_zero] at ha
    exact one_ne_zero ha
  have hc : Centered A.orbit m := by
    constructor
    · exact hm
    · apply smul_left_injective ℝ h1
      dsimp only
      rw [← jet_zero A.orbit.M,hm',← Algebra.algebraMap_eq_smul_one]
      exact hm0
    · apply smul_left_injective ℝ h1
      dsimp only
      rw [← jet_zero A.orbit.J,hj',zero_smul]
      exact hj0
    · rw [hM]
      exact extracted_zero hm1
  refine ⟨A,hc,?_,hd⟩
  rw [hc.null_data,mass_series,current_series,hm',hj']
  exact he

theorem Centered.recover (h : Centered P m) :
    let S := recovered m (nullData P m)
    (extract S.1,extract S.2) = (P.mass,P.current) := by
  obtain ⟨hm,hj,_⟩ := P.bounds
  simp only [recovered,h.bijection.2,extract_series hm,extract_series hj]

theorem isometric_iff {A B : Representative} (h : Centered A.orbit m) (k : Centered B.orbit m) :
    A.Isometric B ↔ nullData A.orbit m = nullData B.orbit m := by
  rw [Representative.isometric_iff]
  constructor
  · intro he
    have hM : A.orbit.mass = B.orbit.mass := congrArg Prod.fst he
    have hJ : A.orbit.current = B.orbit.current := congrArg Prod.snd he
    rw [h.null_data,k.null_data,hM,hJ]
  · intro he
    rw [Representative.moments,Representative.moments,← h.recover,← k.recover,he]

/-- Null data classify the centered marked stationary spacetime germs at
fixed nonzero mass, and have exactly the rank-graded factorial image. -/
theorem correspondence (hm : m ≠ 0) :
    (∀ A B : Representative, Centered A.orbit m → Centered B.orbit m →
      (A.Isometric B ↔ nullData A.orbit m = nullData B.orbit m)) ∧
    (∀ S, (∃ A : Representative, Centered A.orbit m ∧ nullData A.orbit m = S) ↔ NullClass S) := by
  refine ⟨fun _ _ h k => isometric_iff h k,fun S => ?_⟩
  constructor
  · rintro ⟨A,h,rfl⟩
    exact h.bijection.1
  · intro h
    obtain ⟨A,hc,he,_⟩ := h.realize hm
    exact ⟨A,hc,he⟩

end

end StationaryEnds.CanonicalJets
