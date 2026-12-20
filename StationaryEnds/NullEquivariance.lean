module

public import StationaryEnds.NullReverseDisc
public import StationaryEnds.NullCircleAction

/-!
# The unit-circle criterion for the tensor rank shift

The forward implication holds on the closed ball by absolute summability.
For necessity it suffices to test on the scalar unit line. Primitive roots
of unity distinguish any two ranks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace ComplexSTF

open CanonicalJets
open scoped Topology

variable {z : ℂ}

lemma homogeneous_phase {x : STFAlg} {k : ℕ} (h : STFAlg.IsRank k x) (hz : ‖z‖ = 1) :
    phase hz (includeReal x) = z^k • includeReal x := by
  have he : rank k (x.cmp k) = x := by
    apply STFAlg.ext
    intro i
    by_cases hi : i = k
    · subst i
      exact STFAlg.cmp_single_self (x.cmp_mem k)
    rw [h i hi]
    exact STFAlg.isRank_single k _ i hi
  simpa only [he] using phase_real hz (x.cmp k)

lemma homogeneous_of_phases {x : STFAlg} {k : ℕ}
    (h : ∀ z : ℂ, ∀ hz : ‖z‖ = 1, phase hz (includeReal x) = z^k • includeReal x) :
    STFAlg.IsRank k x := by
  intro i hi
  by_contra hn
  let m := i+k+1
  have hm : m ≠ 0 := by unfold m; omega
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z m := ⟨_,Complex.isPrimitiveRoot_exp _ hm⟩
  have he := h z (hz.norm'_eq_one hm)
  rw [phase_apply] at he
  have hr := congrArg (fun y : ComplexSTF => y.re.cmp i) he
  have hj := congrArg (fun y : ComplexSTF => y.im.cmp i) he
  simp only [rotate_re,rotate_im,smul_re,smul_im,include_re,include_im,
    STFAlg.cmp_smul,smul_zero,sub_zero,zero_add] at hr hj
  exact hi (hz.pow_inj (by unfold m; omega) (by unfold m; omega)
    (Complex.ext ((smul_left_injective ℝ hn) hr) ((smul_left_injective ℝ hn) hj)))

end ComplexSTF

namespace SeriesL1
open ComplexSTF

variable {P : PowerSeries STFAlg} {r : ℝ} {d : ℕ}

/-- The grading identity on every point of the closed ball. -/
def Equivariant (P : PowerSeries STFAlg) (r : ℝ) (d : ℕ) : Prop :=
  ∀ (z : ℂ) (hz : ‖z‖ = 1) (x : ComplexSTF), ‖x‖ ≤ r →
    phase hz (value P x) = z^d • value P (z • phase hz x)

lemma equivariant_of_shift (hp : OnDisc P r) (h : HasShift d P) : Equivariant P r d := by
  intro z hz x hx
  have hx' : ‖z • phase hz x‖ ≤ r := by
    rw [norm_smul,hz,one_mul,phase_apply,rotate_norm]
    exact hx
  let L := z^d • ContinuousLinearMap.id ℂ ComplexSTF
  change phase hz (value P x) = L (value P _)
  unfold value
  rw [(phase hz).map_tsum (hp.2 _ hx).of_norm,L.map_tsum (hp.2 _ hx').of_norm]
  apply tsum_congr
  intro n
  have hn : phase hz (x^n) = phase hz x ^ n := map_pow (circleAction hz) x n
  simp only [L,smul_apply,ContinuousLinearMap.id_apply]
  rw [phase_mul,hn,homogeneous_phase (h n),pow_add,smul_pow,mul_smul_comm,
    smul_mul_assoc,smul_smul,mul_comm (z^n)]

lemma shift_of_equivariant (hp : OnDisc P r) (hr : 0 < r) (h : Equivariant P r d) :
    HasShift d P := by
  intro n
  apply homogeneous_of_phases
  intro z hz
  let f := z • ContinuousLinearMap.id ℂ ℂ
  let L := z^d • ContinuousLinearMap.id ℂ ComplexSTF
  have h₁ := (phase hz).comp_hasFPowerSeriesOnBall (hp.power hr)
  have ht : HasFPowerSeriesOnBall (line P) (lineExpansion P) (f 0) (ENNReal.ofReal r) := by
    rw [map_zero]
    exact hp.power hr
  have h₂ := L.comp_hasFPowerSeriesOnBall ht.compContinuousLinearMap
  have he : (phase hz).compFormalMultilinearSeries (lineExpansion P) =
      L.compFormalMultilinearSeries ((lineExpansion P).compContinuousLinearMap f) := by
    refine h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      h₂.hasFPowerSeriesAt ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with t ht'
    have ht'' : ‖t • (1:ComplexSTF)‖ ≤ r := by
      rw [norm_smul,norm_one,mul_one]
      simpa using (Metric.mem_ball.mp ht').le
    change phase hz (value P (t • (1:ComplexSTF))) =
      z^d • value P ((z*t) • (1:ComplexSTF))
    rw [h z hz _ ht'',map_smul,phase_one,smul_smul]
  have e := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ComplexSTF => p n (fun _ => 1)) he
  change phase hz (lineExpansion P n (fun _ => 1)) =
    z^d • lineExpansion P n (fun _ => z*(1:ℂ)) at e
  rwa [lineExpansion_value,lineExpansion_value,one_pow,one_smul,mul_one,smul_smul,
    mul_comm,← pow_add] at e

theorem hasShift_iff_equivariant (hp : OnDisc P r) (hr : 0 < r) :
    HasShift d P ↔ Equivariant P r d :=
  ⟨equivariant_of_shift hp,shift_of_equivariant hp hr⟩

theorem pair_equivariance {Q : PowerSeries STFAlg} {C L : ℝ}
    (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) :
    (Equivariant P r 0 ∧ Equivariant Q r 0) ↔
      (Equivariant (pairFwd P Q).1 (r/2) 0 ∧ Equivariant (pairFwd P Q).2 (r/2) 2) := by
  obtain ⟨hf,hi⟩ := holomorphic_pair h hr hb
  rw [← hasShift_iff_equivariant hf.moment.1 hr,← hasShift_iff_equivariant hf.moment.2 hr,
    ← hasShift_iff_equivariant hi.spin (half_pos hr),
    ← hasShift_iff_equivariant hi.ricci (half_pos hr)]
  exact pair_rank_preservation (by simpa [psJet] using h.M0) (by simpa [psJet] using h.J0)
    (by simpa [psJet] using h.M1)

end SeriesL1

namespace CanonicalJets
open Marked SeriesL1

/-- The image theorem at unit mass with both holomorphic systems,
the unit-circle action and the explicit Cauchy bound, all for the
same stationary realization and the same pair of radii. -/
theorem holomorphic_image (ψ : ListOfRank 0) (Ψ : ListOfRank 2) :
    RegularLists ψ Ψ ↔
    ∃ A : Representative, Centered A.orbit 1 ∧ spinList A.orbit 1 = ψ ∧
      ricciList A.orbit 1 = Ψ ∧
      ∃ C L : ℝ, 1 ≤ C ∧ 0 < L ∧
        (∀ n, ‖A.orbit.mass n‖ + ‖A.orbit.current n‖ ≤ C * L^n * n.factorial) ∧
        (∀ j, ‖ψ j‖ + ‖Ψ j‖ ≤ (1 + 100*C^2*L^2) * (32*C*L)^j * j.factorial) ∧
        let P := momentSeries A.orbit.mass
        let Q := momentSeries A.orbit.current
        let F := P^2 + Q^2
        let r := 1/(16*C*L)
        ForwardDisc P Q F r C L ∧ InverseDisc Q F (encode ψ) (encode Ψ) r C L ∧
        ReverseDisc P Q F (encode ψ) (encode Ψ) r ∧
        Equivariant P r 0 ∧ Equivariant Q r 0 ∧
        Equivariant (encode ψ) (r/2) 0 ∧ Equivariant (encode Ψ) (r/2) 2 := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl,rfl⟩ := (list_image one_ne_zero _ _).mpr h
    obtain ⟨hm,hj,hfm,hfj⟩ := A.orbit.bounds
    obtain ⟨C,L,hd⟩ := pair_bounds ((factClass_momentSeries_iff hm).mpr hfm)
      ((factClass_momentSeries_iff hj).mpr hfj) (by rw [mass_series,hA.jetM,map_one])
      (by rw [current_series,hA.jetJ]) (by rw [mass_series,hA.jet1])
    have hb (n : ℕ) : ‖A.orbit.mass n‖ + ‖A.orbit.current n‖ ≤ C * L^n * n.factorial := by
      simpa only [psJet_momentSeries,STFAlg.norm_single (hm n),STFAlg.norm_single (hj n)]
        using hd.bound n
    obtain ⟨hf,hi⟩ := hA.holomorphic hd.L_pos hb
    have hr : 0 < 1/(16*C*L) := by
      have := hd.one_le_C
      have := hd.L_pos
      positivity
    have hs := reverse_forward hd hr le_rfl
    have he := (encode_lists A.orbit 1).trans hA.null_data
    simp only [pairFwdMass,inv_one,one_smul,Prod.mk.injEq] at he
    rw [← he.1,← he.2] at hs
    have hg := pair_equivariance hd hr le_rfl
    rw [← he.1,← he.2] at hg
    have hp := equivariant_of_shift hi.spin (encoded_rank _)
    have hq := equivariant_of_shift hi.ricci (encoded_rank _)
    exact ⟨A,hA,rfl,rfl,C,L,hd.one_le_C,hd.L_pos,hb,hA.cauchy_bound hd.L_pos hb,
      hf,hi,hs,(hg.mpr ⟨hp,hq⟩).1,(hg.mpr ⟨hp,hq⟩).2,hp,hq⟩
  · rintro ⟨A,hA,rfl,rfl,-⟩
    exact regular_lists hA

end CanonicalJets

end StationaryEnds
