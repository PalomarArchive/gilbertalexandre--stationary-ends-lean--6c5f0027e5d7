module

public import StationaryEnds.NullHolomorphicPair

/-!
# Cauchy estimates along the scalar unit line

Restrict the graded power series to complex multiples of the unit.
Its actual derivatives recover the real tensor coefficients isometrically.
Absolute convergence at the boundary supplies the needed continuity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF Metric
open scoped ENNReal NNReal

variable {P : PowerSeries STFAlg} {r : ℝ}

/-- Restriction of the holomorphic series to the complex unit line. -/
def line (P : PowerSeries STFAlg) (z : ℂ) := value P (z • (1 : ComplexSTF))

lemma line_term (P : PowerSeries STFAlg) (z : ℂ) (n : ℕ) :
    includeReal (coeff n P) * (z • (1 : ComplexSTF)) ^ n =
      z^n • includeReal (coeff n P) := by
  rw [smul_pow,one_pow,mul_smul_comm,mul_one]

lemma line_value (P : PowerSeries STFAlg) (z : ℂ) :
    line P z = ∑' n, z^n • includeReal (coeff n P) :=
  tsum_congr (line_term P z)

lemma OnDisc.coeff_sum (h : OnDisc P r) (hr : 0 < r) :
    Summable fun n => ‖coeff n P‖ * r^n := by
  have hs := h.2 ((r : ℂ) • (1 : ComplexSTF)) (by
    rw [norm_smul,Complex.norm_real,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos hr])
  refine hs.congr fun n => ?_
  rw [line_term,norm_smul,include_norm,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_comm]

def lineExpansion (P : PowerSeries STFAlg) : FormalMultilinearSeries ℂ ℂ ComplexSTF :=
  fun n => (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).smulRight
    (includeReal (coeff n P))

lemma lineExpansion_norm (P : PowerSeries STFAlg) (n : ℕ) :
    ‖lineExpansion P n‖ = ‖coeff n P‖ := by
  rw [lineExpansion,ContinuousMultilinearMap.norm_smulRight,include_norm,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin,one_mul]

lemma lineExpansion_value (P : PowerSeries STFAlg) (z : ℂ) (n : ℕ) :
    lineExpansion P n (fun _ => z) = z^n • includeReal (coeff n P) := by
  simp [lineExpansion,ContinuousMultilinearMap.mkPiAlgebraFin_apply]

lemma OnDisc.power (h : OnDisc P r) (hr : 0 < r) :
    HasFPowerSeriesOnBall (line P) (lineExpansion P) 0 (ENNReal.ofReal r) := by
  have hb : ENNReal.ofReal r ≤ (lineExpansion P).radius := by
    rw [ENNReal.ofReal]
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa only [Real.coe_toNNReal _ hr.le,lineExpansion_norm] using h.coeff_sum hr
  have he : line P = (lineExpansion P).sum := by
    funext z
    rw [line_value]
    exact tsum_congr fun n => (lineExpansion_value _ _ _).symm
  rw [he]
  exact ((lineExpansion P).hasFPowerSeriesOnBall
    ((ENNReal.ofReal_pos.mpr hr).trans_le hb)).mono (ENNReal.ofReal_pos.mpr hr) hb

lemma OnDisc.line_derivative (h : OnDisc P r) (hr : 0 < r) (j : ℕ) :
    iteratedDeriv j (line P) 0 = includeReal (psJet P j) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    (h.power hr).iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin j => (1:ℂ))]
  simp only [lineExpansion_value,one_pow,one_smul,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,psJet,map_nsmul,Nat.cast_smul_eq_nsmul]

lemma OnDisc.line_continuous (h : OnDisc P r) (hr : 0 < r) :
    ContinuousOn (line P) (closedBall (0:ℂ) r) := by
  rw [show line P = fun z => ∑' n, z^n • includeReal (coeff n P) from funext (line_value P)]
  refine continuousOn_tsum (f := fun n z => z^n • includeReal (coeff n P))
    (fun n => (continuous_id.pow n |>.smul continuous_const).continuousOn)
    (h.coeff_sum hr) ?_
  intro n z hz
  have hz' : ‖z‖ ≤ r := by simpa using hz
  rw [norm_smul,norm_pow,include_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' n) (norm_nonneg _)

lemma OnDisc.line_regular (h : OnDisc P r) (hr : 0 < r) :
    DiffContOnCl ℂ (line P) (ball 0 r) := by
  refine ⟨?_,(h.line_continuous hr).mono closure_ball_subset_closedBall⟩
  have he := (h.power hr).analyticOnNhd
  rw [Metric.eball_ofReal] at he
  exact he.differentiableOn

theorem OnDisc.cauchy (h : OnDisc P r) (hr : 0 < r) {M : ℝ}
    (hb : ∀ x : ComplexSTF, ‖x‖ ≤ r → ‖value P x‖ ≤ M) (j : ℕ) :
    ‖psJet P j‖ ≤ j.factorial * M / r^j := by
  rw [← include_norm,← h.line_derivative hr]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (h.line_regular hr) (fun z hz => hb _ ?_)
  rw [norm_smul,norm_one,mul_one]
  exact (show ‖z‖ = r by simpa using hz).le

end SeriesL1

namespace CanonicalJets
open SeriesL1 Marked

/-- Cauchy's estimate on the full half-radius disc yields the stated
factorial bound for the actual canonical covariant derivatives. -/
theorem Centered.cauchy_bound {P : Orbit} (h : Centered P 1) {C L : ℝ} (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖spinList P 1 j‖ + ‖ricciList P 1 j‖ ≤
      (1 + 100*C^2*L^2) * (32*C*L)^j * j.factorial := by
  have hi := (h.holomorphic hL hb).2
  have hC : 1 ≤ C := by simpa only [abs_one,div_one] using (h.moment_majorant hL hb).one_le_C
  have hr : 0 < 1/(16*C*L)/2 := by
    have : 0 < C := by linarith
    positivity
  have hφ := hi.spin.cauchy hr (fun x hx => (hi.bound x hx).1.le) j
  have hR := hi.ricci.cauchy hr (fun x hx => (hi.bound x hx).2) j
  rw [norm_encoded (spinList P 1) (fun _ => stfProj_mem _)] at hφ
  rw [norm_encoded (ricciList P 1) (fun _ => stfProj_mem _)] at hR
  refine (add_le_add hφ hR).trans_eq ?_
  have hp : (1/(16*C*L)/2)⁻¹ = 32*C*L := by rw [inv_div,div_eq_mul_inv,one_div,inv_inv]; ring
  rw [← add_div,div_eq_mul_inv,← inv_pow,hp]
  ring

end CanonicalJets

end StationaryEnds
