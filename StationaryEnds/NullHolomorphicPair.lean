module

public import StationaryEnds.NullHolomorphicInverse

/-!
# The canonical pair on a complex Banach ball

The formal parameter and its inverse converge on the stated radii.
Their values solve the actual holomorphic null map there. This includes
absolute convergence and bounds on the closed balls.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF

variable {r C L : ℝ} {P Q F : PowerSeries STFAlg}

/-- Evaluation of a real graded series on the complex algebra. -/
def value (P : PowerSeries STFAlg) (x : ComplexSTF) :=
  ∑' n, includeReal (coeff n P) * x^n

/-- Absolute convergence even at the boundary, with holomorphy inside. -/
def OnDisc (P : PowerSeries STFAlg) (r : ℝ) : Prop :=
  AnalyticOnNhd ℂ (value P) (Metric.ball 0 r) ∧
    ∀ x : ComplexSTF, ‖x‖ ≤ r → Summable fun n => ‖includeReal (coeff n P) * x^n‖

def diff (P : PowerSeries STFAlg) := derivative (R := STFAlg) P
def parameter (F : PowerSeries STFAlg) := integPS (F^2)
def reverted (F : PowerSeries STFAlg) := cinv (parameter F)

/-- The parameter `s` and the forward data `F`, `F'`, `F''`, `√F` and `1/F`. -/
structure ForwardDisc (P Q F : PowerSeries STFAlg) (r C L : ℝ) : Prop where
  square : F = P^2 + Q^2
  moment : OnDisc P r ∧ OnDisc Q r
  function : OnDisc F r ∧ OnDisc (diff F) r ∧ OnDisc (diff (diff F)) r
  auxiliary : OnDisc (sqrtPS F) r ∧ OnDisc (invPS F) r ∧ OnDisc (parameter F) r
  branch : value (sqrtPS F) 0 = 1 ∧ value (parameter F) 0 = 0
  laws : ∀ x : ComplexSTF, ‖x‖ ≤ r →
    value F x = (value P x)^2 + (value Q x)^2 ∧
    (value (sqrtPS F) x)^2 = value F x ∧ value F x * value (invPS F) x = 1
  bounds : ∀ x : ComplexSTF, ‖x‖ ≤ r →
    ‖value P x - 1‖ + ‖value Q x‖ ≤ 1/15 ∧ ‖value F x - 1‖ ≤ 31/225 ∧
    ‖(value F x)^2 - 1‖ < 1/3 ∧ ‖value (diff F) x‖ ≤ 3*C*L ∧
    ‖value (diff (diff F)) x‖ ≤ 8*C^2*L^2 ∧ ‖value (invPS F) x‖ ≤ 225/194
  derivatives : ∀ x : ComplexSTF, ‖x‖ < r →
    HasFDerivAt (value F) (ContinuousLinearMap.mul ℂ _ (value (diff F) x)) x ∧
    HasFDerivAt (value (diff F)) (ContinuousLinearMap.mul ℂ _ (value (diff (diff F)) x)) x ∧
    HasFDerivAt (value (parameter F)) (ContinuousLinearMap.mul ℂ _ (value F x ^ 2)) x

/-- On the half-ball the inverse stays inside the original ball, is
unique there, and gives the holomorphic null tensors. -/
structure InverseDisc (Q F φ R : PowerSeries STFAlg) (r C L : ℝ) : Prop where
  inverse : OnDisc (reverted F) (r/2)
  spin : OnDisc φ (r/2)
  ricci : OnDisc R (r/2)
  bound : ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
    ‖value φ x‖ < 1 ∧ ‖value R x‖ ≤ 100*C^2*L^2
  laws : ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
    let w := value (reverted F) x
    ‖w‖ ≤ 3*r/4 ∧ value (parameter F) w = x ∧
    (∀ y, ‖y‖ ≤ r → value (parameter F) y = x → y = w) ∧
    value (sqrtPS F) w * value φ x = value Q w ∧
    value F w ^ 6 * value R x = 2 * value (diff F) w ^ 2 -
      value F w * value (diff (diff F)) w

lemma value_realize (u : SeriesL1 STFAlg r) : value (coeffPS u) = realize u := by
  funext x
  simp only [value,coeff_coeffPS,realize,term]

lemma of_weight (hr : 0 < r) (u : SeriesL1 STFAlg r) : OnDisc (coeffPS u) r := by
  refine ⟨by rw [value_realize]; exact analytic hr u,fun x hx => ?_⟩
  simp only [coeff_coeffPS]
  exact term_abs hr u hx

lemma parameter_eq (hr : 0 < r) (u : SeriesL1 STFAlg r) :
    parameter (coeffPS u) = coeffPS (integS (u^2)) := by
  unfold parameter
  rw [← map_pow]
  exact (eq_integPS (derivative_coeffPS_integS hr.ne' _)
    (by rw [coeff_coeffPS,cf_integS_zero])).symm

namespace JetMajorants

variable (H : JetMajorants P Q r C L)

lemma root_eq : sqrtPS (coeffPS H.F) = coeffPS (sqrtOnePlus (H.F - 1)) := by
  rw [coeffPS_sqrtOnePlus (H.normF.trans_lt (by norm_num))
    (by rw [cf_sub,H.unit,cf_one]; simp),add_sub_cancel]

lemma inverse_eq : invPS (coeffPS H.F) = coeffPS (ninv (H.F - 1)) :=
  (coeffPS_ninv (H.normF.trans_lt (by norm_num)) H.unit).symm

lemma formal_D : diff (coeffPS H.F) = coeffPS H.D := H.derivative₁.symm
lemma formal_D₂ : diff (coeffPS H.D) = coeffPS H.D₂ := H.derivative₂.symm

lemma mass_rep (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) :
    ∃ U : SeriesL1 STFAlg r, coeffPS U = P ∧ ‖U-1‖ + ‖H.J‖ ≤ 1/15 := by
  have hw := (norm_idS (B := STFAlg) hr.le).trans hb
  have hl := lifted_data h r
  have hs := summable_egf hl hw
  have hP := (evaluates (P := P) hr fun k => (hs k).1).1
  have hQ := (evaluates (P := Q) hr fun k => (hs k).2).1
  have hJ : H.J = evaluateJets r (psJet Q) 0 :=
    coeffPS_injective hr.ne' (H.current.trans hQ.symm)
  rw [hJ]
  exact ⟨_,hP,(null_majorants hl hw).1⟩

lemma value_at (hr : 0 < r) {x : ComplexSTF} (hx : ‖x‖ ≤ r) (u : SeriesL1 STFAlg r) :
    value (coeffPS u) x = realization hr hx u := congrFun (value_realize u) x

lemma value_bound (hr : 0 < r) {x : ComplexSTF} (hx : ‖x‖ ≤ r) (u : SeriesL1 STFAlg r) :
    ‖realization hr hx u‖ ≤ ‖u‖ := norm_realize hr u hx

lemma square_unit : H.F * ninv (H.F - 1) = 1 := by
  have he := one_add_mul_ninv (H.normF.trans_lt (by norm_num))
  rwa [add_sub_cancel] at he

lemma root_square : sqrtOnePlus (H.F - 1)^2 = H.F := by
  rw [sq,sqrtOnePlus_mul_self (H.normF.trans_lt (by norm_num)),add_sub_cancel]

theorem forward (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) : ForwardDisc P Q (coeffPS H.F) r C L := by
  obtain ⟨U,hU,hu⟩ := H.mass_rep h hr hb
  have hF : H.F = U^2 + H.J^2 := by
    apply coeffPS_injective hr.ne'
    rw [H.square,map_add,map_pow,map_pow,hU,H.current]
  refine ⟨H.square,⟨by rw [← hU]; exact of_weight hr _,by rw [← H.current]; exact of_weight hr _⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [H.formal_D,H.formal_D₂]
    exact ⟨of_weight hr _,of_weight hr _,of_weight hr _⟩
  · rw [H.root_eq,H.inverse_eq,parameter_eq hr]
    exact ⟨of_weight hr _,of_weight hr _,of_weight hr _⟩
  · rw [H.root_eq,parameter_eq hr,value_realize,value_realize,realize_zero,realize_zero,
      cf_integS_zero,map_zero,cf_sqrtOnePlus_zero (H.normF.trans_lt (by norm_num))
        (by rw [cf_sub,H.unit,cf_one]; simp),map_one]
    exact ⟨rfl,rfl⟩
  · intro x hx
    simp only [← hU,← H.current,H.root_eq,H.inverse_eq,value_at hr hx]
    rw [← map_pow,← map_pow,← map_add,← map_pow,H.root_square,← map_mul,H.square_unit,map_one,
      ← hF]
    exact ⟨rfl,rfl,rfl⟩
  · intro x hx
    simp only [← hU,← H.current,H.formal_D,H.formal_D₂,H.inverse_eq,value_at hr hx]
    have hs (v : SeriesL1 STFAlg r) : ‖realization hr hx v - 1‖ ≤ ‖v-1‖ := by
      simpa only [map_sub,map_one] using value_bound hr hx (v-1)
    rw [← map_pow]
    exact ⟨(add_le_add (hs U) (value_bound hr hx H.J)).trans hu,
      (hs H.F).trans H.normF,(hs (H.F^2)).trans_lt H.normSq,
      (value_bound hr hx H.D).trans H.normD,(value_bound hr hx H.D₂).trans H.normD₂,
      (value_bound hr hx _).trans (inverse_bound H.normF)⟩
  · intro x hx
    simp only [H.formal_D,H.formal_D₂,parameter_eq hr,value_realize]
    refine ⟨realization_derivative hr H.derivative₁ hx,
      realization_derivative hr H.derivative₂ hx,?_⟩
    have ht : realize H.F x ^ 2 = realize (H.F^2) x := (map_pow (realization hr hx.le) _ _).symm
    rw [ht]
    exact primitive_derivative hr _ hx

lemma current_identity : sqrtOnePlus (H.F-1) * H.currentNumerator = H.J := by
  rw [currentNumerator,mul_left_comm,
    sqrtOnePlus_mul_invSqrtOnePlus (H.normF.trans (by norm_num)),mul_one]

lemma curvature_identity : H.F^6 * H.curvatureNumerator = 2 * H.D^2 - H.F * H.D₂ := by
  rw [curvatureNumerator,mul_left_comm,← mul_pow,H.square_unit,one_pow,mul_one]

lemma current_strict : ‖H.currentNumerator‖ < 1 := by
  refine (norm_mul_le _ _).trans_lt ?_
  have hi := inverse_bound ((norm_sqrtOnePlus_sub_one_le
    (H.normF.trans (by norm_num))).trans H.normF)
  exact (mul_le_mul H.normJ hi (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/15)).trans_lt (by norm_num)

theorem inverse (hr : 0 < r) :
    InverseDisc Q (coeffPS H.F) (pairFwd P Q).1 (pairFwd P Q).2 r C L := by
  have hρ : 0 < r/2 := half_pos hr
  obtain ⟨W,hw,hw₀,hwc,hi⟩ := inverse_closed_ball hr
    (show cf (H.F^2) 0 = 1 by rw [cf_pow_zero,H.unit,one_pow]) H.normSq.le
  rw [map_pow] at hwc
  have he : reverted (coeffPS H.F) = coeffPS W := hwc.symm
  have hφ : (pairFwd P Q).1 = coeffPS (compS H.currentNumerator W) := by
    rw [coeffPS_compS hr _ hw hw₀,H.current_series,hwc,H.square]
    rfl
  have hR : (pairFwd P Q).2 = coeffPS (compS H.curvatureNumerator W) := by
    rw [coeffPS_compS hr _ hw hw₀,H.curvature_series,hwc,H.square]
    rfl
  refine ⟨by rw [he]; exact of_weight hρ _,by rw [hφ]; exact of_weight hρ _,
    by rw [hR]; exact of_weight hρ _,?_,?_⟩
  · intro x hx
    rw [hφ,hR,value_realize,value_realize]
    exact ⟨((norm_realize hρ _ hx).trans (norm_compS_le hr _ hw)).trans_lt H.current_strict,
      ((norm_realize hρ _ hx).trans (norm_compS_le hr _ hw)).trans H.norm_curvature⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hi x hx
    have hy := (norm_realize hρ W hx).trans hw
    simp only [he,hφ,hR,parameter_eq hr,H.formal_D,H.formal_D₂,H.root_eq,value_realize]
    refine ⟨h₁,h₂,h₃,?_,?_⟩
    · simp only [← H.current,value_realize]
      rw [realize_comp hr hρ _ hw hx,← realize_mul hr hy,
        H.current_identity]
    · rw [realize_comp hr hρ _ hw hx]
      have ht := congrArg (realization hr hy) H.curvature_identity
      simp only [map_mul,map_sub,map_pow,map_ofNat] at ht
      exact ht

end JetMajorants

theorem holomorphic_pair (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) :
    ForwardDisc P Q (P^2 + Q^2) r C L ∧
      InverseDisc Q (P^2 + Q^2) (pairFwd P Q).1 (pairFwd P Q).2 r C L := by
  obtain ⟨H⟩ := jet_majorants h hr hb
  exact H.square ▸ And.intro (H.forward h hr hb) (H.inverse hr)

end SeriesL1

namespace CanonicalJets
open SeriesL1 Marked

/-- The explicit half-radius inverse and actual holomorphic null map
on the complex graded algebra, for the canonical spin and curvature jets. -/
theorem Centered.holomorphic {P : Orbit} (h : Centered P 1) {C L : ℝ} (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) :
    let M := momentSeries P.mass
    let J := momentSeries P.current
    let F := M^2 + J^2
    ForwardDisc M J F (1/(16*C*L)) C L ∧
    InverseDisc J F (encode (spinList P 1)) (encode (ricciList P 1)) (1/(16*C*L)) C L := by
  have hd : NullMomentData (psJet (momentSeries P.mass)) (psJet (momentSeries P.current)) C L := by
    simpa only [abs_one,div_one,inv_one,one_smul] using h.moment_majorant hL hb
  have hC := hd.one_le_C
  have hr : 0 < 1/(16*C*L) := by
    have : 0 < C := by linarith
    positivity
  have he := (encode_lists P 1).trans h.null_data
  simp only [pairFwdMass,inv_one,one_smul,Prod.mk.injEq] at he
  rw [he.1,he.2]
  exact holomorphic_pair hd hr le_rfl

end CanonicalJets

end StationaryEnds
