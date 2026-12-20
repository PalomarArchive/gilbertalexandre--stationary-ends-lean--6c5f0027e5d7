module

public import StationaryEnds.GermBanach

/-!
# Complex polydisc for the quotient germ algebra

Use the four independent variables `2z₁, 2z₂, 2z₃, 4∑zᵢ²`. The resulting
power series is absolutely summable on the closed unit polydisc. Restricting
it to the quadratic graph gives the holomorphic extension at the radius in
Lemma 5. Uniqueness on a real neighbourhood gives independence of the array.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.GermQuotient.ComplexSeries

open Set Filter Topology Metric XSpace
open scoped ContDiff ENNReal

abbrev Z := Fin 3 → ℂ
abbrev W := Fin 4 → ℂ

variable {p : ℕ} {f g : XSpace p}

def radius : ℝ := 1 / (2 * √3)

lemma radius_pos : 0 < radius := by unfold radius; positivity

lemma radius_sq : radius^2 = 1/12 := by
  unfold radius
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

lemma radius_lt : radius < 1/2 := by nlinarith [radius_sq]

def quadratic (z : Z) := ∑ i, z i ^ 2
def embed (z : Z) : W := ![2*z 0, 2*z 1, 2*z 2, 4*quadratic z]

def monomial (z : Z) (m : QIdx) : ℂ := (∏ i, z i ^ m.1 i) * quadratic z ^ m.2

def value (f : XSpace p) (z : Z) : ℂ := ∑' m, (coeff f m : ℂ) * monomial z m

lemma norm_quadratic_le (z : Z) : ‖quadratic z‖ ≤ 3 * ‖z‖^2 := by
  calc
    _ ≤ ∑ _i : Fin 3, ‖z‖^2 := (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
    _ = _ := by simp

lemma norm_embed_le (z : Z) : ‖embed z‖ ≤ max (2 * ‖z‖) (12 * ‖z‖^2) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have h (j : Fin 3) : ‖2 * z j‖ ≤ 2 * ‖z‖ := by
    rw [norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num)
  intro i
  fin_cases i
  · exact (h 0).trans (le_max_left _ _)
  · exact (h 1).trans (le_max_left _ _)
  · exact (h 2).trans (le_max_left _ _)
  change ‖4 * quadratic z‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  exact le_max_of_le_right (by linarith [norm_quadratic_le z])

lemma embed_closed {z : Z} (hz : z ∈ closedBall 0 radius) : ‖embed z‖ ≤ 1 := by
  rw [mem_closedBall,dist_zero_right] at hz
  exact (norm_embed_le z).trans (max_le (by linarith [radius_lt])
    (by linarith [pow_le_pow_left₀ (norm_nonneg _) hz 2,radius_sq]))

lemma embed_open {z : Z} (hz : z ∈ ball 0 radius) : ‖embed z‖ < 1 := by
  rw [mem_ball,dist_zero_right] at hz
  exact (norm_embed_le z).trans_lt (max_lt (by linarith [radius_lt])
    (by nlinarith [radius_sq,norm_nonneg z]))

lemma analytic_embed (z : Z) : AnalyticAt ℂ embed z := by
  have h (j : Fin 3) : AnalyticAt ℂ (fun z : Z => z j) z :=
    (ContinuousLinearMap.proj j : Z →L[ℂ] ℂ).analyticAt _
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i
  · exact analyticAt_const.mul (h 0)
  · exact analyticAt_const.mul (h 1)
  · exact analyticAt_const.mul (h 2)
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => (h i).pow 2)

def letters (m : QIdx) : Fin (gdeg m) → Fin 4 :=
  Fin.append (m := m.1 0 + m.1 1 + m.1 2)
    (Fin.append (m := m.1 0 + m.1 1)
      (Fin.append (m := m.1 0) (fun _ => 0) (fun _ => 1)) (fun _ => 2))
    (fun _ => 3)

def word (m : QIdx) : W [×gdeg m]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (gdeg m)) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (letters m i))

lemma prod_append {a b : ℕ} (z : W) (u : Fin a → Fin 4) (v : Fin b → Fin 4) :
    ∏ i, z (Fin.append u v i) = (∏ i, z (u i)) * ∏ j, z (v j) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

lemma word_apply (m : QIdx) (z : W) :
    word m (fun _ => z) = z 0 ^ m.1 0 * z 1 ^ m.1 1 * z 2 ^ m.1 2 * z 3 ^ m.2 := by
  change ∏ i, z (letters m i) = _
  unfold letters gdeg
  rw [prod_append,prod_append,prod_append]
  simp

lemma norm_word_le (m : QIdx) : ‖word m‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro z
  rw [one_mul]
  change ‖∏ i, z i (letters m i)‖ ≤ _
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (z i) _

def scaled (f : XSpace p) (m : QIdx) : ℂ := (coeff f m : ℂ) / 2 ^ qDeg m

lemma norm_scaled (f : XSpace p) (m : QIdx) :
    ‖scaled f m‖ ≤ |coeff f m| * idxWeight p m := by
  have h := inv_two_pow_le_idxWeight p m
  rw [div_pow,one_pow] at h
  rw [scaled,norm_div,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_ofNat,
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma scaled_word (f : XSpace p) (m : QIdx) (z : Z) :
    scaled f m * word m (fun _ => embed z) = (coeff f m : ℂ) * monomial z m := by
  rw [word_apply,scaled,monomial,Fin.prod_univ_three]
  change _ * ((2*z 0) ^ m.1 0 * (2*z 1) ^ m.1 1 * (2*z 2) ^ m.1 2 *
    (4*quadratic z) ^ m.2) = _
  rw [qDeg,pow_add,pow_add,pow_add,pow_mul]
  simp only [mul_pow]
  norm_num
  field_simp

def coefficient (f : XSpace p) (n : ℕ) (m : QIdx) : W [×n]→L[ℂ] ℂ :=
  if h : gdeg m = n then h ▸ (scaled f m • word m) else 0

def expansion (f : XSpace p) : FormalMultilinearSeries ℂ W ℂ :=
  fun n => ∑ m ∈ gradeSet n, coefficient f n m

def extension (f : XSpace p) (w : W) : ℂ := ∑' m, scaled f m * word m (fun _ => w)

lemma norm_term (f : XSpace p) (m : QIdx) {w : W} (hw : ‖w‖ ≤ 1) :
    ‖scaled f m * word m (fun _ => w)‖ ≤ |coeff f m| * idxWeight p m := by
  rw [norm_mul]
  have h : ‖word m (fun _ => w)‖ ≤ 1 := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hw)).trans (norm_word_le _)
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (norm_scaled f m)

lemma le_radius (f : XSpace p) : 1 ≤ (expansion f).radius := by
  rw [← ENNReal.coe_one]
  refine FormalMultilinearSeries.le_radius_of_bound _ ‖f‖ fun n => ?_
  simp only [NNReal.coe_one,one_pow,mul_one,expansion]
  rw [norm_eq_tsum]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((summable_coeff f).sum_le_tsum
    (gradeSet n) fun m _ => mul_nonneg (abs_nonneg _) (idxWeight_pos p m).le))
  refine Finset.sum_le_sum fun m hm => ?_
  rw [mem_gradeSet] at hm
  subst n
  rw [coefficient,dite_eq_left rfl,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_word_le m)).trans (norm_scaled f m)

lemma hasSum_expansion (f : XSpace p) {w : W} (hw : ‖w‖ ≤ 1) :
    HasSum (fun n => expansion f n (fun _ => w)) (extension f w) := by
  let F : QIdx → ℂ := fun m => scaled f m * word m (fun _ => w)
  have hf : Summable F := Summable.of_norm_bounded (summable_coeff f) (fun m => norm_term f m hw)
  have h : HasSum (F ∘ Equiv.sigmaFiberEquiv gdeg) (extension f w) :=
    (Equiv.hasSum_iff _).mpr hf.hasSum
  refine h.sigma fun n => ?_
  have hfin : HasSum ({m : QIdx | gdeg m = n}.indicator F)
      (∑ m ∈ gradeSet n, {m : QIdx | gdeg m = n}.indicator F m) :=
    hasSum_sum_of_ne_finset_zero (fun m hm => Set.indicator_of_notMem
      (show gdeg m ≠ n from mt mem_gradeSet.mpr hm) F)
  convert! (hasSum_subtype_iff_indicator.mpr hfin) using 1
  simp only [expansion,sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Set.indicator_of_mem (mem_gradeSet.mp hm)]
  rw [mem_gradeSet] at hm
  subst n
  rw [coefficient,dite_eq_left rfl]
  rfl

lemma hasSeries (f : XSpace p) :
    HasFPowerSeriesOnBall (extension f) (expansion f) 0 1 where
  r_le := le_radius f
  r_pos := one_pos
  hasSum := fun {w} hw => by
    rw [zero_add]
    rw [mem_eball,edist_zero_right,eNorm_eq_nnNorm,ENNReal.coe_lt_one_iff] at hw
    exact hasSum_expansion f ((show ‖w‖ < 1 from hw).le)

lemma value_eq (f : XSpace p) : value f = extension f ∘ embed := by
  funext z
  simp only [Function.comp_apply,extension,value,scaled_word]

lemma normal_bound (f : XSpace p) (m : QIdx) {z : Z} (hz : z ∈ closedBall 0 radius) :
    ‖(coeff f m : ℂ) * monomial z m‖ ≤ |coeff f m| * idxWeight p m := by
  rw [← scaled_word]
  exact norm_term f m (embed_closed hz)

/-- Each representation has a summable majorant even on the closed polydisc. -/
theorem normal (f : XSpace p) :
    TendstoUniformlyOn
      (fun s z => ∑ m ∈ s, (coeff f m : ℂ) * monomial z m)
      (value f) atTop (closedBall 0 radius) :=
  tendstoUniformlyOn_tsum (summable_coeff f) (fun m _ hz => normal_bound f m hz)

lemma bound (f : XSpace p) {z : Z} (hz : z ∈ closedBall 0 radius) :
    ‖value f z‖ ≤ ‖f‖ := by
  have hs : Summable (fun m => (coeff f m : ℂ) * monomial z m) :=
    Summable.of_norm_bounded (summable_coeff f) (fun m => normal_bound f m hz)
  exact (hs.hasSum.norm_le_of_bounded (summable_coeff f).hasSum
    (fun m => normal_bound f m hz)).trans_eq (norm_eq_tsum f).symm

theorem holomorphic (f : XSpace p) : AnalyticOnNhd ℂ (value f) (ball 0 radius) := by
  rw [value_eq]
  intro z hz
  apply AnalyticAt.comp _ (analytic_embed z)
  apply (hasSeries f).analyticAt_of_mem
  rw [mem_eball,edist_zero_right,eNorm_eq_nnNorm,ENNReal.coe_lt_one_iff]
  exact embed_open hz

def realSlice (x : Point) : Z := fun i => (x i : ℂ)

lemma real_value (f : XSpace p) (x : Point) :
    value f (realSlice x) = (evalX f x : ℂ) := by
  rw [value,evalX,Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  simp [monomial,quadratic,mono,realSlice,radS_eq_sum]

lemma tendsto_axis :
    Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa using hx

lemma analytic_update (z : Z) (i : Fin 3) (t : ℂ) :
    AnalyticAt ℂ (fun q => Function.update z i q) t := by
  rw [analyticAt_pi_iff]
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact analyticAt_id
  simp only [Function.update_of_ne h]
  exact analyticAt_const

lemma complex_identity {r : ℝ} (hr : 0 < r) {F G : Z → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball 0 r)) (hG : AnalyticOnNhd ℂ G (ball 0 r))
    (he : F ∘ realSlice =ᶠ[𝓝 0] G ∘ realSlice) : EqOn F G (ball 0 r) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp he
  have hi (S : Finset (Fin 3)) : ∀ z ∈ ball (0:Z) r,
      (∀ i ∉ S, ∃ t : ℝ, |t| < δ ∧ z i = (t : ℂ)) → F z = G z := by
    induction S using Finset.induction with
    | empty =>
      intro z _ h
      choose x hδ' hx using fun i => h i (Finset.notMem_empty _)
      have hx₀ : x ∈ ball (0:Point) δ := by
        rw [mem_ball,dist_zero_right,pi_norm_lt_iff hδ]
        exact hδ'
      rw [show z = realSlice x from funext hx]
      exact hs hx₀
    | @insert i S _ ih =>
      intro z hz h
      rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr] at hz
      let L : ℂ → Z := fun q => Function.update z i q
      have hm {q : ℂ} (hq : q ∈ ball (0:ℂ) r) : L q ∈ ball (0:Z) r := by
        rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr]
        intro j
        by_cases hj : j = i
        · simpa only [L,hj,Function.update_self] using mem_ball_zero_iff.mp hq
        simpa only [L,Function.update_of_ne hj] using hz j
      have h₁ : AnalyticOnNhd ℂ (F ∘ L) (ball 0 r) :=
        fun q hq => (hF _ (hm hq)).comp (analytic_update z i q)
      have h₂ : AnalyticOnNhd ℂ (G ∘ L) (ball 0 r) :=
        fun q hq => (hG _ (hm hq)).comp (analytic_update z i q)
      have ht : ∃ᶠ q in 𝓝[≠] (0:ℂ), (F ∘ L) q = (G ∘ L) q := by
        apply tendsto_axis.frequently
        apply Filter.Eventually.frequently
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        filter_upwards [ball_mem_nhds (0:ℝ) (lt_min hr hδ)] with q hq
        rw [mem_ball,dist_zero_right,Real.norm_eq_abs,lt_min_iff] at hq
        apply ih _ (hm (by simpa using hq.1))
        intro j hj
        by_cases hij : j = i
        · exact ⟨q,hq.2,by simp [hij,L]⟩
        simp only [L,Function.update_of_ne hij]
        exact h j (by simp [hij,hj])
      have h' := h₁.eqOn_of_preconnected_of_frequently_eq h₂
        (convex_ball (0:ℂ) r).isPreconnected (mem_ball_self hr) ht
        (show z i ∈ ball (0:ℂ) r by simpa using hz i)
      simpa [L] using h'
  exact fun z hz => hi Finset.univ z hz (by simp)

lemma continuous_value (f : XSpace p) : ContinuousOn (value f) (closedBall 0 radius) := by
  unfold value
  refine continuousOn_tsum ?_ (summable_coeff f) (fun m _ hz => normal_bound f m hz)
  intro m
  unfold monomial quadratic
  fun_prop

lemma value_identity {F : Z → ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 radius))
    (hc : ContinuousOn F (closedBall 0 radius))
    (he : ∀ᶠ x in 𝓝 0, (evalX f x : ℂ) = F (realSlice x)) :
    EqOn (value f) F (closedBall 0 radius) := by
  have h : EqOn (value f) F (ball 0 radius) :=
    complex_identity radius_pos (holomorphic f) hF (he.mono fun x hx => (real_value f x).trans hx)
  exact h.of_subset_closure (continuous_value f) hc ball_subset_closedBall
    (closure_ball 0 radius_pos.ne').symm.subset

lemma equal_of_proj (h : proj p f = proj p g) : EqOn (value f) (value g) (closedBall 0 radius) := by
  refine value_identity (holomorphic g) (continuous_value g) ?_
  filter_upwards [proj_eq.mp h] with x hx
  rw [real_value,hx]

lemma norm_le_proj (f : XSpace p) {z : Z} (hz : z ∈ closedBall 0 radius) :
    ‖value f z‖ ≤ ‖proj p f‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g,hg,hb⟩ := near_repr (proj p f) hε
  rw [equal_of_proj hg.symm hz]
  exact (bound g hz).trans hb.le

/-- Every quotient germ has a unique holomorphic extension on the open
polydisc. All representatives converge uniformly on the closed polydisc,
where the bound uses the quotient norm. -/
theorem polydisc (a : X p) :
    ∃ F : Z → ℂ, AnalyticOnNhd ℂ F (ball 0 radius) ∧
      ContinuousOn F (closedBall 0 radius) ∧
      (∀ z ∈ closedBall 0 radius, ‖F z‖ ≤ ‖a‖) ∧
      (∀ᶠ x in 𝓝 0, F (realSlice x) = (GermQuotient.value a x : ℂ)) ∧
      (∀ f : XSpace p, proj p f = a → TendstoUniformlyOn
        (fun s z => ∑ m ∈ s, (coeff f m : ℂ) * monomial z m) F atTop (closedBall 0 radius)) ∧
      ∀ G : Z → ℂ, AnalyticOnNhd ℂ G (ball 0 radius) →
        (∀ᶠ x in 𝓝 0, G (realSlice x) = (GermQuotient.value a x : ℂ)) →
        EqOn F G (ball 0 radius) := by
  obtain ⟨f,rfl⟩ := proj_surj p a
  have h : ∀ᶠ x in 𝓝 0, value f (realSlice x) = (GermQuotient.value (proj p f) x : ℂ) := by
    filter_upwards [isOpen_openCube.mem_nhds zero_mem_openCube] with x hx
    rw [real_value,value_proj (inBox_of_mem_openCube hx)]
  refine ⟨value f,holomorphic f,continuous_value f,fun _ hz => norm_le_proj f hz,h,?_,?_⟩
  · intro g hg
    exact (normal g).congr_right (equal_of_proj hg)
  intro G hG he
  exact complex_identity radius_pos (holomorphic f) hG
    ((h.and he).mono fun _ hx => hx.1.trans hx.2.symm)

end StationaryEnds.GermQuotient.ComplexSeries
