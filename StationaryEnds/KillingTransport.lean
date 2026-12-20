module

public import StationaryEnds.KillingGrowth
public import StationaryEnds.KillingHessian

/-!
# The coordinate Killing equation as a transport system

Control of the connection and its first derivatives suffices both for
the radial system on the slice and for uniqueness along the time lines.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

abbrev Columns := Fin 4 → Event

def columns (Y : Transform) (p : Event) : Columns := fun i => pd i Y p

def jet (Y : Transform) (p : Event) := (Y p, columns Y p)

structure Field (g : Spacetime) (Y : Transform) : Prop where
  smooth : ∀ᶠ p in atEnd, ContDiffAt ℝ ∞ Y p
  kills : ∀ᶠ p in atEnd, KillingAt g Y p

variable {β C : ℝ} {g : Spacetime} {Y : Transform} {p : Event}

theorem column_eq (h : DifferentiableAt ℝ Y p) (i k : Fin 4) :
    columns Y p i k = pd i (fun q => Y q k) p := pd_vec_component h i k

theorem columns_smooth (h : ContDiffAt ℝ ∞ Y p) : ContDiffAt ℝ ∞ (columns Y) p :=
  contDiffAt_pi.mpr fun i => contDiffAt_pd' h (by simp) i

theorem columns_pd (h : ContDiffAt ℝ ∞ Y p) (i j : Fin 4) :
    pd i (columns Y) p j = pd i (pd j Y) p := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Event) j
  have he : HasFDerivAt (pd j Y) (L.comp (fderiv ℝ (columns Y) p)) p :=
    L.hasFDerivAt.comp p ((columns_smooth h).differentiableAt (by simp)).hasFDerivAt
  rw [pd_of_hasFDerivAt he]
  rfl

theorem columns_second (h : ContDiffAt ℝ ∞ Y p) (i j k : Fin 4) :
    pd i (columns Y) p j k = pd i (pd j (fun q => Y q k)) p := by
  have e : (fun q => pd j Y q k) =ᶠ[𝓝 p] pd j (fun q => Y q k) :=
    ((h.of_le (m := 2) (by simp)).eventually (by simp)).mono fun _ hq => pd_vec_component
      (hq.differentiableAt (by norm_num)) _ _
  rw [columns_pd h, pd_vec_component ((contDiffAt_pd' h (m := ∞) (by simp) j).differentiableAt
    (by simp)), pd_congr e]

theorem direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Event → E) (p v : Event) :
    fderiv ℝ f p v = ∑ i, v i • pd i f p := by
  have hv : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [pd, map_sum, map_smul]

theorem include_bound (v : E3) : ‖includeSpace v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => rw [include_zero, norm_zero]; exact norm_nonneg _
  | succ k =>
    change ‖slice (WithLp.ofLp v) k.succ‖ ≤ ‖v‖
    simpa [slice] using PiLp.norm_apply_le v k

theorem derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Event → E} {x : E3} (hd : DifferentiableAt ℝ f (includeSpace x))
    (hC : 0 ≤ C) (h : ∀ i, ‖pd i f (includeSpace x)‖ ≤ C) :
    ‖fderiv ℝ (f ∘ includeSpace) x‖ ≤ 4 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [(hd.hasFDerivAt.comp x includeSpace.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    direction]
  calc
    _ ≤ ∑ i, ‖includeSpace v i • pd i f (includeSpace x)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖v‖ * C := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm _ _).trans (include_bound _)) (h i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem matrix_entry (M : Columns) (i j : Fin 4) :
    |M i j| ≤ ‖M‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

theorem second_bound (hC : 0 < C) {r : ℝ} (hr : 0 < r)
    (hg : MetricC3 g (fun z => (g z)⁻¹) p) (hY : ContDiffAt ℝ ∞ Y p)
    (hK : ∀ᶠ q in 𝓝 p, KillingAt g Y q)
    (hc : ∀ i j k, |christoffel g (fun z => (g z)⁻¹) i j k p| ≤ C / r ^ (1+β))
    (hd : ∀ i j k l, |pd i (christoffel g (fun z => (g z)⁻¹) j k l) p| ≤ C / r ^ (2+β))
    (i : Fin 4) :
    ‖pd i (columns Y) p‖ ≤ 12 * C * (‖columns Y p‖ + ‖Y p‖ / r) / (r * r ^ β) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have d := hY.differentiableAt (by simp)
  have hm (a b c s t : Fin 4) :
      |christoffel g (fun z => (g z)⁻¹) a b c p * pd s (fun q => Y q t) p| ≤
        C / r ^ (1+β) * ‖columns Y p‖ := by
    rw [abs_mul, ← column_eq d]
    exact mul_le_mul (hc _ _ _) (matrix_entry _ _ _) (abs_nonneg _) (by positivity)
  have hn (l : Fin 4) :
      |Y p l * pd l (christoffel g (fun z => (g z)⁻¹) k i j) p| ≤ ‖Y p‖ * (C / r ^ (2+β)) := by
    rw [abs_mul, ← Real.norm_eq_abs (Y p l)]
    exact mul_le_mul (norm_le_pi_norm _ _) (hd _ _ _ _) (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs, columns_second hY,
    killing_hessian hg (hY.of_le (by simp)) hK]
  let S := 3 * (C / r ^ (1+β) * ‖columns Y p‖) + ‖Y p‖ * (C / r ^ (2+β))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin 4, S) (Finset.sum_le_sum fun l _ => ?_) ?_
  · refine (abs_sub _ _).trans (add_le_add ?_ (hn l))
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans (add_le_add (hm l i j l k) (hm k l j i l)))
      (hm k i l j l)).trans ?_
    linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, S, Real.rpow_add hr, Real.rpow_one, Real.rpow_two]
    field_simp
    nlinarith [mul_nonneg hC.le (norm_nonneg (Y p))]

namespace Field

variable (h : Field g Y) (pwr : PowerFalloff β g)

include h pwr

theorem time : Field g (pd 0 Y) := by
  refine ⟨h.smooth.mono (fun _ hy => contDiffAt_pd' hy (by simp) 0), ?_⟩
  filter_upwards [pwr.smooth, h.smooth, local_tail h.kills, local_tail pwr.stationary]
    with p hg hY hK ht
  exact killing_pd hg (hY.of_le (by simp)) hK 0 ht

theorem estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atEnd, ∀ i,
      ‖pd i (columns Y) p‖ ≤ C * (‖columns Y p‖ + ‖Y p‖ / ‖space p‖) /
        (‖space p‖ * ‖space p‖ ^ β) := by
  obtain ⟨C, hC, hc⟩ := pwr.bounds
  refine ⟨12 * C, by positivity, ?_⟩
  filter_upwards [pwr.smooth, h.smooth, local_tail h.kills, hc,
    atEnd_space.eventually (ADM.eventually_gt 0)] with p hg hY hK hd hp
  rw [space_norm] at hp ⊢
  exact second_bound hC hp hg hY hK hd.2.2.1 hd.2.2.2

theorem system :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in ADM.infinity,
      System β C (Y ∘ includeSpace) (columns Y ∘ includeSpace) x := by
  obtain ⟨C, hC, hc⟩ := h.estimates pwr
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [tendsto_include.eventually hc, tendsto_include.eventually h.smooth,
    ADM.eventually_gt 0] with x h₁ h₂ hx
  have hd := h₂.differentiableAt (by simp)
  have hd' := (columns_smooth h₂).differentiableAt (by simp)
  refine ⟨hd.comp x includeSpace.differentiableAt, hd'.comp x includeSpace.differentiableAt,
    derivative_bound hd (norm_nonneg _) (fun i => norm_le_pi_norm (columns Y (includeSpace x)) i), ?_⟩
  rw [space_include] at h₁
  refine (derivative_bound hd' (by positivity) h₁).trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  ring

theorem jet_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in atEnd, DifferentiableAt ℝ (jet Y) p ∧
      ‖pd 0 (jet Y) p‖ ≤ L * ‖jet Y p‖ := by
  obtain ⟨C, hC, hc⟩ := h.estimates pwr
  refine ⟨max 1 (2*C), by positivity, ?_⟩
  filter_upwards [h.smooth, hc, atEnd_space.eventually (ADM.eventually_gt 1)]
    with p hy he hr
  have hd := hy.differentiableAt (by simp)
  have hd' := (columns_smooth hy).differentiableAt (by simp)
  have hprod := hd.hasFDerivAt.prodMk hd'.hasFDerivAt
  refine ⟨hprod.differentiableAt, ?_⟩
  unfold jet
  rw [pd_of_hasFDerivAt hprod, ContinuousLinearMap.prod_apply, Prod.norm_def]
  change max ‖columns Y p 0‖ ‖pd 0 (columns Y) p‖ ≤ max 1 (2*C) * ‖jet Y p‖
  have hY : ‖Y p‖ ≤ ‖jet Y p‖ := le_max_left _ _
  have hA : ‖columns Y p‖ ≤ ‖jet Y p‖ := le_max_right _ _
  refine max_le ?_ ?_
  · exact ((norm_le_pi_norm _ _).trans hA).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  have hp : 1 ≤ ‖space p‖ * ‖space p‖ ^ β :=
    one_le_mul_of_one_le_of_one_le hr.le (Real.one_le_rpow hr.le pwr.positive.le)
  have hv := (div_le_self (norm_nonneg (Y p)) hr.le).trans hY
  refine (he 0).trans ((div_le_self (by positivity) hp).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (2*C)) (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hA hv) hC.le]

theorem time_unique (h0 : ∀ᶠ x in ADM.infinity, jet Y (includeSpace x) = 0) :
    ∀ᶠ p in atEnd, Y p = 0 := by
  obtain ⟨L, _, hL⟩ := h.jet_bound pwr
  obtain ⟨R, _, hb⟩ := eventually_tail.mp hL
  filter_upwards [atEnd_space.eventually h0, atEnd_space.eventually (ADM.eventually_gt R)]
    with q hx hq
  let f := fun t : ℝ => includeSpace (space q) + t • (q 0 • vector)
  have hf (t : ℝ) : HasDerivAt f (q 0 • vector) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (q 0 • vector)).const_add
      (includeSpace (space q))
  have hm (t : ℝ) := hb (f t) (by
    change R < eucR (spat (f t))
    rw [← space_norm]
    simpa only [f, map_add, space_include, map_smul, space_zero, smul_zero, add_zero] using hq)
  have hd (t : ℝ) : HasDerivAt (jet Y ∘ f) (q 0 • pd 0 (jet Y) (f t)) t := by
    convert (hm t).1.hasFDerivAt.comp_hasDerivAt t (hf t) using 1
    rw [map_smul]
    rfl
  have hh := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := ‖q 0‖ * L)
    (a := 0) (b := 1) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [f, hx])
    (fun t _ => by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm t).2 (norm_nonneg _))
    1 (right_mem_Icc.mpr zero_le_one)
  have hv : jet Y q = 0 := by simpa [f, split_event] using hh
  exact congrArg Prod.fst hv

theorem derivative :
    ∃ A : Columns, Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 A) := by
  obtain ⟨_, hC, hs⟩ := h.system pwr
  exact derivative_limit pwr.positive hC hs

theorem translation (hd : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 0)) :
    ∃ v : Event, Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 v) := by
  obtain ⟨_, hC, hs⟩ := h.system pwr
  exact value_limit pwr.positive hC hs hd

theorem unique (hd : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 0))
    (hy : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 0)) :
    ∀ᶠ p in atEnd, Y p = 0 := by
  obtain ⟨_, hC, hs⟩ := h.system pwr
  refine h.time_unique pwr ?_
  filter_upwards [terminal_zero pwr.positive hC hs hd hy] with x hx
  exact Prod.ext hx.1 hx.2

end Field

end

end StationaryEnds.Killing
