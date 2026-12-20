module

public import StationaryEnds.KillingTransport

/-!
# Asymptotic generators and time commutators of Killing fields

The limit of the full derivative is Lorentz-skew. A time derivative
of any Killing field has vanishing generator. Its own time derivative
therefore has both vanishing generator and vanishing translation, and the
terminal uniqueness result forces it to vanish on a full product tail.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Matrix

variable {g : Spacetime} {β : ℝ} {Y : Transform} {A : Columns}

theorem radius_include (x : E3) : eucR (spat (includeSpace x)) = ‖x‖ := by
  rw [← space_norm, space_include]

theorem rate_spatial (hβ : 0 < β) (K : ℝ) :
    Tendsto (fun x : E3 => K / ‖x‖ ^ β) ADM.infinity (𝓝 0) :=
  (rate_tends hβ K).comp tendsto_comap

theorem metric_entry_limit (pg : PowerFalloff β g) (i j : Fin 4) :
    Tendsto (fun x => g (includeSpace x) i j) ADM.infinity (𝓝 (eta4 i j)) := by
  obtain ⟨C, _, hc⟩ := pg.bounds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (rate_spatial pg.positive C)
  filter_upwards [tendsto_include.eventually hc] with x h
  rw [Real.norm_eq_abs, ← radius_include]
  exact h.1 i j

def Timelike (g : Spacetime) (Y : Transform) : Prop :=
  ∀ᶠ p in atEnd, Y p ⬝ᵥ (g p *ᵥ Y p) < 0

def Skew (A : Columns) : Prop :=
  ∀ i j, ∑ k, (eta4 k j * A i k + eta4 i k * A j k) = 0

theorem Skew.time (h : Skew A) : A 0 0 = 0 := by
  have e := h 0 0
  simp [eta4, blk4, Fin.sum_univ_four] at e
  linarith

theorem Skew.time_entry (h : Skew A) (j : Fin 3) : A j.succ 0 = A 0 j.succ := by
  have e := h 0 j.succ
  fin_cases j <;> simp [eta4, blk4, Fin.sum_univ_four] at e ⊢ <;> linarith

namespace Field

variable (h : Field g Y) (pg : PowerFalloff β g)

include h pg

theorem advective_limit (i j k : Fin 4) :
    Tendsto (fun x : E3 => Y (includeSpace x) k *
      pd k (fun p => g p i j) (includeSpace x)) ADM.infinity (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := pg.bounds
  obtain ⟨_, hK, hs⟩ := h.system pg
  obtain ⟨B, hB, hb⟩ := growth pg.positive hK hs
  refine squeeze_zero_norm' ?_ (rate_spatial pg.positive (B * C))
  filter_upwards [tendsto_include.eventually hc, hb, ADM.eventually_gt 0] with x h₁ h₂ hx
  have hY : ‖Y (includeSpace x)‖ ≤ B * ‖x‖ := by
    rw [← div_le_iff₀ hx]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h₂
  have hd := h₁.2.1 k i j
  rw [radius_include, Real.rpow_add hx, Real.rpow_one] at hd
  rw [norm_mul, Real.norm_eq_abs (pd _ _ _)]
  exact (mul_le_mul ((norm_le_pi_norm _ _).trans hY) hd (abs_nonneg _) (by positivity)).trans
    (le_of_eq (by field_simp))

theorem skew (hl : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 A)) : Skew A := by
  have : ADM.infinity.NeBot := (ray_tends north_norm).neBot
  intro i j
  have ha (r s : Fin 4) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl r) s
  have ht := tendsto_finsetSum Finset.univ fun k _ =>
    ((h.advective_limit pg i j k).add ((metric_entry_limit pg k j).mul (ha i k))).add
      ((metric_entry_limit pg i k).mul (ha j k))
  simp only [zero_add] at ht
  refine tendsto_nhds_unique ht ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_include.eventually h.smooth, tendsto_include.eventually h.kills]
    with x hd hk
  simp only [Function.comp_apply, column_eq (hd.differentiableAt (by simp))]
  exact (hk i j).symm

theorem time_derivative :
    Tendsto (columns (pd 0 Y) ∘ includeSpace) ADM.infinity (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := h.estimates pg
  obtain ⟨_, hK, hs⟩ := h.system pg
  obtain ⟨B, hB, hb⟩ := growth pg.positive hK hs
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun x : E3 => pd i (pd 0 Y) (includeSpace x)) ADM.infinity (𝓝 0)
  refine squeeze_zero_norm' ?_ (rate_spatial pg.positive (C * B))
  filter_upwards [tendsto_include.eventually h.smooth, tendsto_include.eventually hc,
    hb, ADM.eventually_gt 1] with x hd h₁ h₂ hx
  have hp : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [← columns_pd hd]
  have he := h₁ i
  rw [space_include] at he
  refine (norm_le_pi_norm _ _).trans (he.trans ?_)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC.le)
    (by positivity : 0 ≤ ‖x‖ * ‖x‖ ^ β)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) hx.le))

theorem second_time :
    ∀ᶠ p in atEnd, pd 0 (pd 0 Y) p = 0 := by
  have hb := h.time pg
  refine (hb.time pg).unique pg (hb.time_derivative pg) ?_
  exact tendsto_pi_nhds.mp (h.time_derivative pg) 0

end Field

theorem slope_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f d : ℝ → E} {l : E}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t) (hl : Tendsto d atTop (𝓝 l)) :
    Tendsto (fun t : ℝ => t⁻¹ • f t) atTop (𝓝 l) := by
  let F := fun t : ℝ => f t - t • l
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hd.and ((Metric.tendsto_nhds.mp hl) (ε/2) (half_pos hε)))
  let b := max 1 a
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hdt (t : ℝ) (ht : b ≤ t) : HasDerivAt F (d t - l) t := by
    simpa only [one_smul] using (ha t ((le_max_right _ _).trans ht)).1.fun_sub
      ((hasDerivAt_id' t).smul_const l)
  filter_upwards [eventually_ge_atTop b, (tendsto_const_nhds (x := ‖F b‖) |>.div_atTop
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).eventually
      (gt_mem_nhds (half_pos hε))] with t ht hs
  have hp := hb.trans_le ht
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (C := ε/2) (a := b) (b := t)
    (fun r hr => (hdt r hr.1).hasDerivWithinAt)
    (fun r hr => by
      rw [← dist_eq_norm]
      exact (ha r ((le_max_right _ _).trans hr.1)).2.le)
    t (right_mem_Icc.mpr ht)
  have he' := (norm_sub_norm_le (F t) (F b)).trans he
  change ‖F b‖ / t < ε / 2 at hs
  rw [div_lt_iff₀ hp] at hs
  rw [dist_eq_norm, show t⁻¹ • f t - l = t⁻¹ • F t from by
    simp only [F, smul_sub, inv_smul_smul₀ hp.ne'], norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ hp]
  nlinarith

def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

theorem include_axis (i : Fin 3) : includeSpace (axis i) = Pi.single i.succ 1 := by
  rw [axis, ← space_succ]
  simpa [Pi.single_apply] using split_event (Pi.single i.succ 1)

theorem Field.leading (h : Field g Y)
    (hl : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 A)) (i : Fin 3) :
    Tendsto (fun t : ℝ => t⁻¹ • Y (includeSpace (t • axis i))) atTop (𝓝 (A i.succ)) := by
  have hs : Tendsto (fun t : ℝ => includeSpace (t • axis i)) atTop atEnd :=
    tendsto_include.comp (ray_tends (axis_norm _))
  refine slope_limit ?_ ((tendsto_pi_nhds.mp hl i.succ).comp (ray_tends (axis_norm i)))
  filter_upwards [hs.eventually h.smooth] with t ht
  have he : HasDerivAt (fun r : ℝ => includeSpace (r • axis i)) (Pi.single i.succ 1) t := by
    simpa [include_axis] using (hasDerivAt_id' t).smul_const (includeSpace (axis i))
  exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t he

theorem Field.leading_nonpositive (h : Field g Y) (pg : PowerFalloff β g)
    (hl : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 A)) (ht : Timelike g Y)
    (i : Fin 3) : A i.succ ⬝ᵥ (eta4 *ᵥ A i.succ) ≤ 0 := by
  let p := fun t : ℝ => includeSpace (t • axis i)
  let z := fun t : ℝ => t⁻¹ • Y (p t)
  have hz : Tendsto z atTop (𝓝 (A i.succ)) := h.leading hl i
  have hg (j k : Fin 4) : Tendsto (fun t => g (p t) j k) atTop (𝓝 (eta4 j k)) :=
    (metric_entry_limit pg j k).comp (ray_tends (axis_norm i))
  have he (j : Fin 4) : Tendsto (fun t => (g (p t) *ᵥ z t) j)
      atTop (𝓝 ((eta4 *ᵥ A i.succ) j)) :=
    tendsto_finsetSum Finset.univ fun k _ => (hg j k).mul (tendsto_pi_nhds.mp hz k)
  have ht' : Tendsto (fun t => z t ⬝ᵥ (g (p t) *ᵥ z t)) atTop
      (𝓝 (A i.succ ⬝ᵥ (eta4 *ᵥ A i.succ))) :=
    tendsto_finsetSum Finset.univ fun j _ => (tendsto_pi_nhds.mp hz j).mul (he j)
  refine le_of_tendsto ht' ?_
  have hp : Tendsto p atTop atEnd := tendsto_include.comp (ray_tends (axis_norm i))
  filter_upwards [eventually_gt_atTop (0:ℝ), hp.eventually ht] with t h₁ h₂
  unfold z
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₂.le)

theorem eta_causal {v : Event} (hv : v 0 = 0) (ht : v ⬝ᵥ (eta4 *ᵥ v) ≤ 0) : v = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta4, blk4, hv] at ht
  ext i
  fin_cases i <;> simp [hv] <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem Field.no_rotation (h : Field g Y) (pg : PowerFalloff β g)
    (hc : ∀ᶠ p in atEnd, pd 0 Y p = 0) (ht : Timelike g Y) :
    Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 0) := by
  obtain ⟨A, hl⟩ := h.derivative pg
  have : ADM.infinity.NeBot := (ray_tends north_norm).neBot
  have hzero : A 0 = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp hl 0)
    (tendsto_const_nhds.congr' ((tendsto_include.eventually hc).mono fun _ h => h.symm))
  have ha : A = 0 := by
    funext i
    cases i using Fin.cases with
    | zero => exact hzero
    | succ i =>
      exact eta_causal ((h.skew pg hl).time_entry i |>.trans (congrFun hzero _))
        (h.leading_nonpositive pg hl ht i)
  rwa [ha] at hl

theorem columns_sub_const {p : Event} (h : DifferentiableAt ℝ Y p) (v : Event) :
    columns (fun q => Y q - v) p = columns Y p := by
  funext i
  unfold columns
  rw [pd_of_hasFDerivAt (h.hasFDerivAt.sub_const v)]
  rfl

theorem Field.sub_time (h : Field g Y) (pg : PowerFalloff β g) (c : ℝ) :
    Field g (fun p => Y p - c • vector) := by
  refine ⟨h.smooth.mono fun _ h => h.sub contDiffAt_const, ?_⟩
  filter_upwards [h.kills, h.smooth, pg.stationary] with p hk hs hg
  intro i j
  have hd := hs.differentiableAt (by simp)
  have he (a k : Fin 4) :
      pd a (fun z => (Y z - c • vector) k) p = pd a (fun z => Y z k) p := by
    rw [← column_eq (hd.sub_const _), columns_sub_const hd, column_eq hd]
  simp only [he]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sub_add_eq_add_sub,
    Finset.sum_sub_distrib]
  simp [vector, Pi.single_apply, hg]
  exact hk i j

theorem Field.pure_time (h : Field g Y) (pg : PowerFalloff β g) {c : ℝ}
    (hd : Tendsto (columns Y ∘ includeSpace) ADM.infinity (𝓝 0))
    (hy : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 (c • vector))) :
    ∀ᶠ p in atEnd, Y p = c • vector := by
  have h₁ : Tendsto (columns (fun p => Y p - c • vector) ∘ includeSpace)
      ADM.infinity (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [tendsto_include.eventually h.smooth] with x hx
    exact (columns_sub_const (hx.differentiableAt (by simp)) _).symm
  have h₂ := hy.sub_const (c • vector)
  rw [sub_self] at h₂
  exact ((h.sub_time pg c).unique pg h₁ h₂).mono fun _ h => sub_eq_zero.mp h

end

end StationaryEnds.Killing
