module

public import StationaryEnds.Completion.DirichletCancellation

/-!
# Global Hessian estimates for the Dirichlet potential

After subtracting the density at each point, the scale estimates give local
uniform convergence of the Hessian. Comparing two points at the scale of
their separation gives a Hölder bound independent of the boundary distance.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


section Difference

/-- A power bound on the change between scales gives a limit with the same
error bound, without any choice of a particular sequence of scales. -/
theorem scale_limit {g : ℝ → ℝ} {μ C : ℝ} (hμ : 0 < μ)
    (hg : ∀ a b, 0 < a → a ≤ b → |g b - g a| ≤ C * b ^ μ) :
    Tendsto g (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) g)) ∧
      ∀ b : ℝ, 0 < b → |g b - limUnder (𝓝[>] 0) g| ≤ C * b ^ μ := by
  have hp := (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).continuousWithinAt
    (s := Ioi 0)
  have h0 : Tendsto (fun b : ℝ => C * b ^ μ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hμ.ne'] using hp.tendsto.const_mul C
  have hc : Cauchy (map g (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩
    have hs := inter_mem self_mem_nhdsWithin (h0.eventually_lt_const hδ)
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hba
    · rw [dist_comm, Real.dist_eq]
      exact (hg a b ha.1 hab).trans_lt hb.2
    · rw [Real.dist_eq]
      exact (hg b a hb.1 hba).trans_lt ha.2
  have h := tendsto_nhds_limUnder (g := g) (f := 𝓝[>] 0) (cauchy_iff_exists_le_nhds.1 hc)
  refine ⟨h, fun b hb => le_of_tendsto ((tendsto_const_nhds.sub h).abs) ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with a ha ha' using hg a b ha (show a < b from ha').le

end Difference

/-- Real bounds for a Hölder right hand side on the open ball. -/
structure Source (μ M : ℝ) (f : R3 → ℝ) : Prop where
  pos : 0 < μ
  lt : μ < 1
  nonneg : 0 ≤ M
  sup : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M
  holder : HolderOn μ M (ball 0 1) f

variable {μ M : ℝ} {f : R3 → ℝ} {x : R3}

theorem source_of_cjNorm (hμ : 0 < μ) (hμ1 : μ < 1)
    (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) :
    Source μ (cjNorm μ 0 (ball 0 1) f).toReal f := by
  refine ⟨hμ, hμ1, ENNReal.toReal_nonneg, fun _ hy => ?_, ?_⟩
  · apply abs_le_of_supN_le hy ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_toReal hf]
    exact supN_le_c0N.trans c0N_le_cjNorm_zero
  · apply holder_of_holN_le ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_toReal hf]
    exact holN_le_c0N.trans c0N_le_cjNorm_zero

theorem Source.cont (hf : Source μ M f) : ContinuousOn f (ball 0 1) := by
  intro x hx
  have hd := ((continuous_id.dist (continuous_const (y := x))).rpow_const
    fun _ => Or.inr hf.pos.le).continuousWithinAt (x := x) (s := ball 0 1)
  have h := hd.tendsto.const_mul M
  simp only [id, dist_self, Real.zero_rpow hf.pos.ne', mul_zero] at h
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const hδ] with y hy hδy
  rw [Real.dist_eq]
  exact (hf.holder y hy x hx).trans_lt hδy

theorem Source.int (hf : Source μ M f) : IntegrableOn f (ball 0 1) :=
  (integrableOn_const (C := M) measure_ball_ne_top).mono'
    (hf.cont.aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => by
      rw [Real.norm_eq_abs]
      exact hf.sup y hy)

/-- The limiting directional Hessian after subtraction of the constant density. -/
noncomputable def residual (f : R3 → ℝ) (v x : R3) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => d2 v (potential (centered f x) ε) x)

/-- The full limit includes the constant-source Hessian. -/
noncomputable def hess (f : R3 → ℝ) (v x : R3) : ℝ :=
  residual f v x + f x * (-I0 * ‖v‖^2)

theorem Source.residual_error (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1)
    {ε : ℝ} (hε : 0 < ε) (v : R3) :
    |d2 v (potential (centered f x) ε) x - residual f v x| ≤ scaleError μ M v * ε ^ μ :=
  (scale_limit hf.pos (fun _ _ ha hab =>
    centered_scales hf.int hf.pos hf.lt hf.nonneg hf.holder hx ha hab v)).2 _ hε

theorem Source.d2_limit (hf : Source μ M f) (v : R3) :
    TendstoLocallyUniformlyOn (fun ε => d2 v (potential f ε))
      (hess f v) (𝓝[>] 0) (ball (0:R3) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ x hx
  have hd : 0 < δ / (2 * (M+1)) := by have := hf.nonneg; positivity
  obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (d2_one_limit v)
    _ hd x hx
  have hp := (Real.continuousAt_rpow_const 0 μ (Or.inr hf.pos.le)).continuousWithinAt
    (s := Ioi 0)
  have he : Tendsto (fun ε : ℝ => scaleError μ M v * ε ^ μ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hf.pos.ne'] using hp.tendsto.const_mul (scaleError μ M v)
  refine ⟨t ∩ ball (0:R3) 1, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he.eventually_lt_const (half_pos hδ), h] with ε hε he' h'
  rintro y ⟨hy, hy'⟩
  have hp' : 0 < ε := hε
  have hs := hf.residual_error hy' hp' v
  have ha := h' y hy
  rw [Real.dist_eq, abs_sub_comm] at ha
  rw [Real.dist_eq, abs_sub_comm, hess]
  have hyf : |f y| ≤ M + 1 := (hf.sup y hy').trans (le_add_of_nonneg_right zero_le_one)
  rw [d2_centered hf.int hp'.ne'] at hs
  let c := d2 v (potential (fun _ => 1) ε) y
  rw [show ∀ a b d : ℝ, a - (b + f y * d) = (a - f y * c - b) + f y * (c-d)
    from fun a b d => by ring]
  refine (abs_add_le _ _).trans_lt ?_
  refine lt_of_lt_of_eq (add_lt_add_of_lt_of_le (hs.trans_lt he')
    (show |f y * (c - (-I0 * ‖v‖ ^ 2))| ≤ δ / 2 from ?_)) (add_halves _)
  rw [abs_mul]
  exact (mul_le_mul hyf ha.le (abs_nonneg _) (by have := hf.nonneg; positivity)).trans_eq
    (by have := hf.nonneg; field_simp)

noncomputable def hessSup (μ : ℝ) : ℝ := 36 * J1 μ / μ + 16 * V1 + 9 * I0

noncomputable def hessHolder (μ : ℝ) : ℝ := 72 * J1 μ / μ + 432 * J2 μ + 10 * I0

theorem hessSup_nonneg (hμ : 0 < μ) : 0 ≤ hessSup μ := by
  unfold hessSup
  have := I0_pos; have := J1_nonneg μ; have := V1_nonneg
  positivity

theorem hessHolder_nonneg (hμ : 0 < μ) : 0 ≤ hessHolder μ := by
  unfold hessHolder
  have := I0_pos; have := J1_nonneg μ; have := J2_nonneg μ
  positivity

theorem Source.centered_at_one (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1) (v : R3) :
    |d2 v (potential (centered f x) 1) x| ≤ 16 * M * ‖v‖^2 * V1 := by
  rw [d2_potential (int_centered hf.int x) one_ne_zero, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_ne_top.lt_top ?_
  intro y hy
  have hs : |centered f x y| ≤ 2 * M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.sup _ hy) (hf.sup _ hx))
  have hk : |K2 v 1 x y| ≤ 8 * ‖v‖^2 := by
    have hq : (1:ℝ) ≤ qs 1 (x-y) := by simpa using sq_le_qs 1 (x-y)
    have h := abs_K2 one_ne_zero hx hy v
    apply h.trans
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_right (by norm_num)
      ((Real.rpow_le_rpow_of_nonpos zero_lt_one hq (by norm_num)).trans_eq (Real.one_rpow _))
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hs hk (abs_nonneg _) (by have := hf.nonneg; positivity)).trans_eq (by ring)

theorem Source.d2_bound (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (v : R3) :
    |d2 v (potential f ε) x| ≤ hessSup μ * M * ‖v‖^2 := by
  have hs := centered_scales hf.int hf.pos hf.lt hf.nonneg hf.holder hx hε he v
  rw [Real.one_rpow, mul_one, abs_sub_comm] at hs
  have hc := (abs_sub_le _ (d2 v (potential (centered f x) 1) x) 0).trans
    (add_le_add hs (by simpa using hf.centered_at_one hx v))
  rw [sub_zero, d2_centered hf.int hε.ne'] at hc
  have h0 := d2_one_abs hε hx v
  have hl : |f x * d2 v (potential (fun _ => 1) ε) x| ≤ M * (9 * I0 * ‖v‖^2) := by
    rw [abs_mul]
    exact mul_le_mul (hf.sup _ hx) h0 (abs_nonneg _) hf.nonneg
  have ha := abs_sub_le (d2 v (potential f ε) x) (f x * d2 v (potential (fun _ => 1) ε) x) 0
  simp only [sub_zero] at ha
  exact (ha.trans (add_le_add hc hl)).trans_eq (by unfold hessSup scaleError; ring)

theorem Source.hess_bound (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1) (v : R3) :
    |hess f v x| ≤ hessSup μ * M * ‖v‖^2 := by
  refine le_of_tendsto ((hf.d2_limit v).tendsto_at hx).abs ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε he using hf.d2_bound hx hε (show ε < 1 from he).le v

/-- The two remainders at scale d, the change of base point at scale d,
and the constant-source Hessian give a single Hölder estimate up to the sphere. -/
theorem Source.hess_holder (hf : Source μ M f) (v : R3) :
    HolderOn μ (hessHolder μ * M * ‖v‖^2) (ball 0 1) (hess f v) := by
  intro w hw x hx
  by_cases he : w = x
  · rw [he, dist_self, Real.zero_rpow hf.pos.ne', mul_zero, sub_self, abs_zero]
  let d := dist w x
  have hd : 0 < d := dist_pos.2 he
  have hw' := hf.residual_error hw hd v
  rw [abs_sub_comm] at hw'
  have hx' := hf.residual_error hx hd v
  have hs := centered_space_bound hf.int hf.pos.le hf.lt hf.nonneg hf.holder hx hw hd rfl v
  have h1 := d2_one_abs hd hw v
  have h2 : |-I0 * ‖v‖^2 - d2 v (potential (fun _ => 1) d) w| ≤ 10 * I0 * ‖v‖^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_neg, abs_of_pos I0_pos, abs_of_nonneg (sq_nonneg _)]
    linarith
  have h3 := mul_le_mul (hf.holder _ hw _ hx) h2 (abs_nonneg _)
    (mul_nonneg hf.nonneg (Real.rpow_nonneg dist_nonneg _))
  rw [← abs_mul] at h3
  have iden : hess f v w - hess f v x =
      ((residual f v w - d2 v (potential (centered f w) d) w) +
      (d2 v (potential (centered f x) d) w - d2 v (potential (centered f x) d) x)) +
      ((d2 v (potential (centered f x) d) x - residual f v x) +
      (f w - f x) * (-I0 * ‖v‖^2 - d2 v (potential (fun _ => 1) d) w)) := by
    simp only [hess, d2_centered hf.int hd.ne']
    ring
  rw [iden]
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hw' hs))
    ((abs_add_le _ _).trans (add_le_add hx' h3)))).trans_eq ?_
  unfold d hessHolder scaleError
  ring

end StationaryEnds.Completion.Green
