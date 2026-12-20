module

public import StationaryEnds.RiemannianAppendix.AnnularPacking

/-!
# A volume-ratio limit with a cut locus

Work with the actual metric balls and volume measure. The input normal
maps are allowed to omit a null set and satisfy the radial Riccati system
only outside the compact core. Contracting a thick annulus yields the
monotone excess ratio directly. No polar integral formula for the volume
of balls is assumed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable {o : X} {r₀ : ℝ}

/-- Normal maps measured from the sphere at radius `r₀`. Each point outside
the cut locus is moved on its incoming ray by a factor `l` in the shifted
radial parameter. -/
def EndNormals (μ : Measure X) (o : X) (r₀ : ℝ) : Prop :=
  ∀ l ∈ Ioo (0:ℝ) 1, Nonempty (NormalContraction μ (closedBall o r₀)ᶜ o l r₀)

def excessRatio (μ : Measure X) (o : X) (r₀ R : ℝ) : ℝ :=
  μ.real (ball o R \ closedBall o r₀) / (R-r₀)^3

namespace EndNormals

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
variable (h : EndNormals μ o r₀)
include h

omit [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem annulus_contract {R S : ℝ} (hR : r₀ < R) (hS : R < S) :
    ENNReal.ofReal (((R-r₀)/(S-r₀))^3) * μ (ball o S \ closedBall o r₀) ≤
      μ (ball o R \ closedBall o r₀) := by
  let l := (R-r₀)/(S-r₀)
  have hS' := sub_pos.mpr (hR.trans hS)
  have hl : 0 < l := div_pos (sub_pos.mpr hR) hS'
  have hl' : l < 1 := (div_lt_one hS').mpr (by linarith)
  obtain ⟨C⟩ := h l ⟨hl,hl'⟩
  have hs : ball o S \ closedBall o r₀ ⊆ (closedBall o r₀)ᶜ := fun _ hx => hx.2
  refine (C.shrink_spec hl hl'.le hs (measurableSet_ball.diff measurableSet_closedBall)).2.trans
    (measure_mono ?_)
  rintro _ ⟨y,⟨⟨hy,hy'⟩,hc⟩,rfl⟩
  have hrad := C.radial y ⟨hy',hc⟩
  have hr : r₀ < dist y o := lt_of_not_ge (fun he => hy' (mem_closedBall.mpr he))
  have he : l * (S-r₀) = R-r₀ := div_mul_cancel₀ _ hS'.ne'
  refine ⟨mem_ball.mpr ?_, fun h' => ?_⟩
  · linarith [mul_lt_mul_of_pos_left (mem_ball.mp hy) hl]
  · linarith [mem_closedBall.mp h', mul_lt_mul_of_pos_left hr hl]

theorem ratio_antitone : AntitoneOn (excessRatio μ o r₀) (Ioi r₀) := by
  intro R hR S hS hRS
  rcases hRS.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h₁ := sub_pos.mpr (show r₀ < R from hR)
  have h₂ := sub_pos.mpr (show r₀ < S from hS)
  have hh := ENNReal.toReal_mono
    (show μ (ball o R \ closedBall o r₀) ≠ ⊤ from
      (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)
    (h.annulus_contract hR hlt)
  rw [ENNReal.toReal_ofReal_mul _ _ (by positivity), div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hh
  unfold excessRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity), measureReal_def, measureReal_def,
    mul_comm (μ _).toReal]
  exact hh

theorem limit :
    ∃ v, 0 ≤ v ∧ Tendsto (fun S => μ.real (ball o S) / S ^ 3) atTop (𝓝 v) ∧
      (∀ R, r₀ < R → v ≤ excessRatio μ o r₀ R) := by
  obtain ⟨v,hv,hlim,hlower⟩ := exists_tendsto_of_antitoneOn h.ratio_antitone
    (fun _ hR => div_nonneg measureReal_nonneg (pow_nonneg (sub_nonneg.mpr hR.le) _))
  refine ⟨v,hv,?_,hlower⟩
  have h₁ : Tendsto (fun R : ℝ => μ.real (closedBall o r₀) / R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h₂ : Tendsto (fun R : ℝ => (1 - r₀ / R) ^ 3) atTop (𝓝 1) := by
    have ht : Tendsto (fun R : ℝ => r₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).pow 3
  have h₃ := h₁.add (hlim.mul h₂)
  rw [zero_add,mul_one] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop r₀,eventually_gt_atTop 0] with R hR hR'
  have hs := sub_pos.mpr hR
  simp only [excessRatio]
  rw [measureReal_sdiff (closedBall_subset_ball hR) measurableSet_closedBall
    measure_ball_lt_top.ne]
  field_simp
  ring

/-- If cubic growth fails, volumes in every fixed multiple of a
rescaled ball tend to zero, including along the decade scales. -/
theorem collapse_of_not_positive
    (hneg : ¬∃ v, 0 < v ∧ Tendsto (fun S => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun k : ℕ => μ.real (ball o (M * 10 ^ k)) / (10 ^ k) ^ 3) atTop (𝓝 0) := by
  obtain ⟨v,hv,ht,_⟩ := h.limit
  have h0 : v = 0 := le_antisymm (le_of_not_gt fun hv' => hneg ⟨v,hv',ht⟩) hv
  rw [h0] at ht
  have hR : Tendsto (fun k : ℕ => M * 10 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).const_mul_atTop hM
  have hh := (ht.comp hR).const_mul (M ^ 3)
  rw [mul_zero] at hh
  exact hh.congr (fun k => by simp only [Function.comp_apply]; field_simp)

omit h [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
/-- Once a positive limit has been obtained, convert the plain limit
to two-sided bounds for the volume of every sufficiently large ball. -/
theorem cubic_estimates {v : ℝ} (hv : 0 < v)
    (ht : Tendsto (fun S => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    ∀ᶠ S : ℝ in atTop, v / 2 * S ^ 3 ≤ μ.real (ball o S) ∧ μ.real (ball o S) ≤ 2 * v * S ^ 3 := by
  filter_upwards [eventually_gt_atTop 0,ht.eventually (Ioo_mem_nhds
    (by linarith : v / 2 < v) (by linarith : v < 2 * v))] with S hS hh
  exact ⟨(le_div_iff₀ (by positivity : 0 < S ^ 3)).mp hh.1.le,
    (div_le_iff₀ (by positivity : 0 < S ^ 3)).mp hh.2.le⟩


end EndNormals

end StationaryEnds.RiemannianAppendix
