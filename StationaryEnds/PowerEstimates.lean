module

public import StationaryEnds.PowerFalloff

/-!
# Radial and angular estimates at spatial infinity

These estimates use any positive real power. The angular comparison
takes at most three chords outside the ball of half the given radius.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β a b C : ℝ}

theorem rate_tends (hβ : 0 < β) (C : ℝ) :
    Tendsto (fun t : ℝ => C / t ^ β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hβ)

theorem power_change {f d : ℝ → E} (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Icc a b, ‖d t‖ ≤ C / (t * t ^ β)) :
    ‖f b - f a‖ ≤ (C / β) / a ^ β := by
  have hC : 0 ≤ C := by
    simpa using (le_div_iff₀ (by positivity : 0 < a * a ^ β)).mp
      ((norm_nonneg _).trans (hb a (left_mem_Icc.mpr hab)))
  let B := fun t : ℝ => C / β * (a ^ (-β) - t ^ (-β))
  have dB (t : ℝ) (ht : a ≤ t) : HasDerivAt B (C / (t * t ^ β)) t := by
    have hp := ha.trans_le ht
    have h := ((hasDerivAt_id' t).rpow_const (p := -β) (Or.inl hp.ne')).const_sub (a ^ (-β))
    convert h.const_mul (C / β) using 1
    rw [Real.rpow_sub hp, Real.rpow_neg hp.le, Real.rpow_one]
    field_simp
  have he : ‖f b - f a‖ ≤ B b := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := a) (b := b)
      (f := fun t => f t - f a) (f' := d) (B := B) (B' := fun t => C / (t * t ^ β))
      (fun t ht => ((hd t ht).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt)
      (by simp [B]) (fun t ht => (dB t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (dB t ht.1).hasDerivWithinAt)
      (fun t ht => hb t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)
  unfold B at he
  rw [Real.rpow_neg ha.le] at he
  rw [div_eq_mul_inv (C / β)]
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
    (ha.trans_le hab).le _)) (div_nonneg hC hβ.le))

variable {f : E3 → E} {u v : E3}

theorem radius_unit (hu : ‖u‖ = 1) (ha : 0 ≤ a) : ‖a • u‖ = a := by
  rw [norm_smul, hu, Real.norm_of_nonneg ha, mul_one]

theorem ray_derivative {t : ℝ} (hd : DifferentiableAt ℝ f (t • u)) :
    HasDerivAt (fun r : ℝ => f (r • u)) (fderiv ℝ f (t • u) u) t := by
  exact hd.hasFDerivAt.comp_hasDerivAt t
    (show HasDerivAt (fun r : ℝ => r • u) u t by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const u)

theorem ray_bound {t : ℝ} (hu : ‖u‖ = 1) :
    ‖fderiv ℝ f (t • u) u‖ ≤ ‖fderiv ℝ f (t • u)‖ := by
  simpa only [hu, mul_one] using (fderiv ℝ f (t • u)).le_opNorm u

theorem variation (hu : ‖u‖ = 1) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (t • u) ∧ ‖fderiv ℝ f (t • u)‖ ≤ C) :
    ‖f (b • u) - f (a • u)‖ ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (ray_derivative (h t ht).1).hasDerivWithinAt)
    (fun t ht => (ray_bound hu).trans (h t (Ico_subset_Icc_self ht)).2)
    b (right_mem_Icc.mpr hab)

theorem radial (hβ : 0 < β) (hu : ‖u‖ = 1) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (t • u) ∧
      ‖fderiv ℝ f (t • u)‖ ≤ C / (t * t ^ β)) :
    ‖f (b • u) - f (a • u)‖ ≤ (C / β) / a ^ β :=
  power_change hβ ha hab (fun t ht => ray_derivative (h t ht).1)
    (fun t ht => (ray_bound hu).trans (h t ht).2)

theorem ray_tends (hu : ‖u‖ = 1) :
    Tendsto (fun t : ℝ => t • u) atTop ADM.infinity := by
  rw [ADM.infinity, tendsto_comap_iff]
  exact tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ h => (radius_unit hu h).symm)

theorem radial_limit {l : E} (hβ : 0 < β) (hu : ‖u‖ = 1) (ha : 0 < a)
    (h : ∀ t, a ≤ t → DifferentiableAt ℝ f (t • u) ∧
      ‖fderiv ℝ f (t • u)‖ ≤ C / (t * t ^ β))
    (hl : Tendsto f ADM.infinity (𝓝 l)) :
    ‖l - f (a • u)‖ ≤ (C / β) / a ^ β := by
  refine le_of_tendsto (((hl.comp (ray_tends hu)).sub_const (f (a • u))).norm) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact radial hβ hu ha hb fun t ht => h t ht.1

theorem chord_radius {s : ℝ} (hs : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : 0 ≤ ⟪u, v⟫) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s ≤ ‖(2 * s) • u + t • ((2 * s) • v - (2 * s) • u)‖ := by
  have ht' := sub_nonneg.mpr ht.2
  have hz : 0 ≤ t := ht.1
  have e : (2 * s) • u + t • ((2 * s) • v - (2 * s) • u) =
      (2 * s) • ((1-t) • u + t • v) := by module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have he : (1:ℝ)/2 ≤ ‖(1-t) • u + t • v‖ := by
    have he' : ((1:ℝ)/2)^2 ≤ ‖(1-t) • u + t • v‖^2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg ht',
        Real.norm_of_nonneg hz, real_inner_smul_left, real_inner_smul_right]
      nlinarith [sq_nonneg (t - 1/2), mul_nonneg ht' (mul_nonneg hz h)]
    exact le_of_sq_le_sq he' (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left he hs.le]

theorem chord {s : ℝ} (hs : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : 0 ≤ ⟪u, v⟫) (hC : 0 ≤ C)
    (hf : ∀ y : E3, s ≤ ‖y‖ → DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ C) :
    dist (f ((2 * s) • u)) (f ((2 * s) • v)) ≤ C * (4 * s) := by
  let x := (2 * s) • u
  let z := (2 * s) • v
  let p (t : ℝ) := x + t • (z - x)
  have hp (t : ℝ) : HasDerivAt p (z - x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z - x)).const_add x
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hf (p t) (chord_radius hs hu hv h ht)
  have he : ‖z - x‖ ≤ 4 * s := by
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖z‖ = 2 * s from radius_unit hv (by positivity),
        show ‖x‖ = 2 * s from radius_unit hu (by positivity)]
    linarith
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * (4 * s))
    (fun t ht' => ((ht t ht').1.hasFDerivAt.comp_hasDerivAt t (hp t)).hasDerivWithinAt)
    (fun t ht' => ((fderiv ℝ f (p t)).le_opNorm (z-x)).trans
      (mul_le_mul (ht t (Ico_subset_Icc_self ht')).2 he (norm_nonneg _) hC))
    1 (right_mem_Icc.mpr zero_le_one)
  rw [dist_comm, dist_eq_norm]
  simpa [p, x, z] using hb

def north : E3 := EuclideanSpace.single 0 1
def east : E3 := EuclideanSpace.single 1 1

theorem north_norm : ‖north‖ = 1 := by simp [north]
theorem east_norm : ‖east‖ = 1 := by simp [east]
theorem north_east : ⟪north, east⟫ = 0 := by simp [north, east, EuclideanSpace.inner_single_left]

theorem sphere {s : ℝ} (hs : 0 < s) (hu : ‖u‖ = 1) (hC : 0 ≤ C)
    (hf : ∀ y : E3, s ≤ ‖y‖ → DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ C) :
    dist (f ((2 * s) • u)) (f ((2 * s) • north)) ≤ 3 * (C * (4 * s)) := by
  rcases le_total 0 ⟪u, north⟫ with h | h
  · exact (chord hs hu north_norm h hC hf).trans (by linarith [mul_nonneg hC hs.le])
  have h' : ‖-north‖ = 1 := by rw [norm_neg, north_norm]
  have h₁ := chord hs hu h' (by simpa only [inner_neg_right, neg_nonneg] using h) hC hf
  have h₂ := chord hs h' east_norm (by rw [inner_neg_left, north_east, neg_zero]) hC hf
  have h₃ := chord hs east_norm north_norm (by rw [real_inner_comm, north_east]) hC hf
  refine (dist_triangle _ (f ((2*s) • -north)) _).trans ?_
  refine (add_le_add h₁ (dist_triangle _ (f ((2*s) • east)) _)).trans ?_
  linarith

theorem polar {x : E3} (hx : 0 < ‖x‖) : ∃ u : E3, ‖u‖ = 1 ∧ ‖x‖ • u = x := by
  exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne'],
    smul_inv_smul₀ hx.ne' _⟩

theorem power_compare (hβ : 0 < β) (hC : 0 ≤ C) {s : ℝ} (hs : 0 < s)
    (hf : ∀ y : E3, s ≤ ‖y‖ → DifferentiableAt ℝ f y ∧
      ‖fderiv ℝ f y‖ ≤ C / (‖y‖ * ‖y‖ ^ β)) {x : E3} (hx : 2 * s ≤ ‖x‖) :
    dist (f x) (f ((2 * s) • north)) ≤ (C / β + 12 * C) / s ^ β := by
  obtain ⟨u, hu, hux⟩ := polar ((by positivity : 0 < 2 * s).trans_le hx)
  have hv : ‖f (‖x‖ • u) - f ((2 * s) • u)‖ ≤ (C / β) / (2*s) ^ β := by
    refine radial hβ hu (by positivity) hx ?_
    intro t ht
    have he := radius_unit hu ((by positivity : 0 < 2 * s).le.trans ht.1)
    have h := hf (t • u) (by rw [he]; linarith [ht.1])
    rwa [he] at h
  rw [hux] at hv
  have hv₁ := hv.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ C/β) (by positivity)
    (Real.rpow_le_rpow hs.le (by linarith : s ≤ 2*s) hβ.le))
  have hw := sphere (f := f) hs hu (by positivity : 0 ≤ C / (s * s ^ β)) (fun y hy =>
    ⟨(hf y hy).1, (hf y hy).2.trans (div_le_div_of_nonneg_left hC (by positivity)
      (mul_le_mul hy (Real.rpow_le_rpow hs.le hy hβ.le) (by positivity) (norm_nonneg _)))⟩)
  refine (dist_triangle _ (f ((2*s) • u)) _).trans ?_
  rw [dist_eq_norm (f x)]
  exact (add_le_add hv₁ hw).trans (by field_simp; ring_nf; exact le_rfl)

theorem power_limit [CompleteSpace E] (hβ : 0 < β) (hC : 0 ≤ C)
    (hf : ∀ᶠ y in ADM.infinity, DifferentiableAt ℝ f y ∧
      ‖fderiv ℝ f y‖ ≤ C / (‖y‖ * ‖y‖ ^ β)) :
    ∃ l : E, Tendsto f ADM.infinity (𝓝 l) := by
  obtain ⟨R, hR, h⟩ := ADM.eventually_iff.mp hf
  have : ADM.infinity.NeBot := (ray_tends north_norm).neBot
  apply CompleteSpace.complete (f := Filter.map f ADM.infinity)
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
  intro ε hε
  obtain ⟨s, hs, he⟩ := ((eventually_gt_atTop R).and
    ((rate_tends hβ (C/β + 12*C)).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hd (x : E3) (hx : 2*s < ‖x‖) := power_compare hβ hC (hR.trans hs)
    (fun y hy => h y (hs.trans_le hy)) hx.le
  refine ⟨f '' {y : E3 | 2*s < ‖y‖}, image_mem_map (ADM.eventually_gt _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine (dist_triangle _ (f ((2*s) • north)) _).trans_lt ?_
  rw [dist_comm _ (f y)]
  exact (add_lt_add ((hd x hx).trans_lt he) ((hd y hy).trans_lt he)).trans_eq (add_halves _)

end

end StationaryEnds.Killing
