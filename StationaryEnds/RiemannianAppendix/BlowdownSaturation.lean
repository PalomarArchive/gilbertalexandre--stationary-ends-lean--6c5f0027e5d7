module

public import StationaryEnds.RiemannianAppendix.AnnularAssembly
public import StationaryEnds.RiemannianAppendix.ExteriorVolume

/-!
# Local saturation of the radial Jacobians in Proposition 17(a)

For an offset normal contraction, the excess of volume over the Euclidean
factor on any measurable patch is bounded by the excess on the full
annulus. That excess vanishes at cubic scale when the volume ratio has a
limit. Thus local limits of the radial Jacobian ratios on positive-volume
patches must equal their Euclidean value, even in the presence of a cut
locus. No distributional Laplacian is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {o : X} {r₀ v : ℝ}

/-- Use the distance to the exceptional ball as radial parameter. -/
def window (o : X) (r₀ T : ℝ) := ball o (r₀ + T) \ closedBall o r₀

omit [ProperSpace X] in
lemma measurableSet_window (T : ℝ) : MeasurableSet (window o r₀ T) :=
  measurableSet_ball.diff measurableSet_closedBall

omit [BorelSpace X] in
lemma window_finite (T : ℝ) : μ (window o r₀ T) ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne

theorem window_limit
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (r₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun S : ℝ => μ.real (window o r₀ (a*S)) / S ^ 3) atTop (𝓝 (v * a ^ 3)) := by
  have hS : Tendsto (fun S : ℝ => r₀ + a * S) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop ha)
  have h₁ : Tendsto (fun S : ℝ => r₀ / S + a) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := r₀)).div_atTop (tendsto_id (α := ℝ))).add_const a
  have h₂ : Tendsto (fun S : ℝ => μ.real (closedBall o r₀) / S ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h := ((hvol.comp hS).mul (h₁.pow 3)).sub h₂
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hS.eventually (eventually_gt_atTop 0)] with S h0 hpos
  have hs : r₀ < r₀ + a * S := lt_add_of_pos_right _ (by positivity)
  simp only [Function.comp_apply, window]
  rw [measureReal_sdiff (closedBall_subset_ball hs) measurableSet_closedBall measure_ball_lt_top.ne]
  change 0 < r₀ + a * S at hpos
  field_simp

variable {l T : ℝ}

omit [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma shrink_subset (hl : 0 < l) (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    {K : Set X} (hK : K ⊆ window o r₀ T) :
    C.shrink K ⊆ window o r₀ (l*T) := by
  rintro _ ⟨y, ⟨hy,hc⟩,rfl⟩
  have hy' := hK hy
  have hrad := C.radial y ⟨hy'.2,hc⟩
  have hu := mem_ball.mp hy'.1
  have hlow : r₀ < dist y o := lt_of_not_ge fun h => hy'.2 (mem_closedBall.mpr h)
  refine ⟨mem_ball.mpr ?_, fun h => ?_⟩
  · linarith [mul_lt_mul_of_pos_left hu hl]
  · linarith [mem_closedBall.mp h, mul_lt_mul_of_pos_left hlow hl]

omit [BorelSpace X] in
lemma shrink_lower (hl : 0 < l) (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    {K : Set X} (hK : K ⊆ window o r₀ T) (hm : MeasurableSet K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ y ∈ K \ C.cut, c ≤ l * C.J y l / C.J y 1) :
    c * μ.real K ≤ μ.real (C.shrink K) := by
  have hd : K \ C.cut ⊆ (closedBall o r₀)ᶜ \ C.cut :=
    fun y hy => ⟨(hK hy.1).2,hy.2⟩
  have hh := setLIntegral_mono' (μ := μ) (f := fun _ => ENNReal.ofReal c)
    (g := fun y => ENNReal.ofReal (l * C.J y l / C.J y 1)) (hm.diff C.cut_meas)
    (fun y hy => ENNReal.ofReal_le_ofReal (h y hy))
  rw [setLIntegral_const, measure_sdiff_null C.cut_null,
    ← (C.polar _ hd (hm.diff C.cut_meas)).2] at hh
  have hfin : μ (C.shrink K) ≠ ⊤ :=
    ((measure_mono (shrink_subset hl C hK)).trans_lt (lt_top_iff_ne_top.mpr (window_finite _))).ne
  simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ hc] using ENNReal.toReal_mono hfin hh

/-- If the Jacobian ratio is at least `c` on a patch, its excess above
`l³` times the patch's volume is charged to the excess on the whole window. -/
lemma patch_excess (hl : 0 < l) (hl' : l ≤ 1)
    (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    {K : Set X} (hK : K ⊆ window o r₀ T) (hm : MeasurableSet K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ y ∈ K \ C.cut, c ≤ l * C.J y l / C.J y 1) :
    (c - l^3) * μ.real K ≤ μ.real (window o r₀ (l*T)) - l^3 * μ.real (window o r₀ T) := by
  let A := window o r₀ T
  let D := (closedBall o r₀)ᶜ
  have hd : A ⊆ D := fun _ hy => hy.2
  have hsub : A \ K ⊆ A := sdiff_subset
  have hdis : Disjoint (C.shrink K) (C.shrink (A \ K)) :=
    C.shrink_disjoint (hK.trans hd) (hsub.trans hd)
      (Set.disjoint_left.mpr fun _ hk hy => hy.2 hk)
  have hut : C.shrink K ∪ C.shrink (A \ K) ⊆ window o r₀ (l*T) :=
    union_subset (shrink_subset hl C hK) (shrink_subset hl C hsub)
  have ha := shrink_lower hl C hK hm hc h
  have hmk : MeasurableSet (A \ K) := (measurableSet_window T).diff hm
  have hb := shrink_lower hl C hsub hmk (pow_nonneg hl.le 3) (fun y hy =>
    (C.ray y ⟨hd hy.1.1,hy.2⟩).lower hl hl')
  have hmk' := (C.shrink_spec hl hl' (hsub.trans hd) hmk).1
  have hsum := measureReal_mono (μ := μ) hut (window_finite _)
  have hfin : μ (window o r₀ (l*T)) < ⊤ := lt_top_iff_ne_top.mpr (window_finite _)
  rw [measureReal_union hdis hmk'
    ((measure_mono (shrink_subset hl C hK)).trans_lt hfin).ne
    ((measure_mono (shrink_subset hl C hsub)).trans_lt hfin).ne] at hsum
  unfold A at hb
  rw [measureReal_sdiff hK hm (window_finite _)] at hb
  unfold A at hsum
  linarith

/-- A number observable in the smooth part of a pointed blowdown.
At arbitrarily large scales it is approached by normal Jacobian ratios
on a patch of positive rescaled volume. The patch may shrink as the
accuracy increases, and its normal map may omit a cut locus. -/
def Observed (μ : Measure X) (o : X) (r₀ l b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∃ m > (0 : ℝ), ∃ᶠ S : ℝ in atTop,
    ∃ (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀) (K : Set X),
      MeasurableSet K ∧ K ⊆ window o r₀ (R*S) ∧ m * S^3 ≤ μ.real K ∧
      ∀ y ∈ K \ C.cut, |l * C.J y l / C.J y 1 - b| < ε

variable {b : ℝ}

omit [ProperSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma Observed.lower (h : Observed μ o r₀ l b) (hl : 0 < l) (hl' : l ≤ 1) :
    l ^ 3 ≤ b := by
  by_contra! hlt
  obtain ⟨R,_,m,hm,hf⟩ := h _ (sub_pos.mpr hlt)
  obtain ⟨S,⟨C,K,_,hs,hmK,hK⟩,hS⟩ := (hf.and_eventually (eventually_gt_atTop 0)).exists
  have hpos : 0 < μ.real K := lt_of_lt_of_le (by positivity) hmK
  have hne : (K \ C.cut).Nonempty := by
    by_contra h0
    have hzero : μ K = 0 := by
      rw [← measure_sdiff_null C.cut_null, Set.not_nonempty_iff_eq_empty.mp h0, measure_empty]
    simp [measureReal_def, hzero] at hpos
  obtain ⟨y,hy⟩ := hne
  have hlo := (C.ray y ⟨(hs hy.1).2,hy.2⟩).lower hl hl'
  linarith [(abs_lt.mp (hK y hy)).2]

/-- Local equality case of the integrated Jacobi comparison. -/
theorem Observed.eq_cube (h : Observed μ o r₀ l b) (hl : 0 < l) (hl' : l ≤ 1)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    b = l ^ 3 := by
  refine le_antisymm ?_ (h.lower hl hl')
  by_contra! hlt
  let ε := (b - l ^ 3) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨R,hR,m,hm,hf⟩ := h ε he
  have hlim := (window_limit hvol r₀ (mul_pos hl hR)).sub
    ((window_limit hvol r₀ hR).const_mul (l^3))
  rw [show v * (l*R)^3 - l^3 * (v * R^3) = 0 by ring] at hlim
  have he' := hlim.eventually (gt_mem_nhds (mul_pos he hm))
  obtain ⟨S,⟨C,K,hK,hs,hmK,hj⟩,hS,hu⟩ := (hf.and_eventually
    ((eventually_gt_atTop 0).and he')).exists
  have hlow := patch_excess hl hl' C hs hK
    (show 0 ≤ l^3 + ε by positivity) (fun y hy => by
      have hj' := (abs_lt.mp (hj y hy)).1
      unfold ε at *
      linarith)
  rw [add_sub_cancel_left] at hlow
  simp only [mul_assoc, ← mul_div_assoc, ← sub_div] at hu
  rw [div_lt_iff₀ (by positivity)] at hu
  linarith [mul_le_mul_of_nonneg_left hmK he.le]

end StationaryEnds.RiemannianAppendix.Blowdown
