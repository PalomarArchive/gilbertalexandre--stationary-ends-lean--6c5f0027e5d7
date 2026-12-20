module

public import StationaryEnds.RiemannianAppendix.AnnularPacking

/-!
# A complete witness for the annular covering and chart selection arguments

In Euclidean space the normal maps are affine contractions. Their Jacobi
densities are quadratic. The pullbacks under dilations have density `S³`,
and chart and inverse are smooth through every prescribed order.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped Pointwise

theorem euclidean_jacobi_ray : JacobiRay (fun t => t ^ 2) := by
  refine ⟨2, fun t => t⁻¹, fun _ => 0, fun t => t⁻¹, fun _ => 0, fun _ => 0,
    by norm_num, ?_⟩
  intro t ht
  have ht0 := ht.1
  have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-(t⁻¹ ^ 2 + 0 ^ 2) - 0) t := by
    convert (hasDerivAt_id' t).inv ht0.ne' using 1
    field_simp
    ring
  refine ⟨by positivity,?_,hd,by simpa only [add_comm (t⁻¹ ^ 2)] using hd,by norm_num⟩
  convert (hasDerivAt_id' t).pow 2 using 1
  field_simp
  ring

def euclidean_normal (D : Set E3) (x : E3) {l : ℝ} (hl : 0 < l) :
    NormalContraction volume D x l where
  cut := ∅
  cut_meas := MeasurableSet.empty
  cut_null := measure_empty
  f := fun y => x - l • x + l • y
  inj := ((Homeomorph.smulOfNeZero (α := E3) l hl.ne').trans
    (Homeomorph.addLeft (x - l • x))).injective.injOn
  radial y _ := by
    rw [mul_zero, add_zero, dist_eq_norm, dist_eq_norm, show x - l • x + l • y - x = l • (y - x) by
      rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  J := fun _ t => t ^ 2
  ray _ _ := euclidean_jacobi_ray
  polar K _ hK := by
    refine ⟨((Homeomorph.smulOfNeZero (α := E3) l hl.ne').trans
      (Homeomorph.addLeft (x - l • x))).measurableEmbedding.measurableSet_image.mpr hK, ?_⟩
    have he : (fun y => x - l • x + l • y) '' K = (x - l • x) +ᵥ (l • K) := by
      change _ = (fun y => x - l • x + y) '' ((fun y => l • y) '' K)
      rw [image_image]
    rw [he, measure_vadd, Measure.addHaar_smul_of_nonneg _ hl.le, finrank_euclideanSpace_fin,
      setLIntegral_const, show l * l ^ 2 / 1 ^ 2 = l ^ 3 by ring]

theorem euclidean_normals : ExteriorNormals (volume : Measure E3) 0 0 := by
  constructor
  · intro y a ha
    rcases eq_or_ne y 0 with rfl | hy
    · simp at ha
      exact ⟨0,by simp [ha], by simp [ha]⟩
    have hy' := norm_pos_iff.mpr hy
    rw [dist_zero_right] at ha
    have ha' : 0 ≤ a / ‖y‖ := div_nonneg ha.1 hy'.le
    have hle := (div_le_one hy').mpr ha.2
    refine ⟨(a / ‖y‖) • y,?_,?_⟩
    · rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha',
        div_mul_cancel₀ _ hy'.ne']
    · rw [dist_zero_right, dist_eq_norm, show y - (a / ‖y‖) • y = (1 - a / ‖y‖) • y by
        rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), sub_mul, one_mul,
        div_mul_cancel₀ _ hy'.ne']
  · exact fun x D _ _ _ hl => ⟨euclidean_normal D x hl.1⟩


def dilationChart {S : ℝ} (hS : 0 < S) : ShellChart where
  F := (Homeomorph.smulOfNeZero (α := E3) S hS.ne').toOpenPartialHomeomorph
  source u _ _ := mem_univ u

theorem dilation_rescaled {S ε : ℝ} (hS : 0 < S) (hε : 0 ≤ ε) :
    RescaledShell volume (Homeomorph.refl E3) 0 S ε (dilationChart hS) := by
  constructor
  · intro x _
    change |‖S⁻¹ • x‖ - dist x 0 / S| ≤ ε
    simpa [norm_smul, abs_of_pos hS, div_eq_inv_mul] using hε
  · intro u v _ _ _
    change dist (S • v) (S • u) ≤ _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hS]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · refine ⟨fun _ => S ^ 3, continuousOn_const, fun _ _ => by
      linarith [pow_pos hS 3], ?_⟩
    intro K _ _
    change volume.real (S • K) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, measureReal_def,
      Measure.addHaar_smul_of_nonneg _ hS.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal_mul _ _ (by positivity), mul_comm]

theorem euclidean_local_annuli :
    LocalAnnuli volume (Homeomorph.refl E3) 0 (fun k _ e =>
      ContDiff ℝ k e.F ∧ ContDiff ℝ k e.F.symm) := by
  intro _ _ k
  filter_upwards [eventually_gt_atTop 0] with S hS
  intro p _ _
  refine ⟨dilationChart hS, mem_univ p, dilation_rescaled hS (by unfold chartError; positivity),
    ?_, ?_⟩
  · change ContDiff ℝ k (fun u : E3 => S • u)
    fun_prop
  · change ContDiff ℝ k (fun u : E3 => S⁻¹ • u)
    fun_prop

theorem euclidean_ball_limit :
    Tendsto (fun S : ℝ => volume.real (ball (0 : E3) S) / S ^ 3) atTop (𝓝 (π * 4 / 3)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hS.le, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- An actual instance of the whole selection argument, keeping smoothness
of both maps through orders tending to infinity. -/
theorem euclidean_selected_chain :
    ∃ (A : ShellChain) (k : ℕ → ℕ), A.r = (fun x => dist x 0) ∧ Tendsto k atTop atTop ∧
      ∀ j, RescaledShell volume (Homeomorph.refl E3) 0 (A.S j) (A.ε j) (A.e j) ∧
        ContDiff ℝ (k j) (A.e j).F ∧ ContDiff ℝ (k j) (A.e j).F.symm := by
  obtain ⟨N,hN,hcov⟩ := euclidean_normals.shell_cover le_rfl
  obtain ⟨A,k,_,hr,hk,hj,_⟩ := LocalAnnuli.chain (by positivity) hN hcov euclidean_ball_limit
    euclidean_local_annuli (η := π * 4 / 3 / 4 * (1/20) ^ 3) (by positivity)
    (by linarith [pi_pos])
  exact ⟨A,k,hr,hk,fun j => (hj j).2.2.2.2⟩

end StationaryEnds.RiemannianAppendix
