module

public import StationaryEnds.RiemannianAppendix.AsymptoticCoordinates
public import StationaryEnds.RiemannianAppendix.AnnularExamples
public import StationaryEnds.RiemannianAppendix.SphereVolume

/-!
# From local annuli to smooth asymptotic coordinates

This assembles the exterior chart argument with the normal-coordinate
covering proof. In the case of uncut geodesic spheres, the positive
volume limit also follows from curvature and the coframe equations.
The general local convergence assertion of Proposition 17(a) remains an
input.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

section Assembly

variable {X : Type*} [MetricSpace X] [ProperSpace X] [NoncompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {o : X} {r₀ : ℝ} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

/-- The local rescaled embeddings with smooth inverses and metric
estimates through first order. Each embedding is centered at one point
passing the volume test. There are no joint hypotheses across scales. -/
def MetricAnnuli (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) : Prop :=
  LocalAnnuli μ Φ o (fun k S e => SmoothAnnulus g S (chartError k) e)

/-- From the exterior normal-coordinate equations, a positive limiting
volume ratio and the local assertion of Proposition 17(a), produce one
smooth global exterior chart with Euclidean metric limit. -/
theorem MetricAnnuli.coordinates (ha : MetricAnnuli μ Φ o g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) {v : ℝ} (hv : 0 < v)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    Nonempty (AsymptoticCoordinates g (fun x => dist (Φ x) o)) := by
  obtain ⟨N,hN,hcov⟩ := hn.shell_cover hr
  obtain ⟨A,k,_,hA,hk,hj,_⟩ := LocalAnnuli.chain hv hN hcov hvol ha
    (η := π * 4 / 3 / 4 * (1/20) ^ 3) (by positivity) (by linarith [pi_pos])
  have he : Tendsto chartError atTop (𝓝 0) := by
    unfold chartError
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (1000 : ℝ)
  have hs : A.Smooth g (chartError ∘ k) := ⟨fun j => (hj j).2.2.2.2.2, he.comp hk⟩
  rw [← hA]
  exact hs.coordinates

/-- The uncut case needs no positivity or volume-limit hypothesis. The
ball measure is computed using the coframe's actual density. -/
theorem SphereCoframe.Regular.coordinates {c : SphereCoframe} {κ V₀ : ℝ}
    (hc : c.Regular r₀ κ)
    (hvol : ∀ᶠ S in atTop, μ.real (ball o S) = c.ballVol r₀ V₀ S)
    (hn : ExteriorNormals μ o r₀) (ha : MetricAnnuli μ Φ o g) :
    (∃ v, 0 < v ∧ 4 * π / (3 * (κ + 1)) ≤ v ∧
      Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) ∧
    Nonempty (AsymptoticCoordinates g (fun x => dist (Φ x) o)) := by
  obtain ⟨_,v,hv,hbound,hl⟩ := hc.cubic_volume_growth V₀
  have hlim : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v) :=
    hl.congr' (hvol.mono fun S he => congrArg (· / S ^ 3) he.symm)
  exact ⟨⟨v,hv,hbound,hlim⟩,ha.coordinates hn hc.hr hv hlim⟩

end Assembly

theorem flat_scaled {S : ℝ} (hS : 0 < S) :
    scaledPullback (fun _ => flatMetric) S (dilationChart hS).F = fun _ => flatMetric := by
  funext u
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hf : fderiv ℝ (dilationChart hS).F u = S • ContinuousLinearMap.id ℝ E3 :=
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul S).fderiv
  rw [scaledPullback_apply,hf]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

theorem euclidean_metric_annuli :
    MetricAnnuli volume (Homeomorph.refl E3) 0 (fun _ => flatMetric) := by
  intro _ _ k
  filter_upwards [eventually_gt_atTop 0] with S hS
  intro p _ _
  refine ⟨dilationChart hS, mem_univ p, dilation_rescaled hS (by unfold chartError; positivity),
    ?_,?_,?_⟩
  · intro u _
    change ContDiffAt ℝ ∞ (fun v : E3 => S • v) u
    fun_prop
  · intro u _
    change ContDiffAt ℝ ∞ (fun v : E3 => S⁻¹ • v) u
    fun_prop
  · intro u _ _
    have h0 : 0 ≤ chartError k := by unfold chartError; positivity
    rw [flat_scaled]
    refine ⟨⟨h0,(chartError_le k).trans (by norm_num),?_,?_⟩,differentiableAt_const _,?_⟩
    · exact fun v w => real_inner_comm w v
    · intro v
      rw [flatMetric_apply, real_inner_self_eq_norm_sq, sub_self, abs_zero]
      positivity
    · rw [fderiv_const_apply, norm_zero]
      exact h0


namespace SphereCoframe

def round : SphereCoframe where
  A t _ _ := t
  B _ _ _ := 0
  C t θ _ := t * sin θ
  At _ _ _ := 1
  Bt _ _ _ := 0
  Ct _ θ _ := sin θ
  Att _ _ _ := 0
  Ctt _ _ _ := 0
  ωθ _ _ _ := 0
  ωφ _ θ _ := cos θ
  ωθφ _ _ _ := 0
  ωφθ _ θ _ := -sin θ

theorem round_regular : round.Regular 0 0 where
  hr := le_rfl
  hκ := le_rfl
  hA := by simp only [round]; fun_prop
  hC := by simp only [round]; fun_prop
  pos t ht θ hθ _ _ := ⟨ht,mul_pos ht (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)⟩
  radial t _ θ _ _ _ := by
    refine ⟨hasDerivAt_id' _,hasDerivAt_const _ _,?_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
    simpa only [round,one_mul] using (hasDerivAt_id' t).mul_const (sin θ)
  cartan t _ θ _ _ _ := by
    refine ⟨0,hasDerivAt_const _ _,?_,?_⟩
    · simp only [round,zero_mul,add_zero]
      exact hasDerivAt_const _ _
    · simp only [round,mul_zero,sub_zero]
      rw [mul_comm (cos θ)]
      exact (hasDerivAt_sin θ).const_mul _
  angular _ _ θ _ := ⟨hasDerivAt_const _ _,hasDerivAt_cos θ⟩
  curl_cont _ _ := by
    refine ⟨continuous_const,?_⟩
    change Continuous (fun p : ℝ × ℝ => -sin p.1)
    fun_prop
  seam _ _ _ := rfl
  poles _ _ _ := by simp [round]
  ric_bound _ _ _ _ _ _ := by simp [ric,b,round]
  sec_bound t ht θ hθ _ _ := by
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    simp only [sec, J, b, a, c, round, mul_zero, sub_zero, zero_div]
    field_simp
    linarith

theorem round_area (t : ℝ) : round.area t = 4 * π * t ^ 2 := by
  have he : ∀ θ, (∫ φ in (0:ℝ)..2*π, round.J t θ φ) = 2 * π * t ^ 2 * sin θ := by
    intro θ
    simp only [J, round, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [area, sky, he]
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp only [cos_zero, cos_pi]
  ring

theorem round_volume {R : ℝ} (hR : 0 < R) :
    volume.real (ball (0 : E3) R) = round.ballVol 0 0 R := by
  simp only [ballVol, round_area, intervalIntegral.integral_const_mul,integral_pow,
    measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  norm_num
  ring

end SphereCoframe

set_option maxHeartbeats 600000 in
/-- The uncut assembly instantiated with the actual Euclidean metric,
normal maps, volume measure and smooth dilations. -/
theorem euclidean_assembly :
    (∃ v, 0 < v ∧ 4 * π / (3 * ((0:ℝ) + 1)) ≤ v ∧
      Tendsto (fun S : ℝ => volume.real (ball (0:E3) S) / S ^ 3) atTop (𝓝 v)) ∧
    Nonempty (AsymptoticCoordinates (fun _ => flatMetric) (fun x => dist x 0)) :=
  SphereCoframe.round_regular.coordinates (X := E3) (μ := volume) (o := 0)
    (Φ := Homeomorph.refl E3) (g := fun _ => flatMetric) (V₀ := 0)
    ((eventually_gt_atTop 0).mono fun _ h => SphereCoframe.round_volume h)
    euclidean_normals euclidean_metric_annuli

end StationaryEnds.RiemannianAppendix
