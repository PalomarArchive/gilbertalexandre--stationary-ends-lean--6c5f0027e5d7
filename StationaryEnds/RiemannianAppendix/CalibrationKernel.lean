module

public import StationaryEnds.RiemannianAppendix.CalibrationIncrements
public import StationaryEnds.RiemannianAppendix.KernelJets
public import StationaryEnds.RiemannianAppendix.KernelIntegral
public import StationaryEnds.RiemannianAppendix.LiftTransition

/-!
# A kernel scaled by the endpoint distance

At a fixed center the kernel has compact support in its tangent space.
After changing variables to the endpoint in a normal lift, the distance
factor no longer depends on the center. It can therefore remain merely
continuous.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

/-- The center term keeps the denominator positive at remote endpoints.
On the support it is smaller than the endpoint distance. -/
def scale (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X) (x v : E3) :=
  max (dist (Φ (P.point (x,v))) o) (dist (Φ x) o / 4)

def cutoff {ε : ℝ} (he : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε^2/4,ε^2,by positivity,by nlinarith⟩

def weight (he : 0 < ε) (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X) (x v : E3) :=
  cutoff he (g x v v / scale P Φ o x v ^ 2) * density (g x)

def mass (he : 0 < ε) (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X) (x : E3) :=
  ∫ v, weight he P Φ o x v

def numerator (he : 0 < ε) (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X)
    (w : E3 × E3 → ℝ) (x : E3) := ∫ v, w (x,v) * weight he P Φ o x v

def mean (he : 0 < ε) (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X)
    (w : E3 × E3 → ℝ) (x : E3) := numerator he P Φ o w x / mass he P Φ o x

variable (he : 0 < ε)

theorem scale_pos (P : Endpoint C) (hx : 0 < dist (Φ x) o) (v : E3) :
    0 < scale P Φ o x v := (div_pos hx (by norm_num : (0:ℝ)<4)).trans_le (le_max_right _ _)

theorem scale_cont (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X) (x : E3) :
    Continuous (scale P Φ o x) := by
  have hs := P.smooth.continuous
  unfold scale
  fun_prop

theorem weight_cont (P : Endpoint C) (hx : 0 < dist (Φ x) o) :
    Continuous (weight he P Φ o x) := by
  have hn (v : E3) := (pow_pos (scale_pos P hx v) 2).ne'
  exact ((cutoff he).continuous.comp
    ((by fun_prop : Continuous (fun v : E3 => g x v v)).div
      ((scale_cont P Φ o x).pow 2) hn)).mul continuous_const

theorem weight_nonneg (P : Endpoint C) (Φ : E3 ≃ₜ X) (o : X) (x v : E3) :
    0 ≤ weight he P Φ o x v := mul_nonneg (cutoff he).nonneg (Real.sqrt_nonneg _)

theorem tangent_sq (C : MetricConnection g) (x v : E3) :
    normAt g (x,v) ^ 2 = g x v v := by
  apply Real.sq_sqrt
  by_cases hv : v = 0
  · simp [hv]
  exact (C.pos _ _ hv).le

theorem small (hx : 0 < dist (Φ x) o) (hw : weight he P Φ o x v ≠ 0) :
    normAt g (x,v) < ε * scale P Φ o x v := by
  have hc : cutoff he (g x v v / scale P Φ o x v ^ 2) ≠ 0 := left_ne_zero_of_mul hw
  have hu : g x v v / scale P Φ o x v ^ 2 < ε^2 :=
    lt_of_le_of_lt (le_abs_self _) (by
      rw [← Real.norm_eq_abs, ← dist_zero_right]
      exact mem_ball.mp ((cutoff he).support_eq.subset hc))
  have hp := scale_pos P hx v
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos he hp).le
  rw [tangent_sq C,mul_pow]
  exact (div_lt_iff₀ (by positivity)).mp hu

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) (hε : ε ≤ 1/4)

include h hε in
theorem support (hx : 0 < dist (Φ x) o) (hw : weight he P Φ o x v ≠ 0) :
    normAt g (x,v) < 2*ε * dist (Φ x) o := by
  have hd : dist (Φ (P.point (x,v))) (Φ x) ≤ normAt g (x,v) := by
    simpa only [Kernel.transfer,one_smul,one_mul] using Kernel.transfer_distance P h one_pos x v
  have hu : scale P Φ o x v ≤ dist (Φ x) o + normAt g (x,v) := by
    apply max_le
    · linarith [dist_triangle (Φ (P.point (x,v))) (Φ x) o]
    · linarith [show 0 ≤ normAt g (x,v) from Real.sqrt_nonneg _]
  have hk := (small he hx hw).trans_le (mul_le_mul_of_nonneg_left hu he.le)
  nlinarith [show 0 ≤ normAt g (x,v) from Real.sqrt_nonneg _,mul_pos he hx]

include h hε in
theorem compact (P : Endpoint C) (hx : 0 < dist (Φ x) o) :
    HasCompactSupport (weight he P Φ o x) := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  let r := 2*ε * dist (Φ x) o
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:E3) r).image W.continuous) ?_
  intro v hv
  obtain ⟨u,rfl⟩ := frame_onto hW v
  have he' := support he h hε hx hv
  rw [normAt,frame_pairing hW,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at he'
  exact ⟨u,mem_closedBall.mpr (by rw [dist_zero_right]; exact he'.le),rfl⟩

include h hε in
theorem weight_integrable (P : Endpoint C) (hx : 0 < dist (Φ x) o) :
    Integrable (weight he P Φ o x) :=
  (weight_cont he P hx).integrable_of_hasCompactSupport (compact he h hε P hx)

include h hε in
theorem numerator_integrable (A : Increment P Φ S o δ M f) (hp : p ∈ S)
    (hx : 0 < dist (Φ x) o)
    (hd : dist (Φ x) p + 2*ε * dist (Φ x) o < δ*dist p o) :
    Integrable (fun v => A.w (x,v) * weight he P Φ o x v) := by
  have hs : HasCompactSupport (fun v => A.w (x,v) * weight he P Φ o x v) :=
    (compact he h hε P hx).mul_left
  apply Continuous.integrable_of_hasCompactSupport _ hs
  rw [continuous_iff_continuousAt]
  intro v
  have hc : Continuous (fun u => normAt g (x,u)) := by
    simp only [normAt]
    fun_prop
  by_cases hv : normAt g (x,v) ≤ 2*ε * dist (Φ x) o
  · have hset : ∀ᶠ u in 𝓝 v, (x,u) ∈ disk S o δ g Φ := by
      filter_upwards [hc.continuousAt.eventually
        (gt_mem_nhds (show normAt g (x,v) < δ*dist p o - dist (Φ x) p by linarith))] with u hu
      exact ⟨p,hp,by linarith⟩
    have hu : ContinuousAt (fun u => A.w (x,u)) v :=
      (A.cont _ hset.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.prodMk continuous_id).continuousAt,hset⟩)
    exact hu.mul (weight_cont he P hx).continuousAt
  refine (continuousAt_const (y := (0:ℝ))).congr ?_
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (not_le.mp hv))] with u hu
  have hz : weight he P Φ o x u = 0 :=
    not_ne_iff.mp fun hw => (support he h hε hx hw).not_ge hu.le
  rw [hz,mul_zero]

def lower (ε : ℝ) := (ε/8)^3 * volume.real (ball (0:E3) 1)

include he in
theorem lower_pos : 0 < lower ε := by
  have hV : 0 < volume.real (ball (0:E3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold lower
  positivity

omit [MeasurableSpace X] in
theorem plateau {P : Endpoint C} (hx : 0 < dist (Φ x) o)
    (hv : normAt g (x,v) ≤ ε/8 * dist (Φ x) o) :
    weight he P Φ o x v = density (g x) := by
  have hp := scale_pos P hx v
  have hs : dist (Φ x) o / 4 ≤ scale P Φ o x v := le_max_right _ _
  have hu : ‖g x v v / scale P Φ o x v ^ 2‖ ≤ ε^2/4 := by
    rw [← tangent_sq C,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    have hl : normAt g (x,v) ≤ ε/2 * scale P Φ o x v := by
      linarith [mul_le_mul_of_nonneg_left hs he.le]
    exact (pow_le_pow_left₀ (show 0 ≤ normAt g (x,v) from Real.sqrt_nonneg _)
      hl 2).trans_eq (by ring)
  rw [weight, (cutoff he).one_of_mem_closedBall
    (mem_closedBall.mpr (by rw [dist_zero_right]; exact hu)),one_mul]

include h hε in
theorem mass_lower (P : Endpoint C) (hx : 0 < dist (Φ x) o) :
    lower ε * dist (Φ x) o ^ 3 ≤ mass he P Φ o x := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  let r := ε/8 * dist (Φ x) o
  let K := ball (0:E3) r
  have hI : Function.Injective W :=
    (LinearMap.injective_iff_surjective (f := W.toLinearMap)).mpr (frame_onto hW)
  have hm : MeasurableSet K := measurableSet_ball
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (f := W) (f' := fun _ => W) (fun v _ => W.hasFDerivAt.hasFDerivWithinAt)
    hI.injOn (weight he P Φ o x)
  have hf := weight_integrable he h hε P hx
  refine le_trans ?_ (setIntegral_le_integral hf (Eventually.of_forall
    (weight_nonneg he P Φ o x)) (s := W '' K))
  rw [hi]
  have hv : ∀ v ∈ K, |W.det| • weight he P Φ o x (W v) = 1 := by
    intro v h'
    rw [smul_eq_mul, plateau he hx, hW.density_eq]
    rw [normAt,frame_pairing hW,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact (show ‖v‖ < r from by simpa [K,mem_ball] using h').le
  rw [setIntegral_congr_fun hm hv, setIntegral_const,smul_eq_mul,mul_one,
    Measure.real_def, Measure.addHaar_ball volume _ (by unfold r; positivity)]
  simp only [E3,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ r^3 by unfold r; positivity)]
  unfold lower r
  rw [Measure.real_def]
  exact le_of_eq (by ring)
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
