module

public import StationaryEnds.RiemannianAppendix.MetricGradient

/-!
# Local differentiability from two-sided contacts

Two points of equality in a squared difference bound give upper and
lower affine supports with uniform quadratic error. Comparing the
supports at three points then controls the full differential.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.QuadraticControl

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {x : E} {f : E → ℝ} {K r : ℝ}

theorem differentiable {D : E →L[ℝ] ℝ}
    (h : ∀ᶠ z in 𝓝 x, |f z - f x - D (z-x)| ≤ K * ‖z-x‖^2) :
    HasFDerivAt f D x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hv : ContinuousAt (fun z => K * ‖z-x‖) x := by fun_prop
  have hu := hv.eventually (gt_mem_nhds (show K * ‖x-x‖ < ε by simpa))
  filter_upwards [h,hu] with z hz hsmall
  rw [Real.norm_eq_abs]
  exact hz.trans (by rw [sq,←mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _))

theorem derivative_lipschitz (hr : 0 < r) (hK : 0 ≤ K)
    (h : ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      |f z - f y - fderiv ℝ f y (z-y)| ≤ K * ‖z-y‖^2) :
    LipschitzOnWith (6*K).toNNReal (fderiv ℝ f) (ball x (r/4)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  by_cases he : y = z
  · simp [he]
  have hd := dist_pos.mpr he
  have hy' : y ∈ ball x r := ball_subset_ball (by linarith : r/4 ≤ r) hy
  have hz' : z ∈ ball x r := ball_subset_ball (by linarith : r/4 ≤ r) hz
  rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm (fderiv ℝ f y)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let d := dist y z
  let w := z + d • v
  have hw : ‖w-z‖ = d := by
    rw [show w-z = d • v by unfold w; abel,norm_smul,hv,Real.norm_eq_abs,abs_of_pos hd,mul_one]
  have hh : d < r/2 := by
    unfold d
    linarith [dist_triangle_right y z x,mem_ball.mp hy,mem_ball.mp hz]
  have hw' : w ∈ ball x r := by
    rw [mem_ball]
    linarith [dist_triangle w z x,show dist w z = d from (dist_eq_norm _ _).trans hw,mem_ball.mp hz]
  have hdist : ‖w-y‖ ≤ 2*d := by
    rw [← dist_eq_norm]
    linarith [dist_triangle w z y,show dist w z = d from (dist_eq_norm _ _).trans hw,
      show dist z y = d from dist_comm _ _]
  have he₂ := h y hy' z hz'
  have he₃ := h z hz' w hw'
  have he₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hK
  have he₁ := (h y hy' w hw').trans he₄
  rw [show w-y = (z-y) + d • v by unfold w; abel,map_add,map_smul,smul_eq_mul] at he₁
  rw [show ‖z-y‖ = d from (dist_eq_norm _ _).symm.trans (dist_comm _ _)] at he₂
  rw [hw,show w-z = d • v by unfold w; abel,map_smul,smul_eq_mul] at he₃
  rw [sub_apply,Real.norm_eq_abs,abs_le]
  change - (6*K*d) ≤ _ ∧ _ ≤ 6*K*d
  have hd' : 0 < d := hd
  constructor
  · apply le_of_mul_le_mul_left _ hd'
    linarith [(abs_le.mp he₁).2,(abs_le.mp he₂).1,(abs_le.mp he₃).1]
  · apply le_of_mul_le_mul_left _ hd'
    linarith [(abs_le.mp he₁).1,(abs_le.mp he₂).2,(abs_le.mp he₃).2]

theorem taylor {s : Set E} (hs : Convex ℝ s)
    (hd : ∀ y ∈ s, DifferentiableAt ℝ f y) {k : ℝ≥0}
    (hl : LipschitzOnWith k (fderiv ℝ f) s) {y z : E} (hy : y ∈ s) (hz : z ∈ s) :
    |f z - f y - fderiv ℝ f y (z-y)| ≤ (k:ℝ) * ‖z-y‖^2 := by
  let D := fderiv ℝ f y
  let F := fun u => f u - D u
  have hj := hs.segment_subset hy hz
  have hm := (convex_closedBall y (dist z y)).segment_subset
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr (le_refl (dist z y)))
  have hf (u) (hu : u ∈ segment ℝ y z) :
      HasFDerivAt F (fderiv ℝ f u - D) u :=
    (hd u (hj hu)).hasFDerivAt.fun_sub D.hasFDerivAt
  have hb (u) (hu : u ∈ segment ℝ y z) : ‖fderiv ℝ F u‖ ≤ (k:ℝ) * ‖z-y‖ := by
    rw [(hf u hu).fderiv,←dist_eq_norm,←dist_eq_norm]
    exact (hl.dist_le_mul u (hj hu) y hy).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hm hu)) k.property)
  have h := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hf u hu).differentiableAt) hb (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [Real.norm_eq_abs] at h
  unfold F at h
  rw [map_sub,sq,←mul_assoc]
  change |f z - f y - (D z - D y)| ≤ _
  rwa [show f z - f y - (D z - D y) = f z - D z - (f y - D y) by ring]

variable {Q : E × E → ℝ} {δ : ℝ}

theorem contact (hδ : 0 < δ) {y p q : E}
    (hy : y ∈ ball x r) (hp : p ∈ ball x r) (hq : q ∈ ball x r)
    (hfp : f p = f y + δ) (hfq : f q = f y - δ)
    (hQp : Q (y,p) = δ^2) (hQq : Q (y,q) = δ^2)
    (hle : ∀ a ∈ ball x r, ∀ b ∈ ball x r, (f a - f b)^2 ≤ Q (a,b))
    (hD : ∀ b ∈ ball x r, DifferentiableAt ℝ (fun a => Q (a,b)) y)
    (hT : ∀ b ∈ ball x r, ∀ z ∈ ball x r,
      |Q (z,b) - Q (y,b) - fderiv ℝ (fun a => Q (a,b)) y (z-y)| ≤ K * ‖z-y‖^2) :
    DifferentiableAt ℝ f y ∧ ∀ z ∈ ball x r,
      |f z - f y - fderiv ℝ f y (z-y)| ≤ K / (2*δ) * ‖z-y‖^2 := by
  let D := fun b => fderiv ℝ (fun a => Q (a,b)) y
  have hv (z) (hz : z ∈ ball x r) :
      -(2*δ) * (f z - f y) ≤ Q (z,p) - Q (y,p) ∧
        2*δ * (f z - f y) ≤ Q (z,q) - Q (y,q) := by
    have h₁ := hle z hz p hp
    have h₂ := hle z hz q hq
    rw [hfp] at h₁
    rw [hfq] at h₂
    rw [hQp,hQq]
    constructor <;> linarith [sq_nonneg (f z - f y)]
  have hm : IsLocalMin (fun z => Q (z,p) + Q (z,q)) y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    change Q (y,p) + Q (y,q) ≤ Q (z,p) + Q (z,q)
    linarith [(hv z hz).1,(hv z hz).2]
  have hd : D p + D q = 0 :=
    hm.hasFDerivAt_eq_zero ((hD p hp).hasFDerivAt.fun_add (hD q hq).hasFDerivAt)
  let M := (2*δ)⁻¹ • D q
  have hs (z) (hz : z ∈ ball x r) :
      |f z - f y - M (z-y)| ≤ K / (2*δ) * ‖z-y‖^2 := by
    have he : D p (z-y) + D q (z-y) = 0 := DFunLike.congr_fun hd (z-y)
    have hp' : Q (z,p) - Q (y,p) - D p (z-y) ≤ K * ‖z-y‖^2 := (abs_le.mp (hT p hp z hz)).2
    have hq' : Q (z,q) - Q (y,q) - D q (z-y) ≤ K * ‖z-y‖^2 := (abs_le.mp (hT q hq z hz)).2
    have ht : 2*δ*M (z-y) = D q (z-y) := by
      unfold M
      rw [smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]
    rw [abs_le]
    have hu : 2*δ * (K / (2*δ) * ‖z-y‖^2) = K * ‖z-y‖^2 := by field_simp
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
      linarith only [ht,hu,he,hp',(hv z hz).1]
    · apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
      linarith only [ht,hu,hq',(hv z hz).2]
  have hf : HasFDerivAt f M y :=
    differentiable (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hs)
  exact ⟨hf.differentiableAt,by rw [hf.fderiv]; exact hs⟩

theorem two_sided
    (hQ : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ Q p ∧ (f p.1 - f p.2)^2 ≤ Q p)
    (hcontact : ∀ U ∈ 𝓝 x, ∃ δ > (0:ℝ), ∀ᶠ y in 𝓝 x,
      ∃ p ∈ U, ∃ q ∈ U, f p = f y + δ ∧ f q = f y - δ ∧ Q (y,p) = δ^2 ∧ Q (y,q) = δ^2) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
    ∃ U ∈ 𝓝 x, ∃ k, LipschitzOnWith k (fderiv ℝ f) U := by
  obtain ⟨k,U,hU,hl⟩ := (hQ.self_of_nhds.1.fderiv_right (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hQ.and (eventually_mem_set.mpr hU))
  have hb (a b : E) (ha : a ∈ ball x r) (hb : b ∈ ball x r) : (a,b) ∈ ball (x,x) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ha hb
  have hd (p) (hp : p ∈ ball (x,x) r) : DifferentiableAt ℝ Q p :=
    (hh (mem_ball.mp hp)).1.1.differentiableAt (by simp)
  have hl' : LipschitzOnWith k (fderiv ℝ Q) (ball (x,x) r) :=
    hl.mono (fun _ hp => (hh (mem_ball.mp hp)).2)
  have hs (y) (hy : y ∈ ball x r) (p) (hp : p ∈ ball x r) :
      HasFDerivAt (fun a => Q (a,p))
        ((fderiv ℝ Q (y,p)).comp (ContinuousLinearMap.inl ℝ E E)) y :=
    (hd _ (hb _ _ hy hp)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const p y))
  obtain ⟨δ,hδ,hW⟩ := hcontact (ball x r) (ball_mem_nhds _ hr)
  obtain ⟨s,hs',hW'⟩ := Metric.eventually_nhds_iff.mp (hW.and (eventually_mem_set.mpr
    (ball_mem_nhds x hr)))
  have h (y) (hy : y ∈ ball x s) : DifferentiableAt ℝ f y ∧
      ∀ z ∈ ball x r, |f z - f y - fderiv ℝ f y (z-y)| ≤ (k:ℝ) / (2*δ) * ‖z-y‖^2 := by
    obtain ⟨⟨p,hp,q,hq,hfp,hfq,hQp,hQq⟩,hy'⟩ := hW' (mem_ball.mp hy)
    apply contact hδ hy' hp hq hfp hfq hQp hQq
    · intro a ha b hb'
      exact (hh (mem_ball.mp (hb a b ha hb'))).1.2
    · exact fun b h => (hs y hy' b h).differentiableAt
    intro b hb' z hz
    have he := taylor (convex_ball (x,x) r) hd hl' (hb y b hy' hb') (hb z b hz hb')
    rw [(hs y hy' b hb').fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply]
    rw [show (z,b) - (y,b) = (z-y,(0:E)) by simp,Prod.norm_def] at he
    simpa only [norm_zero,max_eq_left (norm_nonneg _)] using he
  refine ⟨Filter.eventually_of_mem (ball_mem_nhds x hs') fun y hy => (h y hy).1,
    ball x (s/4),ball_mem_nhds _ (by positivity),_,derivative_lipschitz (K := (k:ℝ) / (2*δ)) hs' (by positivity) ?_⟩
  intro y hy z hz
  exact (h y hy).2 z (hW' (mem_ball.mp hz)).2

end StationaryEnds.RiemannianAppendix.QuadraticControl
