module

public import StationaryEnds.Completion.CoframeChart
public import StationaryEnds.Completion.RadialIntegral

/-!
# Radial correction of an exterior coframe

An almost-closed coframe with curl of order −5/2 is corrected to a
closed one by integrating along rays. The derivative of the integral
is justified at every order. The skew part is computed as a radial
endpoint difference, and the boundary term at infinity vanishes.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


namespace AlmostClosedCoframe

abbrev Coframe := R3 → R3 →L[ℝ] R3

variable {Q : MetricField} {F : Coframe} {x : R3} {R : ℝ}

noncomputable def exteriorD (F : Coframe) (x : R3) : Acceleration :=
  fderiv ℝ F x - (fderiv ℝ F x).flip

theorem exteriorD_apply (F : Coframe) (x u v : R3) :
    exteriorD F x u v = fderiv ℝ F x u v - fderiv ℝ F x v u := rfl

theorem exteriorD_anti (F : Coframe) (x u v : R3) :
    exteriorD F x v u = -exteriorD F x u v := by
  rw [exteriorD_apply,exteriorD_apply,neg_sub]

noncomputable def flipMap : Acceleration →L[ℝ] Acceleration :=
  (ContinuousLinearMap.flipₗᵢ ℝ R3 R3 R3).toContinuousLinearEquiv.toContinuousLinearMap

theorem exteriorD_smooth (h : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ (exteriorD F) x := by
  have hd := h.fderiv_right (m:=∞) (by simp)
  exact hd.sub (flipMap.contDiff.contDiffAt.comp _ hd)

theorem exteriorD_derivative (h : ContDiffAt ℝ ∞ F x) (u v w : R3) :
    fderiv ℝ (exteriorD F) x u v w =
      fderiv ℝ (fderiv ℝ F) x u v w - fderiv ℝ (fderiv ℝ F) x u w v := by
  have hd := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (exteriorD F) _ x := hd.sub (flipMap.hasFDerivAt.comp _ hd)
  rw [he.fderiv]
  rfl

theorem closed (h : ContDiffAt ℝ ∞ F x) (a u v : R3) :
    fderiv ℝ (exteriorD F) x u a v - fderiv ℝ (exteriorD F) x v a u =
      fderiv ℝ (exteriorD F) x a u v := by
  have hs := h.isSymmSndFDerivAt (by simp)
  rw [exteriorD_derivative h,exteriorD_derivative h,exteriorD_derivative h,
    hs u a,hs v a,hs u v]
  abel

theorem uniform (h : AlmostClosedCoframe Q F) :
    ∃ R, ∀ n, ExteriorBounds R (-(5/2)) n (exteriorD F) :=
  uniform_exterior_bounds (h.smooth.mono fun _ hx => exteriorD_smooth hx) h.curl

local instance : CompleteSpace Acceleration := FiniteDimensional.completeSpace ℝ _

open RadialIntegral

/-- The correction added to the original coframe. The first moment is
evaluated in the radial slot at the unscaled point. -/
noncomputable def correction (F : Coframe) : Coframe :=
  fun x => moment 1 (exteriorD F) x x

theorem correction_smooth (h : AlmostClosedCoframe Q F) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (correction F) x := by
  obtain ⟨R,hr⟩ := h.uniform
  filter_upwards [ADM.eventually_gt (R+3)] with x hx
  rw [contDiffAt_infty]
  exact fun n => (RadialIntegral.regular (k:=1) (hr n) hx (by norm_num)).clm_apply contDiffAt_id

theorem correction_bound (h : AlmostClosedCoframe Q F) (n : ℕ) :
    Completion.Estimate cartesian n (-(3/2)) (correction F) := by
  obtain ⟨R,hr⟩ := h.uniform
  rw [show -(3/2:ℝ) = -(5/2)+1 by norm_num]
  exact (RadialIntegral.estimate (k:=1) (hr n) (by norm_num)).clm_apply
    (Completion.Estimate.cartesian_id n)

noncomputable def integrand (F : Coframe) (x u v : R3) (t : ℝ) : R3 :=
  t • exteriorD F (t • x) u v + t^2 • fderiv ℝ (exteriorD F) (t • x) u x v

theorem derivative_formula (h : ExteriorBounds R (-(5/2)) 1 (exteriorD F))
    (hx : R+3 < ‖x‖) (u v : R3) :
    IntegrableOn (integrand F x u v) (Ioi 1) ∧
      fderiv ℝ (correction F) x u v = ∫ t in Ioi (1:ℝ), integrand F x u v t := by
  have hx' : R+2 < ‖x‖ := by linarith
  have h₁ := RadialIntegral.integrable (k:=1) h hx' (by norm_num)
  have h₂ := RadialIntegral.integrable (k:=2) (ExteriorBounds.derivative (n:=0) h) hx'
    (by norm_num)
  have hi := h₁.apply_continuousLinearMap u
  have hj := h₂.apply_continuousLinearMap u
  have hh := hj.apply_continuousLinearMap x
  have hu := hi.apply_continuousLinearMap v
  have hv := hh.apply_continuousLinearMap v
  unfold integrand
  refine ⟨?_,?_⟩
  · simpa only [IntegrableOn,pow_one,smul_apply,Pi.add_def] using hu.add hv
  have hd := (RadialIntegral.derivative (n:=0) (k:=1) h hx (by norm_num)).clm_apply
    (hasFDerivAt_id x)
  change fderiv ℝ (fun z => moment 1 (exteriorD F) z (id z)) x u v = _
  rw [hd.fderiv,add_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,id_eq]
  unfold moment
  rw [ContinuousLinearMap.integral_apply h₁,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply h₂,ContinuousLinearMap.integral_apply hj,
    ContinuousLinearMap.integral_apply hh,← integral_add hu hv]
  simp only [pow_one,smul_apply]

theorem radial_derivative {t : ℝ} (h : ContDiffAt ℝ ∞ F (t • x)) (u v : R3) :
    HasDerivAt (fun s : ℝ => s^2 • exteriorD F (s • x) u v)
      (integrand F x u v t - integrand F x v u t) t := by
  have h₀ : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  let L := (ContinuousLinearMap.apply ℝ R3 v).comp
    (ContinuousLinearMap.apply ℝ (R3 →L[ℝ] R3) u)
  have hp := ((exteriorD_smooth h).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasDerivAt (fun s : ℝ => exteriorD F (s • x))
      (fderiv ℝ (exteriorD F) (t • x) x) t :=
    hp.comp_hasDerivAt_of_eq t h₀ rfl
  have hg : HasDerivAt (fun s : ℝ => exteriorD F (s • x) u v)
      (fderiv ℝ (exteriorD F) (t • x) x u v) t :=
    L.hasFDerivAt.comp_hasDerivAt _ h₁
  convert (hasDerivAt_pow 2 t).smul hg using 1
  rw [← closed h x u v]
  simp only [integrand,exteriorD_anti F (t • x) u v,smul_sub,smul_neg,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_smul,two_smul]
  abel

theorem boundary_limit (h : ExteriorBounds R (-(5/2)) 1 (exteriorD F))
    (hx : R < ‖x‖) (u v : R3) :
    Tendsto (fun t : ℝ => t^2 • exteriorD F (t • x) u v) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := h.rate
  have hx₀ := h.positive.trans hx
  let L := C * ‖x‖ ^ (-(5/2:ℝ)) * ‖u‖ * ‖v‖
  have he : Tendsto (fun t : ℝ => t^(-(1/2:ℝ)) * L) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).mul_const L
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht₀ := zero_lt_one.trans_le ht
  have hd := hb _ (smul_mem_exterior (R₀:=R) (y:=x) hx ht)
  rw [norm_smul,Real.norm_of_nonneg ht₀.le,Real.mul_rpow ht₀.le hx₀.le] at hd
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ t^2 * (C * (t^(-(5/2:ℝ)) * ‖x‖^(-(5/2:ℝ))) * ‖u‖ * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact ((exteriorD F (t • x)).le_opNorm₂ u v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by
      have hh : t^2 * t^(-(5/2:ℝ)) = t^(-(1/2:ℝ)) := by
        rw [← Real.rpow_two,← Real.rpow_add ht₀]; norm_num
      rw [← hh]
      unfold L
      ring

/-- The end at infinity contributes zero to the fundamental theorem
of calculus. The lower endpoint cancels the prescribed curl. -/
theorem correction_curl (h : AlmostClosedCoframe Q F) :
    ∀ᶠ x in infinity, ∀ u v, exteriorD (correction F) x u v = -exteriorD F x u v := by
  obtain ⟨r,_,hs⟩ := ADM.eventually_iff.mp h.smooth
  obtain ⟨R,hr⟩ := h.uniform
  filter_upwards [ADM.eventually_gt r,ADM.eventually_gt (R+3)] with x hx hx'
  intro u v
  obtain ⟨hu,he⟩ := derivative_formula (hr 1) hx' u v
  obtain ⟨hv,hv'⟩ := derivative_formula (hr 1) hx' v u
  have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) :=
    radial_derivative (t:=t) (x:=x) (hs _ (smul_mem_exterior (R₀:=r) (y:=x) hx ht)) u v
  have hb := boundary_limit (hr 1) (show R < ‖x‖ by linarith) u v
  rw [exteriorD_apply,he,hv',← integral_sub hu hv]
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd (hu.sub hv) hb

noncomputable def corrected (F : Coframe) : Coframe :=
  fun x => F x + correction F x

theorem corrected_smooth (h : AlmostClosedCoframe Q F) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (corrected F) x := by
  filter_upwards [h.smooth,h.correction_smooth] with x hx hy
  exact hx.add hy

theorem corrected_closed (h : AlmostClosedCoframe Q F) :
    ∀ᶠ x in infinity, ∀ u v, fderiv ℝ (corrected F) x u v =
      fderiv ℝ (corrected F) x v u := by
  filter_upwards [h.smooth,h.correction_smooth,h.correction_curl] with x hf hg hc
  intro u v
  have he := hc u v
  rw [exteriorD_apply,exteriorD_apply] at he
  unfold corrected
  rw [fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  simp only [add_apply]
  rw [show fderiv ℝ (correction F) x u v = _ from sub_eq_iff_eq_add.mp he]
  abel

theorem corrected_derivative (h : AlmostClosedCoframe Q F) :
    Tendsto (fun x => ‖x‖ * ‖fderiv ℝ (corrected F) x‖) infinity (𝓝 0) := by
  have hc := vanishing_of_estimate (show -(3/2:ℝ) < 0 by norm_num) h.correction_bound 1
  have hb : Tendsto (fun x => ‖x‖ * ‖fderiv ℝ (correction F) x‖) infinity (𝓝 0) := by
    simpa only [pow_one,norm_iteratedFDeriv_one] using hc
  have ht := h.derivative.add hb
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [h.smooth,h.correction_smooth] with x hf hg
  unfold corrected
  rw [fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

theorem corrected_bound (h : AlmostClosedCoframe Q F) (n : ℕ) :
    Completion.Estimate cartesian n 0 (corrected F) :=
  (h.bound n).add ((h.correction_bound n).weaken (by norm_num))

theorem corrected_metric (h : AlmostClosedCoframe Q F) (n : ℕ) (i j : Fin 3) :
    Completion.Estimate cartesian n (-(3/2))
      (fun x => ⟪corrected F x (ev i),corrected F x (ev j)⟫ - Q x i j) := by
  have hf := (h.bound n).map (ContinuousLinearMap.apply ℝ R3 (ev i))
  have hg (i : Fin 3) := (h.correction_bound n).map (ContinuousLinearMap.apply ℝ R3 (ev i))
  have hh := (h.corrected_bound n).map (ContinuousLinearMap.apply ℝ R3 (ev j))
  have h₁ := hf.bilinear (hg j) (innerSL ℝ)
  rw [zero_add] at h₁
  have h₂ := (hg i).bilinear hh (innerSL ℝ)
  rw [add_zero] at h₂
  apply (((h.metric n i j).add h₁).add h₂).congr
  filter_upwards with x
  change ⟪F x (ev i), F x (ev j)⟫ - Q x i j +
    ⟪F x (ev i), correction F x (ev j)⟫ + ⟪correction F x (ev i), corrected F x (ev j)⟫ = _
  simp only [corrected,add_apply,inner_add_left,inner_add_right]
  ring

theorem corrected_coframe (h : AlmostClosedCoframe Q F) : ClosedCoframe Q (corrected F) :=
  ⟨h.corrected_smooth,h.corrected_closed,h.corrected_bound,h.corrected_derivative,h.corrected_metric⟩

theorem correct (h : AlmostClosedCoframe Q F) : ∃ G, ClosedCoframe Q G :=
  ⟨_,h.corrected_coframe⟩

/-- Integrate the corrected form, producing a single smooth global chart on an end. -/
theorem chart (h : AlmostClosedCoframe Q F) (hq : FlatChart Q) :
    ∃ e : OpenPartialHomeomorph R3 R3, ImprovedExterior Q e ∧
      ∀ᶠ x in infinity, HasFDerivAt e (corrected F x) x :=
  h.corrected_coframe.chart hq

end AlmostClosedCoframe

end StationaryEnds.Completion.Coupled.Ernst
