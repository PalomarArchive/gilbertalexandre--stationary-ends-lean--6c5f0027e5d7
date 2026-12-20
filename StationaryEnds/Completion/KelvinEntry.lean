module

public import StationaryEnds.Completion.ExteriorConnection
public import StationaryEnds.Completion.PuncturedEinsteinErnst

/-! # The Kelvin chart of the straightened end

The composition with inversion transports estimates on the physical end to
estimates for actual derivatives on the punctured ball. The omitted point
is excluded from every equation until the removable-singularity argument.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open Filter Topology Metric Set ADM Elliptic Punctured
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The physical vector field corresponding to a constant Kelvin-coordinate
vector. It is quadratic in the physical coordinates. -/
noncomputable def kelvinVelocity (v y : R3) : R3 :=
  ‖y‖ ^ 2 • v - (2 * ⟪y, v⟫) • y

theorem kelvinVelocity_eq {x : R3} (hx : x ≠ 0) (v : R3) :
    fderiv ℝ invert x v = kelvinVelocity v (invert x) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasDerivAt_inv (pow_ne_zero 2 hn)).comp_hasFDerivAt x hsq
  have hd := hi.smul (hasFDerivAt_id x)
  rw [show fderiv ℝ invert x = _ from hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, two_smul, innerSL_apply_apply,
    id_eq, Function.comp_apply, kelvinVelocity, norm_invert, inv_pow]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  rw [invert, real_inner_smul_left, smul_smul]
  congr 1
  field_simp
  ring

private theorem invNorm_fderiv {x : R3} (hx : x ≠ 0) (v : R3) :
    fderiv ℝ (fun y : R3 => ‖y‖⁻¹) x v = -⟪invert x, v⟫ * ‖x‖⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hx
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hs := hsq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hd := (hasDerivAt_inv hn).comp_hasFDerivAt x hs
  rw [show fderiv ℝ (fun y : R3 => ‖y‖⁻¹) x = _ from hd.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, two_smul, innerSL_apply_apply,
    invert, real_inner_smul_left]
  field_simp
  ring

theorem estimate_kelvinVelocity (v : R3) (n : ℕ) :
    Completion.Estimate cartesian n 2 (kelvinVelocity v) := by
  have hy := Completion.Estimate.cartesian_id n
  have hv := Completion.Estimate.const cartesian n v
  have hsq := (hy.bilinear hy (innerSL ℝ)).bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ)
  have h := hy.bilinear hv (innerSL ℝ)
  have hlin := (h.add h).bilinear hy (ContinuousLinearMap.lsmul ℝ ℝ)
  norm_num only [add_zero, one_add_one_eq_two] at hsq hlin
  have hsq' : Completion.Estimate cartesian n 2 (fun y : R3 => ⟪y, y⟫ • v) := hsq
  have hlin' : Completion.Estimate cartesian n 2 (fun y : R3 => (⟪y, v⟫ + ⟪y, v⟫) • y) := hlin
  unfold kelvinVelocity
  simpa only [real_inner_self_eq_norm_sq, two_mul] using hsq'.sub hlin'

/-- A scalar potential divided by the compact radius. Its value at zero
is excluded from the hypotheses. -/
noncomputable def compactPotential (f : Scalar) (x : R3) : ℝ :=
  f (invert x) * ‖x‖⁻¹

theorem compactPotential_eq (f : Scalar) (x : R3) :
    compactPotential f x = f (invert x) / ‖x‖ := by
  rw [compactPotential, div_eq_mul_inv]

variable {n : ℕ} {p : ℝ} {f g : Scalar}

theorem decay_inversion (hf : Growth cartesian p f) :
    Decay (-p) (fun x => f (invert x)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [invert_tendsto.eventually h] with x hx
  change ‖f (invert x)‖ ≤ C * ‖invert x‖ ^ p at hx
  rw [Real.norm_eq_abs,norm_invert,Real.inv_rpow (norm_nonneg _)] at hx
  rwa [Real.rpow_neg (norm_nonneg _)]

private def Lift (n : ℕ) (p : ℝ) (u : Scalar) : Prop :=
  ∃ f, Completion.Estimate cartesian n p f ∧ u =ᶠ[𝓝[≠] 0] compactPotential f

private theorem Lift.decay (h : Lift n p g) :
    Decay (-p-1) g := by
  obtain ⟨f,hf,hg⟩ := h
  refine ((decay_inversion hf.growth).mul (Decay.radius (-1))).congr ?_
  filter_upwards [hg] with x hx
  rw [hx,compactPotential,Real.rpow_neg_one]

private theorem derivative_estimate (hf : Completion.Estimate cartesian (n+1) p f) (i : Fin 3) :
    Completion.Estimate cartesian n (p+1) (fun y => fderiv ℝ f y (kelvinVelocity (ev i) y)) := by
  simpa only [show p-1+2=p+1 by ring] using
    hf.derivative.clm_apply (estimate_kelvinVelocity (ev i) n)

private theorem Lift.derivative (h : Lift (n+1) p g) (i : Fin 3) :
    Lift n (p+1) (dd i g) := by
  obtain ⟨f,hf,hg⟩ := h
  have h₁ := derivative_estimate hf i
  have h₂ : Completion.Estimate cartesian n 1 (fun y : R3 => ⟪y,ev i⟫) := by
    have h := (Completion.Estimate.cartesian_id n).bilinear
      (Completion.Estimate.const cartesian n (ev i)) (innerSL ℝ)
    rw [add_zero] at h
    exact h
  have h₃ : Completion.Estimate cartesian n (p+1) (fun y : R3 => f y * ⟪y, ev i⟫) :=
    hf.lower.bilinear h₂ (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨_,h₁.sub h₃,?_⟩
  filter_upwards [punctured_local_eq hg, eventually_norm_pos,
    invert_tendsto.eventually hf.smooth] with x hx hn he
  have hz := norm_pos_iff.mp hn
  have hfi := (he.differentiableAt (by simp)).hasFDerivAt.comp x
    ((invert_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hinv : DifferentiableAt ℝ (fun y : R3 => ‖y‖⁻¹) x :=
    (differentiableAt_id.norm ℝ hz).inv hn.ne'
  rw [dd,hx.fderiv_eq,show fderiv ℝ (compactPotential f) x = _ from
    (hfi.mul hinv.hasFDerivAt).fderiv]
  simp only [compactPotential,add_apply,smul_apply,smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, kelvinVelocity_eq hz, invNorm_fderiv hz]
  ring

theorem compactPotential_regular (hf : Completion.Estimate cartesian n p f) :
    ∀ᶠ x in 𝓝[≠] (0:R3), ContDiffAt ℝ n (compactPotential f) x := by
  filter_upwards [invert_tendsto.eventually hf.smooth, eventually_norm_pos] with x he hn
  have hz := norm_pos_iff.mp hn
  exact (he.comp x ((invert_smooth hz).of_le (by simp))).mul
    ((contDiffAt_id.norm ℝ hz).inv hn.ne')

theorem compactPotential_rough {R : ℝ} (hf : Completion.Estimate cartesian 5 (-1) f)
    (h : ∀ x ∈ punct R, ContDiffAt ℝ 5 (compactPotential f) x) :
    Rough R (compactPotential f) := by
  have h₀ : Lift 5 (-1) (compactPotential f) := ⟨f,hf,EventuallyEq.rfl⟩
  refine ⟨fun x hx => ((h x hx).of_le (by norm_num)).contDiffWithinAt,
    ?_,fun i => ?_,fun i j => ?_,fun i j k => ?_⟩
  · simpa using h₀.decay
  · simpa using (h₀.derivative i).decay
  · convert ((h₀.derivative j).derivative i).decay using 1; norm_num
  · convert (((h₀.derivative k).derivative j).derivative i).decay using 1; norm_num

/-- The covariant metric after Kelvin compactification in radial gauge. -/
noncomputable def compactMetric (γ : R3 → SpatialForm) (x : R3) : Ernst.Mat3 :=
  if x = 0 then 1 else Matrix.of fun i j => γ (invert x) (ev i) (ev j)

theorem compactMetric_apply (γ : R3 → SpatialForm) {x : R3} (hx : x ≠ 0) (i j : Fin 3) :
    compactMetric γ x i j = γ (invert x) (ev i) (ev j) := by
  simp [compactMetric, hx]

theorem flatForm_apply (i j : Fin 3) :
    flatForm (ev i) (ev j) = (1 : Ernst.Mat3) i j := by
  change ⟪ev i, ev j⟫ = _
  simp [ev, EuclideanSpace.inner_single_left, Matrix.one_apply]

variable {γ : R3 → SpatialForm}

private theorem component (h : Completion.Estimate cartesian n p γ) (i j : Fin 3) :
    Completion.Estimate cartesian n p (fun y => γ y (ev i) (ev j)) := by
  simpa only [add_zero] using (h.clm_apply (Completion.Estimate.const cartesian n (ev i))).clm_apply
    (Completion.Estimate.const cartesian n (ev j))

theorem compactMetric_regular (h : Completion.Estimate cartesian n p γ) :
    ∀ᶠ x in 𝓝[≠] (0:R3), ∀ i j, ContDiffAt ℝ n (fun y => compactMetric γ y i j) x := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [invert_tendsto.eventually (component h i j).smooth, eventually_norm_pos]
    with x he hn
  have hz := norm_pos_iff.mp hn
  apply (he.comp x ((invert_smooth hz).of_le (by simp))).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with y hy
  exact compactMetric_apply γ hy i j

theorem compactMetric_value (h : Completion.Estimate cartesian n (-(3/2))
    (fun y => γ y - flatForm)) (i j : Fin 3) :
    Decay (3/2) (fun x => compactMetric γ x i j - (1:Ernst.Mat3) i j) := by
  have hd := decay_inversion (component h i j).growth
  rw [neg_neg] at hd
  apply hd.congr
  filter_upwards [eventually_norm_pos] with x hx
  rw [compactMetric_apply γ (norm_pos_iff.mp hx), ← flatForm_apply]
  rfl

theorem compactMetric_first (h : Completion.Estimate cartesian (n+1) (-(3/2))
    (fun y => γ y - flatForm)) (a i j : Fin 3) :
    Decay (1/2) (dd a (fun x => compactMetric γ x i j)) := by
  have hg := component h i j
  have hd := decay_inversion (derivative_estimate hg a).growth
  rw [show -(-(3/2)+1:ℝ) = 1/2 by norm_num] at hd
  apply hd.congr
  filter_upwards [invert_tendsto.eventually hg.smooth, eventually_norm_pos] with x he hn
  have hz := norm_pos_iff.mp hn
  let k := fun y => (γ y - flatForm) (ev i) (ev j)
  have hc := ((he.differentiableAt (by simp)).hasFDerivAt.comp x
    ((invert_smooth hz).differentiableAt (by simp)).hasFDerivAt).add_const
      (flatForm (ev i) (ev j))
  have heq : (fun y => compactMetric γ y i j) =ᶠ[𝓝 x]
      (fun y => k (invert y) + flatForm (ev i) (ev j)) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    simp [compactMetric_apply γ hy, k]
  rw [dd, heq.fderiv_eq, show fderiv ℝ (fun y => k (invert y) + flatForm (ev i) (ev j)) x = _
    from hc.fderiv, ContinuousLinearMap.comp_apply, kelvinVelocity_eq hz]

open Matrix

theorem compactMetric_posDef (h : Completion.Estimate cartesian n (-(3/2))
    (fun y => γ y - flatForm)) (hs : ∀ᶠ y in infinity, ∀ v w, γ y v w = γ y w v) :
    ∀ᶠ x in 𝓝[≠] (0:R3), (compactMetric γ x).PosDef := by
  have hb : ∀ᶠ x in 𝓝[≠] (0:R3), ∀ i j, |compactMetric γ x i j - (1:Ernst.Mat3) i j| ≤ 1/6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := ((compactMetric_value h i j).tendsto_zero (by norm_num)).abs
    exact (ht.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/6))).mono fun _ e => e.le
  filter_upwards [hb,invert_tendsto.eventually hs,eventually_norm_pos] with x he hsym hn
  apply posDef_of_near_one _ he
  ext i j
  rw [transpose_apply, compactMetric_apply γ (norm_pos_iff.mp hn),
    compactMetric_apply γ (norm_pos_iff.mp hn), hsym]

theorem compactMetric_radial (hs : ∀ᶠ y in infinity, ∀ v w, γ y v w = γ y w v)
    (hr : ∀ᶠ y in infinity, ∀ v, γ y y v = ⟪y,v⟫) :
    ∀ᶠ x in 𝓝[≠] (0:R3), compactMetric γ x *ᵥ Ernst.vec x = Ernst.vec x := by
  filter_upwards [invert_tendsto.eventually hs,invert_tendsto.eventually hr,eventually_norm_pos]
    with x hsym he hn
  have hx : (∑ i : Fin 3, x i • ev i) = x := by
    ext j
    simp [ev, Pi.single_apply]
  have hrx (v : R3) : γ (invert x) x v = ⟪x,v⟫ := by
    have ka := he v
    conv_lhs at ka => arg 1; arg 2; rw [invert]
    conv_rhs at ka => arg 2; rw [invert]
    rw [map_smul,smul_apply,smul_eq_mul,real_inner_smul_left] at ka
    exact mul_left_cancel₀ (by positivity) ka
  funext i
  simp only [Matrix.mulVec,dotProduct,compactMetric_apply γ (norm_pos_iff.mp hn),Ernst.vec]
  calc
    _ = γ (invert x) (ev i) (∑ j, x j • ev j) := by simp [map_sum, mul_comm]
    _ = _ := by rw [hx,hsym,hrx]; simp [ev,EuclideanSpace.inner_single_right]

/-- Common punctured neighborhood for the transformed metric and both
potentials, including radial gauge and positivity. -/
structure KelvinBounds (R : ℝ) (G : Ernst.MetricField) (U : Ernst.Pair) : Prop where
  radius : 0 < R
  metric : Ernst.RoughMetric R G (fun y => (G y)⁻¹)
  potentials : ∀ k, Rough R (U k)
  smoothMetric : ∀ y ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun z => G z i j) y
  smoothPotential : ∀ y ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) y
  positive : ∀ y ∈ punct R, (G y).PosDef
  radial : ∀ y ∈ punct R, G y *ᵥ Ernst.vec y = Ernst.vec y

variable {Z : Ernst.Pair}

theorem kelvin_bounds (h : Completion.Estimate cartesian 5 (-(3/2)) (fun y => γ y - flatForm))
    (hs : ∀ᶠ y in infinity, ∀ v w, γ y v w = γ y w v)
    (hr : ∀ᶠ y in infinity, ∀ v, γ y y v = ⟪y,v⟫)
    (hz : ∀ k, Completion.Estimate cartesian 5 (-1) (Z k)) :
    ∃ R, KelvinBounds R (compactMetric γ) (fun k => compactPotential (Z k)) := by
  have hu : ∀ᶠ y in 𝓝[≠] (0:R3), ∀ k, ContDiffAt ℝ 5 (compactPotential (Z k)) y :=
    eventually_all.mpr fun k => compactPotential_regular (hz k)
  have hg := compactMetric_regular (h.of_difference (by norm_num))
  obtain ⟨R,hR,he⟩ := punct_of_eventually
    (hg.and (hu.and ((compactMetric_posDef h hs).and (compactMetric_radial hs hr))))
  refine ⟨R,hR, ⟨?_,?_,compactMetric_value h, compactMetric_first (n:=4) h⟩,
    fun k => compactPotential_rough (hz k) (fun x hx => (he x hx).2.1 k),
    fun x hx => (he x hx).1, fun x hx => (he x hx).2.1,
    fun x hx => (he x hx).2.2.1, fun x hx => (he x hx).2.2.2⟩
  · exact fun i j x hx => (((he x hx).1 i j).of_le (by norm_num)).contDiffWithinAt
  · exact fun x hx => Matrix.mul_nonsing_inv _ (he x hx).2.2.1.det_pos.ne'.isUnit

/-- The analytic input to the compactified system from the original
unstraightened end. -/
theorem straightened_kelvin_bounds
    (h : Completion.Estimate cartesian 7 (-(3/2)) (fun y => γ y - flatForm))
    (hs : ∀ᶠ y in infinity, ∀ v w, γ y v w = γ y w v)
    (hz : ∀ k, Completion.Estimate cartesian 7 (-1) (Z k)) :
    ∃ w R, Straightens 6 (exteriorConnection γ) w ∧
      KelvinBounds R (compactMetric (pullForm γ (displaced w)))
        (fun k => compactPotential (fun y => Z k (displaced w y))) := by
  obtain ⟨w,hw,_,hg,hr,_⟩ := cartesian_straightening h hs (hz 0)
  have he : ∀ᶠ y in infinity, ∀ v u, pullForm γ (displaced w) y v u =
      pullForm γ (displaced w) y u v := by
    filter_upwards [hw.sends.eventually hs] with y hy
    intro v u
    rw [pullForm_apply,pullForm_apply,hy]
  obtain ⟨R,hR⟩ := kelvin_bounds (Z := fun k y => Z k (displaced w y)) hg he hr
    (fun k => hw.compose (by decide) (by norm_num) ((hz k).of_le (by decide)))
  exact ⟨w,R,hw,hR⟩

theorem KelvinBounds.restrict {R r : ℝ} {G : Ernst.MetricField} {U : Ernst.Pair}
    (h : KelvinBounds R G U) (hr : 0 < r) (hle : r ≤ R) :
    KelvinBounds r G U := by
  have hs : (punct r : Set R3) ⊆ punct R := fun x hx => ⟨ball_subset_ball hle hx.1,hx.2⟩
  exact ⟨hr,
    ⟨fun i j => (h.metric.regular i j).mono hs, fun x hx => h.metric.inverse x (hs hx),
      h.metric.value,h.metric.first⟩,
    fun k => { h.potentials k with regular := (h.potentials k).regular.mono hs },
    fun y hy => h.smoothMetric y (hs hy), fun y hy => h.smoothPotential y (hs hy),
    fun y hy => h.positive y (hs hy), fun y hy => h.radial y (hs hy)⟩

end StationaryEnds.Completion.Coupled
