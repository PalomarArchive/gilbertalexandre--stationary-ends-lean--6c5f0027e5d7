module

public import StationaryEnds.RiemannianAppendix.DetectionTheory

/-!
# Curvature quantization suffices at collapse

Before assigning a genus to any surface, bound the total absolute
curvature directly by its tube volume. Thus the only topological
input needed for this step is a gap at zero for the integral.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

def CurvatureGap (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :=
  ∀ {R a D w : ℝ} {T : RegularCut o R a D w} {P : Side T.core},
    MetricFace C Φ μ P → ∀ A : FaceAtlas Φ P,
      |∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g| < 4 * π →
        (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g) = 0

namespace MetricFace

variable {L : ℝ} (hb : T.Bounds C Φ L) (hD : 0 < D) (hL : 0 < L)
include B hb hD hL

theorem intrinsic_bound (z : FaceAtlas.face Φ P) :
    |FaceAtlas.intrinsic T C Φ z.val| ≤ secBound D w L := by
  have hx : Φ z.val ∈ frontier T.core := P.frontier_subset (T.closed B.scale) z.property
  have hs : z.val ∈ T.strip Φ := by
    simpa using GradientFlow.face_strip (Φ := Φ) B.scale B.regular hx
  let m := T.metricHessian C Φ (Φ z.val)
  have hh := hb.hessian _ hs
  have hnorm : |m 0 0 * m 1 1 - m 0 1 ^ 2| ≤ 2 * L^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_pow]
    have h₁ := mul_le_mul (hh 0 0) (hh 1 1) (abs_nonneg _) hL.le
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hh 0 1) 2
    unfold m
    linarith
  rw [FaceAtlas.intrinsic_eq B.F B.scale B.regular hx,B.F.curvature_eq B.scale hs]
  refine (abs_add_le _ _).trans (add_le_add (hb.ambient _ hs) ?_)
  rw [abs_div,abs_of_nonneg (sq_nonneg (T.q (Φ z.val))),div_eq_mul_one_div]
  exact mul_le_mul hnorm (Collars.inverse_square B.regular hD hs) (by positivity) (by positivity)

theorem jacobian_bound {x : X} (hx : x ∈ frontier T.core) {s : ℝ} (hs : |s| ≤ width w) :
    volumeDensity D w L ≤ B.F.J x s := by
  let I := Icc (-width w) (width w)
  let f := fun s => log (B.F.J x s)
  have hd (t : ℝ) (ht : t ∈ I) :
      ∃ d : ℝ, HasDerivAt f d t ∧ ‖d‖ ≤ divBound D w L := by
    have hp := B.F.J_pos B.scale B.regular hx t
    have he := (B.F.evolve B.scale B.regular hx (abs_le.mpr ht)).log hp.ne'
    rw [mul_div_cancel_right₀ _ hp.ne'] at he
    refine ⟨_,he,?_⟩
    let y := B.F.Y.map (Φ.symm x,t)
    have hy : y ∈ T.strip Φ := B.F.orbit_strip B.scale B.regular hx (abs_le.mpr ht)
    let m := T.metricHessian C Φ (Φ y)
    have hh := hb.hessian _ hy
    have hnorm : |m 0 0 + m 1 1 - m 2 2| ≤ 3*L := by
      refine (abs_sub _ _).trans ?_
      unfold m
      linarith [abs_add_le (T.metricHessian C Φ (Φ y) 0 0)
        (T.metricHessian C Φ (Φ y) 1 1),hh 0 0,hh 1 1,hh 2 2]
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (T.q (B.F.H t x))),div_eq_mul_one_div]
    exact mul_le_mul hnorm (Collars.inverse_square B.regular hD hy) (by positivity) (by positivity)
  have hw := B.regular
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (width_pos hw).le)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).choose_spec.1.differentiableAt)
    (fun t ht => by rw [(hd t ht).choose_spec.1.deriv]; exact (hd t ht).choose_spec.2)
    (abs_le.mp hs) h₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,zero_sub,abs_neg] at hh
  have hd' : 0 ≤ divBound D w L := by unfold divBound; positivity
  have hb' : f 0 - f s ≤ divBound D w L * width w :=
    (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hs hd'))
  have he := Real.exp_le_exp.mpr hb'
  unfold f at he
  have hp := B.F.J_pos B.scale hw hx s
  rw [Real.exp_sub,Real.exp_log (B.F.J_pos B.scale hw hx 0),
    Real.exp_log hp,B.F.J_zero] at he
  have hq : 0 < T.q x := by simpa using B.F.q_positive _ (GradientFlow.face_strip B.scale hw hx)
  have hg : T.q x ≤ L := by
    simpa using hb.grad _ (GradientFlow.face_strip B.scale hw hx)
  unfold volumeDensity
  rw [← div_div,div_le_iff₀ (by positivity),mul_comm]
  exact (one_div_le_one_div_of_le hq hg).trans ((div_le_iff₀ hp).mp he)


variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

theorem tube_bound :
    areaFactor D w L * (A.area g).real univ ≤ μ.real (ball o (2*R)) / R^3 := by
  have := A.finite_area C.smooth.continuous
  have : IsFiniteMeasure (A.product g) := by unfold FaceAtlas.product; infer_instance
  have he : ∀ᵐ z ∂A.product g, z.1 ∈ Icc (-width w) (width w) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hi := integral_mono_ae (integrable_const (volumeDensity D w L))
    (A.integrable B.F B.scale B.regular) (he.mono fun z hz =>
      B.jacobian_bound hb hD hL (P.frontier_subset (T.closed B.scale) z.2.property) (abs_le.mpr hz))
  have hR := B.scale
  have hw := width_pos B.regular
  rw [integral_const,smul_eq_mul,← A.volume_formula B.F B.scale B.regular B.physical,
    FaceAtlas.product,← univ_prod_univ,measureReal_prod_prod,Measure.real,
    Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)] at hi
  refine le_trans (le_of_eq ?_) (hi.trans (div_le_div_of_nonneg_right (measureReal_mono
    (B.F.toFlow.tube_outer B.regular hR P) measure_ball_lt_top.ne) (by positivity)))
  unfold areaFactor
  ring

theorem gauss_bonnet (h : CurvatureGap C Φ μ o)
    (hs : μ.real (ball o (2*R)) / R^3 < areaFactor D w L * (4*π / secBound D w L)) :
    A.GaussBonnet C := by
  have := A.finite_area C.smooth.continuous
  have hm : ∀ᵐ x : FaceAtlas.face Φ P ∂A.area g,
      ‖FaceAtlas.intrinsic T C Φ x.val‖ ≤ secBound D w L :=
    Eventually.of_forall fun x => by rw [norm_eq_abs]; exact B.intrinsic_bound hb hD hL x
  have he := norm_integral_le_of_norm_le_const hm
  rw [Real.norm_eq_abs] at he
  have hi := lt_of_mul_lt_mul_left ((B.tube_bound A hb hD hL).trans_lt hs)
    (areaFactor_pos B.regular hL _).le
  have hz := h B A (he.trans_lt (by
    have hv := (lt_div_iff₀ (secBound_pos hL D w)).mp hi
    simpa [mul_comm] using hv))
  exact ⟨1,by rw [hz]; norm_num⟩

end MetricFace
end Cut

end StationaryEnds.RiemannianAppendix
