module

public import StationaryEnds.RiemannianAppendix.CalibrationRoutes

/-!
# Subtracting the normal differential at a fixed boundary point

A single constant multiple of the defining function removes the
normal part of the phase covector at one point. The full differential
of this modified phase then varies slowly along the small torus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection MetricConnection.Horizontal

namespace Derivatives

variable {g : E3 → Bil3} (C : MetricConnection g) {u : E3 → ℝ} {x v : E3}
    {z : State} {i j k : Index}


theorem adapted_bilinear {f : E3 → ℝ} {A : ℝ}
    (hm : ∀ i j, |C.components f x i j| ≤ A) (v w : E3) :
    |C.hessian f x v w| ≤ 9*A * normAt g (x,v) * normAt g (x,w) := by
  obtain ⟨v,rfl⟩ := frame_onto (C.adapted_ortho f x) v
  obtain ⟨w,rfl⟩ := frame_onto (C.adapted_ortho f x) w
  have hv (i : Fin 3) : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
  have hw (i : Fin 3) : |w i| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le w i
  simp only [normAt,frame_pairing (C.adapted_ortho f x),real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  conv_lhs => rw [← axes.sum_repr v,← axes.sum_repr w]
  have hr (z : E3) (i : Fin 3) : axes.repr z i = z i := by simp [axes]
  simp only [hessian,hr,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖w‖ * (‖v‖ * A) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (hw _) (mul_le_mul (hv _) (hm _ _) (abs_nonneg _) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    _ = _ := by simp; ring

variable {d : Stokes.Form E3} {f : E3 → ℝ} {b : ℝ}

def tilt (d : Stokes.Form E3) (f : E3 → ℝ) (b : ℝ) : Stokes.Form E3 := d - b • fderiv ℝ f

def tilted (u f : E3 → ℝ) (b : ℝ) := fun x => u x - b * f x

theorem tilt_lift (hu : Spin.Representative d x u) (hf : ContDiffAt ℝ ∞ f x) (b : ℝ) :
    Spin.Representative (tilt d f b) x (tilted u f b) := by
  refine ⟨hu.1.sub (contDiffAt_const.mul hf),?_⟩
  have hl {q : E3 → ℝ} (h : ContDiffAt ℝ ∞ q x) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q y :=
    ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h' => h'.differentiableAt one_ne_zero
  filter_upwards [hu.2,hl hu.1,hl hf] with y he hy hz
  unfold tilted
  rw [fderiv_fun_sub hy (hz.const_mul b),fderiv_const_mul hz,he]
  rfl

theorem tilted_hessian (hu : ContDiffAt ℝ ∞ u x) (hf : ContDiffAt ℝ ∞ f x)
    (v w : E3) : C.hessian (tilted u f b) x v w =
      C.hessian u x v w - b * C.hessian f x v w := by
  have he := tilt_lift (d := fderiv ℝ u) ⟨hu,EventuallyEq.rfl⟩ hf b
  have hu' := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hf' := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [C.hessian_eq he.1,C.hessian_eq hu,C.hessian_eq hf,he.2.fderiv_eq,he.2.eq_of_nhds,
    tilt,fderiv_sub hu' (hf'.const_smul b),fderiv_const_smul hf']
  simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

def ratio (d : Stokes.Form E3) (f : E3 → ℝ) (x : E3) :=
  d x (C.axis f x 2) / Real.sqrt (C.gradientSq f x)

theorem tilted_gradient (h : Spin.Representative d x u) (hf : ContDiffAt ℝ ∞ f x)
    (hp : 0 < C.gradientSq f x) :
    Real.sqrt (C.gradientSq (tilted u f (ratio C d f x)) x) = Surface.gradNorm C f u x := by
  have he := tilt_lift h hf (ratio C d f x)
  rw [C.gradientSq_frame _ _ (C.adapted_ortho f x),he.2.eq_of_nhds,Surface.gradNorm]
  simp only [Fin.sum_univ_three,tilt,Pi.sub_apply,Pi.smul_apply,sub_apply,smul_apply,
    smul_eq_mul,← h.2.eq_of_nhds]
  change Real.sqrt (((fderiv ℝ u x (C.axis f x 0) - _ * fderiv ℝ f x (C.axis f x 0)) ^ 2 +
      (fderiv ℝ u x (C.axis f x 1) - _ * fderiv ℝ f x (C.axis f x 1)) ^ 2) +
      (fderiv ℝ u x (C.axis f x 2) - _ * fderiv ℝ f x (C.axis f x 2)) ^ 2) = _
  simp [← C.gradient_pair f,C.normal_pair,ratio,← h.2.eq_of_nhds,div_mul_cancel₀ _
    (Real.sqrt_pos.mpr hp).ne']

theorem threshold_hessian (hf : ContDiffAt ℝ ∞ f x) (t : ℝ) (v w : E3) :
    C.hessian (fun y => t - f y) x v w = -C.hessian f x v w := by
  have he := tilted_hessian C (u := fun _ => t) (b := 1) contDiffAt_const hf v w
  rw [C.hessian_eq (f := fun _ => t) contDiffAt_const] at he
  unfold tilted at he
  simpa [fderiv_const] using he

theorem threshold_gradient (f : E3 → ℝ) (t : ℝ) (x : E3) :
    C.gradientSq (fun y => t - f y) x = C.gradientSq f x := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  rw [C.gradientSq_frame _ _ hW,C.gradientSq_frame _ _ hW]
  simp only [fderiv_const_sub,neg_apply,neg_sq]

theorem phase_pair (u : E3 → ℝ) (x v : E3) :
    |fderiv ℝ u x v| ≤ Real.sqrt (C.gradientSq u x) * normAt g (x,v) := by
  rw [← C.gradient_pair,normAt,gradientSq,← Real.sqrt_mul (C.nonneg x _),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (C.cauchy _ _ _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {R a D w L M : ℝ}
    {T : RegularCut o R a D w} {P : Side T.core}
    {C} (B : MetricFace C Φ μ P)

def threshold (T : RegularCut o R a D w) (Φ : E3 ≃ₜ X) := fun y => T.t - T.pull Φ y

include B in
theorem face_in_strip (hx : Φ x ∈ frontier P.U) : x ∈ T.strip Φ := by
  simpa using GradientFlow.face_strip (Φ := Φ) B.scale B.regular
    (P.frontier_subset (T.closed B.scale) hx)

include B in
theorem threshold_zero (hx : Φ x ∈ frontier P.U) : threshold T Φ x = 0 :=
  sub_eq_zero.mpr (T.boundary B.scale (P.frontier_subset (T.closed B.scale) hx)).symm

include B in
theorem threshold_smooth (hx : Φ x ∈ frontier P.U) :
    ContDiffAt ℝ ∞ (threshold T Φ) x := contDiffAt_const.sub (B.F.regular _ (face_in_strip B hx))

include B in
theorem threshold_positive (hx : Φ x ∈ frontier P.U) :
    0 < C.gradientSq (threshold T Φ) x := by
  unfold threshold
  rw [threshold_gradient]
  exact B.F.positive _ (face_in_strip B hx)

include B in
theorem threshold_hessian_bound (hb : T.Bounds C Φ L) (hx : Φ x ∈ frontier P.U)
    (v w' : E3) :
    |C.hessian (threshold T Φ) x v w'| ≤
      9*(L/R^2) * normAt g (x,v) * normAt g (x,w') := by
  have h := face_in_strip B hx
  unfold threshold
  rw [threshold_hessian C (B.F.regular _ h),abs_neg]
  refine adapted_bilinear C (f := T.pull Φ) ?_ v w'
  intro i j
  have he := hb.hessian x h i j
  have hR := B.scale
  rw [RegularCut.metricHessian,Φ.symm_apply_apply,abs_mul,
    abs_of_pos (by positivity : 0 < R^2)] at he
  exact (le_div_iff₀' (by positivity)).mpr he

include B in
theorem ratio_bound (hD : 0 < D) (hx : Φ x ∈ frontier P.U)
    (h : Spin.Representative d x u) (H : Bounds C u x M R) :
    |ratio C d (threshold T Φ) x| ≤ M * R * (10*D/w) := by
  let k := threshold T Φ
  have hs := face_in_strip B hx
  have hR := B.scale
  have ht := (Collars.gradient (C := T) B.regular hD (x := Φ x) hs).2
  rw [B.F.grad x hs] at ht
  have he : 1 / Real.sqrt (C.gradientSq k x) ≤ R * (10*D/w) := by
    unfold k threshold
    rw [threshold_gradient]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hR.le)
    exact le_of_eq (by field_simp)
  have hm := H.differential (C.axis k x 2)
  rw [axis_norm,mul_one,h.2.eq_of_nhds] at hm
  rw [ratio,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_one_div,mul_assoc]
  exact mul_le_mul hm he (by positivity) ((abs_nonneg _).trans hm)

def speedFactor (D w L : ℝ) := 1 + 9 * L * (10*D/w)

theorem speedFactor_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < speedFactor D w L := by unfold speedFactor; positivity

include B in
theorem tilted_bound (hb : T.Bounds C Φ L)
    (hb' : |b| ≤ M * R * (10*D/w)) (hx : Φ x ∈ frontier P.U)
    (H : Bounds C u x M R) (v y : E3) :
    |C.hessian (tilted u (threshold T Φ) b) x v y| ≤
      speedFactor D w L * M / R * normAt g (x,v) * normAt g (x,y) := by
  have hR := B.scale
  have h₁ := H.hessian v y
  have h₂ := threshold_hessian_bound B hb hx v y
  have h₃ := mul_le_mul hb' h₂ (abs_nonneg _) ((abs_nonneg _).trans hb')
  rw [tilted_hessian C H.smooth (threshold_smooth B hx)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ h₃).trans_eq (by unfold speedFactor; field_simp)

include B in
theorem tilted_speed_bound (hb : T.Bounds C Φ L)
    (hb' : |b| ≤ M * R * (10*D/w)) (hx : Φ x ∈ frontier P.U)
    (h : Spin.Representative d x u) (H : Bounds C u x M R) {δ : ℝ} (hδ : 0 < δ)
    (v : E3) :
    |fderiv ℝ (speed C (tilt d (threshold T Φ) b) δ) x v| ≤
      speedFactor D w L * M / R * normAt g (x,v) := by
  have he := tilt_lift h (threshold_smooth B hx) b
  have hh := (derivative_bound C he hδ v).trans (tilted_bound B hb hb' hx H _ _)
  rwa [axis_norm,mul_one] at hh
end Derivatives

end StationaryEnds.RiemannianAppendix.Cut.Calibration
