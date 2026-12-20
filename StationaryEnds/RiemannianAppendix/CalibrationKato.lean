module

public import StationaryEnds.RiemannianAppendix.CalibrationNormalBounds
public import StationaryEnds.RiemannianAppendix.HorizontalProduct

/-!
# A regularized Kato identity

The nonnegative excess of the squared Hessian over the derivative
of the speed controls both tangential principal curvatures. Keeping
the third derivatives explicit avoids any harmonicity assumption.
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


variable {d : Stokes.Form E3} {δ : ℝ}

def speedSq (d : Stokes.Form E3) (x : E3) := d x ((C.musical x).symm (d x))

def speed (d : Stokes.Form E3) (δ : ℝ) (x : E3) := Real.sqrt (speedSq C d x + δ^2)

theorem speedSq_eq (h : Spin.Representative d x u) :
    speedSq C d =ᶠ[𝓝 x] C.gradientSq u := by
  filter_upwards [h.2] with y hy
  rw [speedSq,←hy,←C.gradientPair_self]
  rfl

theorem speed_pos (h : Spin.Representative d x u) (hδ : 0 < δ) :
    0 < speed C d δ x := by
  rw [speed,(speedSq_eq C h).eq_of_nhds]
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (C.gradientSq_nonneg u x) (by positivity))

theorem speed_smooth (h : Spin.Representative d x u) (hδ : 0 < δ) :
    ContDiffAt ℝ ∞ (speed C d δ) x := by
  have hs := (C.gradientSq_smooth h.1).congr_of_eventuallyEq (speedSq_eq C h)
  exact (hs.add contDiffAt_const).sqrt
    (Real.sqrt_pos.1 (speed_pos C h hδ)).ne'

theorem speed_ge (h : Spin.Representative d x u) (δ : ℝ) :
    Real.sqrt (C.gradientSq u x) ≤ speed C d δ x := by
  rw [speed,(speedSq_eq C h).eq_of_nhds]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))

theorem speed_identity (h : Spin.Representative d x u) (δ : ℝ) :
    (fun y => speed C d δ y ^ 2) =ᶠ[𝓝 x] fun y => C.gradientSq u y + δ^2 := by
  filter_upwards [speedSq_eq C h] with y hy
  rw [speed,hy,Real.sq_sqrt (add_nonneg (C.gradientSq_nonneg u y) (sq_nonneg _))]

theorem speed_derivative (h : Spin.Representative d x u) (hδ : 0 < δ) (v : E3) :
    speed C d δ x * fderiv ℝ (speed C d δ) x v =
      C.hessian u x v (C.gradient u x) := by
  have hs := (speed_smooth C h hδ).differentiableAt (by simp)
  have he := (speed_identity C h δ).fderiv_eq (𝕜 := ℝ)
  have hd := DFunLike.congr_fun he v
  simp only [sq,fderiv_fun_mul hs hs,add_apply,smul_apply,smul_eq_mul,fderiv_add_const,
    C.gradientSq_deriv h.1] at hd
  linarith

theorem derivative_bound (h : Spin.Representative d x u) (hδ : 0 < δ) (v : E3) :
    |fderiv ℝ (speed C d δ) x v| ≤ |C.hessian u x v (C.axis u x 2)| := by
  apply (mul_le_mul_iff_right₀ (speed_pos C h hδ)).mp
  have he := speed_derivative C h hδ v
  rw [C.normal,hessian,map_smul,smul_eq_mul] at he
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos (speed_pos C h hδ),abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ha
  rw [ha]
  exact mul_le_mul_of_nonneg_right (speed_ge C h δ) (abs_nonneg _)

theorem trace_congr {f h : Field} (hf : ContDiffAt ℝ ∞ f z)
    (hh : ContDiffAt ℝ ∞ h z) (hz : regular g z)
    (he : ∀ᶠ y in 𝓝 z, regular g y → f y = h y) :
    L C f z = L C h z := by
  have hl {p q : Field} (hp : ContDiffAt ℝ ∞ p z) (hq : ContDiffAt ℝ ∞ q z)
      (he : ∀ᶠ y in 𝓝 z, regular g y → p y = q y) : L C p z ≤ L C q z := by
    have hneg : ContDiffAt ℝ ∞ (fun y => -1 * q y) z := contDiffAt_const.mul hq
    have hm : ∀ᶠ y in 𝓝 z, regular g y → p y + -1 * q y ≤ p z + -1 * q z := by
      filter_upwards [he] with y hy hy'
      rw [hy hy',he.self_of_nhds hz]
      linarith
    have hn := L_nonpos C (hp.add hneg) hz hm
    rw [L_add C hp hneg,L_scale C (-1) hq] at hn
    linarith
  exact le_antisymm (hl hf hh he) (hl hh hf (he.mono fun y hy h' => (hy h').symm))

theorem adapted_H (h : ContDiffAt ℝ ∞ u x) (j : Index) :
    H C j (base u) (x,C.adapted u x) =
      if j = 2 then Real.sqrt (C.gradientSq u x) else 0 := by
  rw [H_base C j (h.differentiableAt (by simp))]
  exact (C.gradient_pair _ _ _).symm.trans (C.normal_pair _ _ _)

theorem kato_horizontal (h : Spin.Representative d z.1 u) (hδ : 0 < δ)
    (hz : regular g z) :
    speed C d δ z.1 * C.laplace (speed C d δ) z.1 + C.gradientSq (speed C d δ) z.1 =
      ∑ j, (H C j (base u) z * L C (H C j (base u)) z +
        ∑ i, (H C i (H C j (base u)) z)^2) := by
  have hs := speed_smooth C h hδ
  have hf := smooth_base (z := z) hs
  have hu (j : Index) := smooth_H C j (smooth_base (z := z) h.1)
  have ht : ContDiffAt ℝ ∞ (fun y => ∑ j, H C j (base u) y ^ 2) z :=
    ContDiffAt.sum fun j _ => (hu j).pow 2
  have he := trace_congr C (hf.pow 2) (ht.add (contDiffAt_const (c:=δ^2))) hz (by
    filter_upwards [continuous_fst.continuousAt.eventually (speed_identity C h δ),
      continuous_fst.continuousAt.eventually
        ((h.1.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy hy' hh
    change speed C d δ y.1 ^ 2 = _
    rw [hy,C.gradientSq_frame u _ hh]
    simp only [H_base C _ (z := y) (hy'.differentiableAt one_ne_zero),column])
  rw [L_square C hf,L_base C hs hz,L_add C ht contDiffAt_const,L_const,add_zero,
    L_sum C (f := fun j y => H C j (base u) y ^ 2) (fun j => (hu j).pow 2)] at he
  rw [C.gradientSq_frame _ _ hz]
  apply (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0))
  refine Eq.trans ?_ (Eq.trans he ?_)
  · simp only [H_base C _ (z := z) (hs.differentiableAt (by simp)),column,base]
    ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [L_square C (hu j)]; ring

def hessSquare (u : E3 → ℝ) (x : E3) (j : Index) := ∑ i, C.components u x i j ^ 2

def thirdTrace (u : E3 → ℝ) (x : E3) :=
  ∑ i, third C u x (C.axis u x i) (C.axis u x i) (C.axis u x 2)

/-- Exact Kato identity, with no harmonicity condition on the phase. -/
theorem speed_laplacian (h : Spin.Representative d x u) (hδ : 0 < δ) :
    speed C d δ x * C.laplace (speed C d δ) x + C.gradientSq (speed C d δ) x =
      Real.sqrt (C.gradientSq u x) * thirdTrace C u x +
        (hessSquare C u x 0 + hessSquare C u x 1 + hessSquare C u x 2) := by
  let z : State := (x,C.adapted u x)
  have hW : regular g z := C.adapted_ortho u x
  have hL (j : Index) : (∑ i, H C i (H C j (base u)) z ^ 2) = hessSquare C u x j :=
    Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (H_hessian C i j (z := z) h.1)
  have ht : L C (H C 2 (base u)) z = thirdTrace C u x :=
    Finset.sum_congr rfl fun i _ => H_third C (z := z) h.1 i i 2
  refine (kato_horizontal C (z := z) h hδ hW).trans ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [z,adapted_H C h.1,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte]
    rw [show L C (H C 2 (base u)) (x,C.adapted u x) = _ from ht]
  · simp only [hL,Fin.sum_univ_three]

theorem speed_gradient (h : Spin.Representative d x u) (hδ : 0 < δ) :
    C.gradientSq (speed C d δ) x ≤ hessSquare C u x 2 := by
  rw [C.gradientSq_frame _ _ (C.adapted_ortho u x)]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (derivative_bound C h hδ (C.axis u x i))

variable {M r K : ℝ} {C}

theorem Bounds.trace_bound (h : Bounds C u x M r) :
    |Derivatives.thirdTrace C u x| ≤ 3*M/r^2 := by
  have h₁ := h.trace _ (C.adapted_ortho u x)
  have he := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i
    (_ : i ∈ (Finset.univ : Finset Index)) => h₁ i 2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at he
  rw [mul_div_assoc]
  exact he

theorem axis_norm (C : MetricConnection g) (u : E3 → ℝ) (x : E3) (j : Index) :
    normAt g (x,C.axis u x j) = 1 := by
  rw [normAt,C.axis_pair,ite_eq_left rfl,Real.sqrt_one]

theorem Bounds.sqrt_bound (h : Bounds C u x M r) :
    Real.sqrt (C.gradientSq u x) ≤ M := by
  have hb := h.differential (C.axis u x 2)
  rwa [axis_norm,mul_one,← C.gradient_pair,C.normal_pair,ite_eq_left rfl,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb

theorem Bounds.speed_differential (h : Bounds C u x M r)
    (hu : Spin.Representative d x u) (hδ : 0 < δ) (v : E3) :
    |fderiv ℝ (speed C d δ) x v| ≤ M/r * normAt g (x,v) := by
  have h₁ := (derivative_bound C hu hδ v).trans (h.hessian _ _)
  rwa [axis_norm,mul_one] at h₁

theorem Curved.section_bound (hc : Curved C x K r) (u : E3 → ℝ) :
    |C.sectionCurvature u x| ≤ K/r^2 := by
  let v := C.curvature x (C.axis u x 0) (C.axis u x 1) (C.axis u x 1)
  have he := C.cauchy x v (C.axis u x 0)
  rw [C.axis_pair,ite_eq_left rfl,mul_one] at he
  refine le_trans ?_ (hc _ _ _ (axis_norm C u x 0) (axis_norm C u x 1) (axis_norm C u x 1))
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt he)

/-- Integrated against the physical density, the error term is controlled
by the inverse square moment of volume. -/
theorem Bounds.kato (h : Bounds C u x M r)
    (hu : Spin.Representative d x u) (hδ : 0 < δ) :
    hessSquare C u x 0 + hessSquare C u x 1 ≤
      speed C d δ x * (C.laplace (speed C d δ) x + 3*M/r^2) := by
  have hp := h.trace_bound
  have hb : Real.sqrt (C.gradientSq u x) * (-thirdTrace C u x) ≤
      speed C d δ x * (3*M/r^2) :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul (speed_ge C hu δ) hp (abs_nonneg _) (speed_pos C hu hδ).le)
  linarith [speed_laplacian C hu hδ,speed_gradient C hu hδ]

theorem Bounds.speed_nonneg (h : Bounds C u x M r)
    (hu : Spin.Representative d x u) (hδ : 0 < δ) :
    0 ≤ C.laplace (speed C d δ) x + 3*M/r^2 := by
  apply nonneg_of_mul_nonneg_right _ (speed_pos C hu hδ)
  refine le_trans ?_ (h.kato hu hδ)
  unfold hessSquare
  positivity

theorem Bounds.gauss (h : Bounds C u x M r) (hc : Curved C x K r)
    (h₀ : 0 < C.gradientSq u x) :
    Real.sqrt (C.gradientSq u x) * |C.levelCurvature u x| ≤
      (hessSquare C u x 0 + hessSquare C u x 1) / Real.sqrt (C.gradientSq u x) +
        K*M/r^2 := by
  have hdet : |C.components u x 0 0 * C.components u x 1 1 - C.components u x 0 1 ^ 2| ≤
      hessSquare C u x 0 + hessSquare C u x 1 := by
    simp only [hessSquare,Fin.sum_univ_three,abs_le]
    constructor <;> nlinarith [sq_nonneg (C.components u x 0 0 - C.components u x 1 1),
      sq_nonneg (C.components u x 0 0 + C.components u x 1 1),sq_nonneg (C.components u x 1 0),
      sq_nonneg (C.components u x 2 0),sq_nonneg (C.components u x 2 1)]
  have hq := hc.section_bound u
  have hp := Real.sqrt_pos.2 h₀
  unfold levelCurvature
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans ?_
  rw [mul_add,add_comm _ (K*M/r^2),abs_div,abs_of_pos h₀]
  apply add_le_add
  · exact (mul_le_mul h.sqrt_bound hq (abs_nonneg _) (hp.le.trans h.sqrt_bound)).trans_eq
      (by ring)
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet h₀.le) hp.le).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt h₀.le,mul_comm]

theorem upper_laplace (hu : Spin.Representative d x u) (hδ : 0 < δ)
    (h₀ : 0 < C.gradientSq u x) :
    C.laplace (speed C d δ) x ≤
      (Real.sqrt (C.gradientSq u x) * |thirdTrace C u x| +
        (hessSquare C u x 0 + hessSquare C u x 1 + hessSquare C u x 2)) /
          Real.sqrt (C.gradientSq u x) := by
  let B := Real.sqrt (C.gradientSq u x) * |thirdTrace C u x| +
    (hessSquare C u x 0 + hessSquare C u x 1 + hessSquare C u x 2)
  refine le_trans (b := B / speed C d δ x) ?_ ?_
  · rw [le_div_iff₀ (speed_pos C hu hδ),mul_comm]
    unfold B
    linarith [speed_laplacian C hu hδ,C.gradientSq_nonneg (speed C d δ) x,
      mul_le_mul_of_nonneg_left (le_abs_self (thirdTrace C u x))
        (Real.sqrt_nonneg (C.gradientSq u x))]
  · exact div_le_div_of_nonneg_left (by unfold B hessSquare; positivity)
      (Real.sqrt_pos.mpr h₀) (speed_ge C hu δ)
end Derivatives

end StationaryEnds.RiemannianAppendix.Cut.Calibration
