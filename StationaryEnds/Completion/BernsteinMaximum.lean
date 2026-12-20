module

public import StationaryEnds.Completion.DirichletProblem

/-!
# Maximum principle near the identity

Directional second derivative tests at an interior maximum yield a
pointwise maximum principle for nondivergence operators in three dimensions.
The same matrix bound controls the gradient terms of the Bernstein estimate.
-/

@[expose] public section

namespace StationaryEnds.Completion.Bernstein

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ContDiff


abbrev Scalar := R3 → ℝ
abbrev Coeff := Fin 3 → Fin 3 → Scalar
abbrev Vector (ι : Type) := ι → Scalar

/-- A pointwise neighborhood of the identity. No symmetry is needed. -/
def Near (a : Coeff) (x : R3) : Prop :=
  ∀ i j, |a i j x - kd i j| ≤ 1/12

variable {a : Coeff} {x : R3}

theorem Near.bound (ha : Near a x) (i j : Fin 3) : |a i j x| ≤ 2 := by
  have h := abs_le.mp (ha i j)
  unfold kd at h
  split at h <;> rw [abs_le] <;> constructor <;> linarith

theorem Near.trace (ha : Near a x) (b : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j, 2 * |b i j| ≤ b i i + b j j) :
    (3/4 : ℝ) * ∑ i, b i i ≤ ∑ i, ∑ j, a i j x * b i j := by
  calc
    _ = ∑ i, ∑ j, (kd i j * b i j - (b i i + b j j)/24) := by
      simp [Finset.sum_sub_distrib,kd,ite_mul,← Finset.sum_div,Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      have hh : -((a i j x - kd i j)*b i j) ≤ 1/12 * |b i j| := (neg_le_abs ((a i j x - kd i j)*b i j)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _))
      linarith [h i j]

/-- Test the second derivative at a local maximum in every direction. -/
theorem directional_nonpos {f : Scalar} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) (v : R3) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let c := fun t : ℝ => x + t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hc0 : c 0 = x := by simp [c]
  have hx : ContDiffAt ℝ 2 f (c 0) := by rwa [hc0]
  have hmax : IsLocalMax f (c 0) := by rwa [hc0]
  refine second_deriv_nonpos (g := (fun y => fderiv ℝ f y v) ∘ c)
    (hmax.comp_continuous (hc 0).continuousAt) ?_ ?_
  · filter_upwards [(hc 0).continuousAt.eventually (hx.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hd := (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (c 0) :=
    hd.clm_apply (differentiableAt_const _)
  convert hg.hasFDerivAt.comp_hasDerivAt 0 (hc 0) using 1
  rw [fderiv_apply_const_eq hd, hc0]

theorem Near.maximum (ha : Near a x) {f : Scalar} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) : opA a f x ≤ 0 := by
  let b := fun i j => -(dd i (dd j f) x)
  have hb (i j : Fin 3) : 2 * |b i j| ≤ b i i + b j j := by
    have h₁ := directional_nonpos hf hm (ev i + ev j)
    have h₂ := directional_nonpos hf hm (ev i - ev j)
    simp only [map_add,map_sub,add_apply,sub_apply,
      ← dd_dd_eq hf, dd_comm hf j i] at h₁ h₂
    rw [show 2 * |b i j| = |2 * b i j| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
      abs_le]
    unfold b
    constructor <;> linarith
  have hp (i : Fin 3) : 0 ≤ b i i := by linarith [hb i i,abs_nonneg (b i i)]
  have ht := (show (0:ℝ) ≤ 3/4 * ∑ i, b i i from mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => hp i)).trans (ha.trace b hb)
  simpa only [b,mul_neg,Finset.sum_neg_distrib,neg_nonneg,opA] using ht

theorem diff {f : Scalar} (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x := h.differentiableAt (by simp)

theorem eventually_diff {f : Scalar} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ hy => hy.differentiableAt (by simp)

theorem smooth_dd {f : Scalar} (h : ContDiffAt ℝ ∞ f x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (dd i f) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem dd_eq {f g : Scalar} (he : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    dd i f x = dd i g x := by rw [dd,dd,he.fderiv_eq]

theorem dd_sum {ι : Type} [Fintype ι] {f : Vector ι}
    (h : ∀ k, DifferentiableAt ℝ (f k) x) (i : Fin 3) :
    dd i (fun y => ∑ k, f k y) x = ∑ k, dd i (f k) x := by
  simp only [dd, fderiv_fun_sum (A:=f) fun k _ => h k,sum_apply]

theorem dd_add {f g : Scalar} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dd i (fun y => f y + g y) x = dd i f x + dd i g x := by
  rw [dd, fderiv_fun_add hf hg, add_apply]
  rfl

theorem dd2_mul {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (i j : Fin 3) :
    dd i (dd j (fun y => f y * g y)) x =
    f x * dd i (dd j g) x + dd i (dd j f) x * g x +
      dd i f x * dd j g x + dd j f x * dd i g x := by
  have he : dd j (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y * dd j g y + dd j f y * g y := by
    filter_upwards [eventually_diff hf,eventually_diff hg] with y h₁ h₂
    exact dd_mul h₁ h₂ j
  have h₁ := diff (smooth_dd hf j)
  have h₂ := diff (smooth_dd hg j)
  rw [dd_eq he i,dd_add ((diff hf).fun_mul h₂) (h₁.fun_mul (diff hg)),
    dd_mul (diff hf) h₂, dd_mul h₁ (diff hg)]
  ring

theorem dd2_add {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (i j : Fin 3) :
    dd i (dd j (fun y => f y + g y)) x =
    dd i (dd j f) x + dd i (dd j g) x := by
  have he : dd j (fun y => f y + g y) =ᶠ[𝓝 x] fun y => dd j f y + dd j g y := by
    filter_upwards [eventually_diff hf,eventually_diff hg] with y h₁ h₂
    exact dd_add h₁ h₂ j
  rw [dd_eq he i,dd_add (diff (smooth_dd hf j)) (diff (smooth_dd hg j))]

theorem dd2_sum {ι : Type} [Fintype ι] {f : Vector ι}
    (h : ∀ k, ContDiffAt ℝ ∞ (f k) x) (i j : Fin 3) :
    dd i (dd j (fun y => ∑ k, f k y)) x = ∑ k, dd i (dd j (f k)) x := by
  have he : dd j (fun y => ∑ k, f k y) =ᶠ[𝓝 x] fun y => ∑ k, dd j (f k) y := by
    filter_upwards [eventually_all.mpr fun k => eventually_diff (h k)] with y hy
    exact dd_sum hy j
  exact (dd_eq he i).trans (dd_sum (f := fun k => dd j (f k))
    (fun k => diff (smooth_dd (h k) j)) i)

theorem op_add {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (a : Coeff) :
    opA a (fun y => f y + g y) x = opA a f x + opA a g x := by
  simp only [opA,dd2_add hf hg,mul_add,Finset.sum_add_distrib]

theorem op_mul {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (a : Coeff) :
    opA a (fun y => f y * g y) x = f x * opA a g x + opA a f x * g x +
      ∑ i, ∑ j, a i j x * (dd i f x * dd j g x + dd j f x * dd i g x) := by
  simp only [opA,dd2_mul hf hg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem op_scale {f : Scalar} (hf : ContDiffAt ℝ ∞ f x) (a : Coeff) (c : ℝ) :
    opA a (fun y => c * f y) x = c * opA a f x := by
  rw [op_mul (f := fun _ => c) contDiffAt_const hf a]
  simp [dd_const,opA]

theorem op_sum {ι : Type} [Fintype ι] {f : Vector ι}
    (h : ∀ k, ContDiffAt ℝ ∞ (f k) x) (a : Coeff) :
    opA a (fun y => ∑ k, f k y) x = ∑ k, opA a (f k) x := by
  simp only [opA,dd2_sum h,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end StationaryEnds.Completion.Bernstein
