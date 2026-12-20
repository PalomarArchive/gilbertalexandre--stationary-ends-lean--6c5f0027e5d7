module

public import StationaryEnds.Completion.BernsteinMaximum

/-!
# Interior gradient estimate for systems

We maximize the sum of a weighted gradient energy and a multiple of
the field energy. The weight vanishes on the sphere. At an interior
maximum, the principal operator controls both energies by coercivity
and the two residual bounds. The constants are independent of the field.
-/

@[expose] public section

namespace StationaryEnds.Completion.Bernstein

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ContDiff


variable {ι : Type}

/-- The array of coordinate derivatives with its Euclidean square norm. -/
noncomputable def jet (f : Vector ι) : Vector (ι × Fin 3) :=
  fun k => dd k.2 (f k.1)

noncomputable def energy [Fintype ι] (f : Vector ι) : Scalar :=
  fun x => ∑ k, (f k x)^2

noncomputable def residual [Fintype ι] (a : Coeff) (f : Vector ι) : Scalar :=
  energy fun k => opA a (f k)

variable [Fintype ι] {x : R3} {a : Coeff}

theorem energy_nonneg (f : Vector ι) (x : R3) : 0 ≤ energy f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_energy (f : Vector ι) (x : R3) (k : ι) : (f k x)^2 ≤ energy f x :=
  Finset.single_le_sum (f := fun j => (f j x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem energy_jet (f : Vector ι) (x : R3) :
    energy (jet f) x = ∑ k, ∑ i, (dd i (f k) x)^2 := by
  rw [energy,Fintype.sum_prod_type]
  rfl

variable {f : Vector ι}

omit [Fintype ι] in
theorem jet_smooth (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) :
    ∀ k, ContDiffAt ℝ ∞ (jet f k) x :=
  fun k => smooth_dd (hf k.1) k.2

theorem energy_smooth (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) :
    ContDiffAt ℝ ∞ (energy f) x :=
  ContDiffAt.sum (f := fun k y => (f k y)^2) fun k _ => (hf k).pow 2

theorem energy_derivative (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) (i : Fin 3) :
    (dd i (energy f) x)^2 ≤ 4 * energy f x * energy (jet f) x := by
  have h : dd i (energy f) x = 2 * ∑ k, f k x * dd i (f k) x := by
    unfold energy
    simp only [sq]
    rw [dd_sum (f := fun k y => f k y * f k y)
      (fun k => (diff (hf k)).fun_mul (diff (hf k))),Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dd_mul (diff (hf k)) (diff (hf k))]
    ring
  have h₁ : ∑ k, (dd i (f k) x)^2 ≤ energy (jet f) x := by
    rw [energy_jet]
    exact Finset.sum_le_sum fun k _ => Finset.single_le_sum
      (f := fun j => (dd j (f k) x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [h,mul_pow,show (2:ℝ)^2 = 4 by norm_num,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => f k x)
    (fun k => dd i (f k) x)).trans (mul_le_mul_of_nonneg_left h₁ (energy_nonneg f x))

theorem Near.square (ha : Near a x) {u : Scalar} (hu : ContDiffAt ℝ ∞ u x) :
    2 * (u x * opA a u x) + (3/2 : ℝ) * ∑ i, (dd i u x)^2 ≤
      opA a (fun y => (u y)^2) x := by
  have ht := ha.trace (fun i j => dd i u x * dd j u x) fun i j => by
    rw [abs_mul]
    nlinarith [sq_nonneg (|dd i u x| - |dd j u x|),sq_abs (dd i u x),sq_abs (dd j u x)]
  simp only [← sq] at ht
  rw [show (fun y => (u y)^2) = fun y => u y * u y from funext fun _ => sq _,
    op_mul hu hu a]
  have h : ∑ i, ∑ j, a i j x * (dd i u x * dd j u x + dd j u x * dd i u x) =
      2 * ∑ i, ∑ j, a i j x * (dd i u x * dd j u x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  linarith

theorem Near.energy_lower (ha : Near a x) (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x) :
    2 * (∑ k, f k x * opA a (f k) x) + (3/2 : ℝ) * energy (jet f) x ≤
      opA a (energy f) x := by
  have he : opA a (energy f) x = ∑ k, opA a (fun y => (f k y)^2) x :=
    op_sum (f := fun k y => (f k y)^2) (fun k => (hf k).pow 2) a
  rw [he,energy_jet,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => ha.square (hf k)

theorem Near.estimate (ha : Near a x) (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x)
    {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (h : residual a f x ≤ K * (energy (jet f) x + energy f x + H)) :
    energy (jet f) x ≤ opA a (energy f) x + (2*K+2) * (energy f x + H) := by
  let T := 2*K+1
  have ht : 0 < T := by unfold T; positivity
  have hy : 0 ≤ T^2 * energy f x + 2 * T * (∑ k, f k x * opA a (f k) x) +
      residual a f x := by
    simp only [residual,energy,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    nlinarith only [sq_nonneg (T * f k x + opA a (f k) x)]
  apply le_of_mul_le_mul_left _ ht
  have hz := mul_le_mul_of_nonneg_left (ha.energy_lower hf) ht.le
  have h₁ := energy_nonneg f x
  have h₂ := energy_nonneg (jet f) x
  unfold T at hy hz ⊢
  linarith only [hy,hz,h,h₁,h₂,hH,mul_nonneg hK h₁,mul_nonneg hK hH,
    mul_nonneg (sq_nonneg K) hH]

/-- A quadratic cutoff with the cross term controlled by the square
root of its value all the way to the boundary. -/
noncomputable def weight (x : R3) : ℝ := (1 - ‖x‖^2)^2

theorem weight_smooth : ContDiff ℝ ∞ weight :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2

theorem weight_nonneg (x : R3) : 0 ≤ weight x := sq_nonneg _

theorem weight_le (hx : x ∈ closedBall (0:R3) 1) : weight x ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hx
  have h := pow_le_one₀ (norm_nonneg x) hx (n := 2)
  exact pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ (sq_nonneg _))

theorem weight_boundary (hx : x ∈ closedBall (0:R3) 1) (hn : x ∉ ball (0:R3) 1) :
    weight x = 0 := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff] at hn
  simp [weight,le_antisymm hx (not_lt.mp hn)]

theorem weight_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0:R3) 1, ∀ i j : Fin 3,
      (dd i weight x)^2 ≤ C * weight x ∧ |dd i (dd j weight) x| ≤ C := by
  let w := fun y : R3 => 1 - ‖y‖^2
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub (contDiff_norm_sq ℝ)
  let F := fun y => (∑ i, 4 * (dd i w y)^2) +
    ∑ i, ∑ j, |dd i (dd j weight) y|
  have hf : Continuous F := by
    refine Continuous.add (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((contDiff_dd hw i).continuous.pow 2)) (continuous_finsetSum _ fun i _ => ?_)
    exact continuous_finsetSum _ fun j _ =>
      (contDiff_dd (contDiff_dd weight_smooth j) i).continuous.abs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:R3) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x hx i j
  have hb : F x ≤ max 0 C := (le_abs_self _).trans
    ((show |F x| ≤ C from by simpa using hC x hx).trans (le_max_right _ _))
  constructor
  · have hi : 4 * (dd i w x)^2 ≤ F x := by
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact Finset.single_le_sum (f := fun i => 4 * (dd i w x)^2)
        (fun _ _ => by positivity) (Finset.mem_univ _)
    have hd : dd i weight x = w x * dd i w x + dd i w x * w x := by
      rw [show weight = fun y => w y * w y from funext fun _ => sq _]
      exact dd_mul (hw.differentiable (by simp) x) (hw.differentiable (by simp) x) _
    rw [hd]
    exact (show _ = 4 * (dd i w x)^2 * weight x from by
      change _ = _ * (w x)^2
      ring).le.trans (mul_le_mul_of_nonneg_right (hi.trans hb) (weight_nonneg _))
  · refine le_trans ?_ hb
    apply le_add_of_nonneg_of_le (by positivity)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ∑ j, |dd i (dd j weight) x|) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |dd i (dd j weight) x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem cross_bound {b u v C w E D : ℝ}
    (hc : 0 ≤ C) (hw : 0 ≤ w) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hb : |b| ≤ 2) (hu : u^2 ≤ C * w) (hv : v^2 ≤ 4 * E * D) :
    -(b * (u * v)) ≤ w * D / 18 + 72 * C * E := by
  have hb' : b^2 ≤ 4 := by nlinarith [sq_abs b, abs_nonneg b]
  apply le_trans (neg_le_abs _)
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul hb' (mul_le_mul hu hv (sq_nonneg _) (by positivity))
    (by positivity) (by norm_num)).trans ?_
  nlinarith only [sq_nonneg (w * D / 18 - 72 * C * E)]

theorem Near.weighted (ha : Near a x) (hf : ∀ k, ContDiffAt ℝ ∞ (f k) x)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i j : Fin 3, (dd i weight x)^2 ≤ C * weight x ∧ |dd i (dd j weight) x| ≤ C) :
    weight x * (opA a (energy f) x - energy (jet f) x) ≤
      opA a (fun y => weight y * energy f y) x + 1314 * C * energy f x := by
  have he := energy_nonneg f x
  have hw := weight_nonneg x
  have hd := energy_nonneg (jet f) x
  have h₁ : -opA a weight x ≤ 18 * C := by
    rw [opA,← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    have h₀ : 18 * C = ∑ _i : Fin 3, ∑ _j : Fin 3, 2 * C := by simp;ring
    rw [h₀]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (neg_le_abs _).trans (by
        rw [abs_mul]
        exact mul_le_mul (ha.bound i j) (h i j).2 (abs_nonneg _) (by norm_num))
  let L := weight x * energy (jet f) x / 18 + 72 * C * energy f x
  have h₂ : -(∑ i, ∑ j, a i j x * (dd i weight x * dd j (energy f) x +
      dd j weight x * dd i (energy f) x)) ≤ 18 * L := by
    simp_rw [← Finset.sum_neg_distrib]
    have h₀ : 18 * L = ∑ _i : Fin 3, ∑ _j : Fin 3, (L + L) := by simp;ring
    rw [h₀]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_add,neg_add]
    exact add_le_add
      (cross_bound hc hw he hd (ha.bound i j) (h i j).1 (energy_derivative hf j))
      (cross_bound hc hw he hd (ha.bound i j) (h j i).1 (energy_derivative hf i))
  rw [op_mul weight_smooth.contDiffAt (energy_smooth hf)]
  unfold L at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ he,h₂]

/-- Interior gradient estimate on the unit ball for a finite system.
The same principal operator acts on every component. Bounds for its
action on the field and its gradient allow arbitrary lower-order coupling. -/
theorem gradient_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Coeff) (f : Vector ι) (B : ℝ),
      (∀ x ∈ closedBall (0:R3) 1, ∀ k, ContDiffAt ℝ ∞ (f k) x) →
      (∀ x ∈ ball (0:R3) 1, Near a x) →
      (∀ x ∈ ball (0:R3) 1, residual a f x ≤ K * (energy (jet f) x + energy f x + 0)) →
      (∀ x ∈ ball (0:R3) 1, residual a (jet f) x ≤ K *
        (energy (jet (jet f)) x + energy (jet f) x + energy f x)) →
      (∀ x ∈ closedBall (0:R3) 1, energy f x ≤ B) →
      energy (jet f) 0 ≤ C * B := by
  obtain ⟨C,hC,hc⟩ := weight_bounds
  let A := 2*K+2+1314*C+1
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨(2*K+2) * (1+A) + A,by positivity,?_⟩
  intro a f B hf ha h₁ h₂ hb
  let G := fun x => weight x * energy (jet f) x + A * energy f x
  have hs (x : R3) (hx : x ∈ closedBall (0:R3) 1) : ContDiffAt ℝ ∞ G x :=
    (weight_smooth.contDiffAt.mul (energy_smooth (jet_smooth (hf x hx)))).add
      (contDiffAt_const.mul (energy_smooth (hf x hx)))
  have hz := mem_closedBall_self (x:= (0:R3)) (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨x,hx,hg⟩ := (isCompact_closedBall (0:R3) 1).exists_isMaxOn ⟨0,hz⟩
    (show ContinuousOn G _ from fun y hy => (hs y hy).continuousAt.continuousWithinAt)
  have h₀ : energy (jet f) 0 ≤ G 0 := by
    simp only [G,weight,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sub_zero,one_pow,one_mul,le_add_iff_nonneg_right]
    exact mul_nonneg hA (energy_nonneg f _)
  refine h₀.trans ((hg hz).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hb x hx) (by positivity))))
  by_cases hy : x ∈ ball (0:R3) 1
  · have hm := (ha x hy).maximum ((hs x hx).of_le (by simp))
      (hg.isLocalMax (closedBall_mem_nhds_of_mem hy))
    have hj := jet_smooth (hf x hx)
    have he := energy_smooth (hf x hx)
    unfold G at hm
    rw [op_add (weight_smooth.contDiffAt.mul (energy_smooth hj))
      (contDiffAt_const.mul he),op_scale he] at hm
    have hu := (ha x hy).estimate (hf x hx) hK le_rfl (h₁ x hy)
    have hv := (ha x hy).estimate hj hK (energy_nonneg f x) (h₂ x hy)
    have hw := (ha x hy).weighted hj hC (hc x hx)
    have h₃ := mul_le_mul_of_nonneg_left hu hA
    have h₄ := mul_le_mul_of_nonneg_left hv (weight_nonneg x)
    have h₅ := mul_le_mul_of_nonneg_right (weight_le hx)
      (show 0 ≤ (2*K+2) * (energy (jet f) x + energy f x) from
        mul_nonneg (by positivity) (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)))
    have h₆ := mul_le_mul_of_nonneg_right (weight_le hx) (energy_nonneg (jet f) x)
    unfold G
    unfold A at h₃ hm ⊢
    linarith only [h₃,h₄,h₅,h₆,hm,hw]
  · unfold G
    rw [weight_boundary hx hy,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (energy_nonneg _ _)

end StationaryEnds.Completion.Bernstein
