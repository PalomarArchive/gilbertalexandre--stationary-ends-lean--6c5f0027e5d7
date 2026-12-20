module

public import StationaryEnds.Completion.SurfaceKernels
public import StationaryEnds.Completion.SurfacePositive

/-!
# Regularity of the residual kernel and its transpose

For a tangent variation, the derivative of the normal chord component
vanishes to first order. Dividing by squared chord length therefore
gives the integrable first derivative estimate in either variable.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {f : Family} {x y v : E3} {A t C : ℝ}

theorem quotient_bound {u d r : ℝ} (h : |u| ≤ A * r^2) (ha : 0 ≤ A) (hd : r^2 ≤ d) :
    |u / d| ≤ A := by
  by_cases he : d = 0
  · simpa [he] using ha
  have hp : 0 < d := lt_of_le_of_ne (le_trans (sq_nonneg _) hd) (Ne.symm he)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h.trans (mul_le_mul_of_nonneg_left hd ha)

theorem quotient_slope {r d u w z : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r) (hd : r^2 ≤ d) (hp : 0 < d)
    (hu : |u| ≤ A*r^2) (hw : |w| ≤ A*r) (hz : |z| ≤ 2*r) :
    |(w*d-u*z)/d^2| * r ≤ 3*A := by
  rw [abs_div,abs_of_nonneg (sq_nonneg d),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (|w| * d + |u| * |z|)*r := by
      refine mul_le_mul_of_nonneg_right ?_ hr
      simpa [abs_mul,abs_of_pos hp] using abs_sub (w*d) (u*z)
    _ ≤ (A*r*d + A*r^2*(2*r))*r := by gcongr
    _ = A*(r^2)*d + 2*A*(r^2)*(r^2) := by ring
    _ ≤ A*d*d + 2*A*d*d := by gcongr
    _ = _ := by ring

theorem divide_deriv {f g : E3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) (v : E3) :
    fderiv ℝ (fun z => f z / g z) x v =
      (fderiv ℝ f x v * g x - f x * fderiv ℝ g x v) / (g x)^2 := by
  have he : (fun z => f z / g z * g z) =ᶠ[𝓝 x] f :=
    (hg.continuousAt.eventually_ne h).mono fun _ hz => div_mul_cancel₀ _ hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hq : DifferentiableAt ℝ (fun z => f z / g z) x := by
    simp_rw [div_eq_mul_inv]
    exact hf.mul (hg.inv h)
  rw [fderiv_fun_mul hq hg] at hd
  have hv := DFunLike.congr_fun hd v
  simp only [add_apply,smul_apply,smul_eq_mul] at hv
  rw [← hv]
  field_simp
  ring

theorem quotient_tame (ha : 0 < A)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, ContDiffAt ℝ 1 (together f) (t,x,y))
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, |f t x y| ≤ A * ‖x-y‖^2)
    (hw : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, ∀ v : E3, ‖v‖ ≤ 1 → ⟪v,N x⟫ = 0 →
      |fderiv ℝ (fun z => f t z y) x v| ≤ A * ‖x-y‖) :
    Tame S N (fun t x y => f t x y / (chord x y + t)) := by
  refine ⟨⟨?_,3*A,by positivity,?_⟩,A,ha,?_⟩
  · intro t ht x hx y hy hd
    have hc : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => chord p.2.1 p.2.2 + p.1) (t,x,y) := by
      have hsub : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (t,x,y) := by fun_prop
      exact (hsub.norm_sq ℝ).add contDiffAt_fst
    exact (h t ht x hx y hy).div hc hd.ne'
  · intro t ht x hx y hy v hv hp
    have hf : DifferentiableAt ℝ (fun z => f t z y) x :=
      ((h t (Ioc_subset_Icc_self ht) x hx y hy).differentiableAt one_ne_zero).comp
        (f := fun z => (t,z,y)) x (by fun_prop)
    have hg := (chord_deriv x y).add_const t
    have hd := add_pos_of_nonneg_of_pos (chord_nn x y) ht.1
    rw [divide_deriv hf hg.differentiableAt hd.ne',hg.fderiv]
    apply quotient_slope ha.le (norm_nonneg _) (le_add_of_nonneg_right ht.1.le) hd
      (hu t (Ioc_subset_Icc_self ht) x hx y hy) (hw t ht x hx y hy v hv hp)
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)) (by norm_num)
  · intro t ht x hx y hy
    exact quotient_bound (hu t ht x hx y hy) ha.le (le_add_of_nonneg_right ht.1)

theorem Embedded.height_joint (G : Embedded S N) (hx : x ∈ S) (y : E3) (t : ℝ) :
    ContDiffAt ℝ 1 (together (fun _ z w => height N z w)) (t,x,y) :=
  (((G.smooth hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
    (f := fun p : ℝ × E3 × E3 => p.2.1) _ (by fun_prop)).inner ℝ
      (by fun_prop : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (t,x,y))

theorem Embedded.height_joint_swap (G : Embedded S N) (hy : y ∈ S) (x : E3) (t : ℝ) :
    ContDiffAt ℝ 1 (together (fun _ z w => height N w z)) (t,x,y) :=
  (((G.smooth hy).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
    (f := fun p : ℝ × E3 × E3 => p.2.2) _ (by fun_prop)).inner ℝ
      (by fun_prop : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.2-p.2.1) (t,x,y))

theorem height_tame (G : Bounded S N C) :
    Tame S N (fun t x y => height N x y / (chord x y + t)) := by
  apply quotient_tame (f := fun _ x y => height N x y) (one_pos.trans_le G.large)
    (fun t _ _ hx y _ => G.height_joint hx y t) (fun _ _ => G.chord)
  intro t ht x hx y hy v hv hp
  have hd := ((G.smooth hx).differentiableAt (by simp)).hasFDerivAt
  have he := (hd.inner ℝ ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).fderiv
  simp only [id_eq] at he
  unfold height
  rw [he]
  simp only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply]
  rw [real_inner_comm v (N x),hp,zero_add]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (((fderiv ℝ N x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (G.dN x hx))) (norm_nonneg _))

theorem height_tame_swap (G : Bounded S N C) :
    Tame S N (fun t x y => height N y x / (chord y x + t)) := by
  simp_rw [show ∀ x y : E3, chord y x = ‖x-y‖^2 from fun x y => chord_swap y x]
  apply quotient_tame (f := fun _ x y => height N y x) (one_pos.trans_le G.large)
    (fun t _ x _ _ hy => G.height_joint_swap hy x t)
  · intro t ht x hx y hy
    rw [norm_sub_rev]
    exact G.chord y hy x hx
  intro t ht x hx y hy v hv hp
  have hd := hasFDerivAt_const (𝕜 := ℝ) (N y) x
  have he := (hd.inner ℝ ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)).fderiv
  simp only [id_eq] at he
  unfold height
  rw [he]
  simp only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,neg_apply,
    zero_apply,inner_zero_left,add_zero,inner_neg_right,abs_neg]
  rw [show ⟪N y,v⟫ = ⟪N y-N x,v⟫ by
    rw [inner_sub_left,real_inner_comm v (N x),hp,sub_zero]]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((G.lipschitz y hy x hx).trans (by rw [norm_sub_rev])))

section
variable {S : Set E3} {N : E3 → E3} {C : ℝ} {V : ℝ → ℝ}

theorem tame_defect {x y : ℝ × E3 × E3 → E3} (G : Bounded S N C)
    (hV : ContDiff ℝ ∞ V) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (im : ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ S, ∀ b ∈ S, x (t,a,b) ∈ S)
    (ha : Tame S N (fun t a b =>
      height N (x (t,a,b)) (y (t,a,b)) / (chord (x (t,a,b)) (y (t,a,b)) + t))) :
    Tame S N (fun t a b => defect N V t (x (t,a,b)) (y (t,a,b))) := by
  have hh : Tame S N (fun t a b => H N (x (t,a,b))) := by
    apply G.tame
    intro t ht a ha b hb
    exact ((G.H_smooth (im t ht a ha b hb)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
      _ hx.contDiffAt
  unfold defect
  refine ((hh.mul ha).sub ((Tame.const N S 2).mul ha.sq)).sub (G.tame ?_)
  intro t ht a ha b hb
  have hi := im t ht a ha b hb
  have hc : ContDiffAt ℝ 1 (fun p => chord (x p) (y p)) (t,a,b) :=
    ((hx.sub hy).norm_sq ℝ).contDiffAt
  have hd : ContDiffAt ℝ 1 (fun p => height N (x p) (y p)) (t,a,b) :=
    (((G.smooth hi).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp _ hx.contDiffAt).inner ℝ
      (hx.sub hy).contDiffAt
  have hm : ContDiffAt ℝ 1 (fun p => H N (x p)) (t,a,b) :=
    ((G.H_smooth hi).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp _ hx.contDiffAt
  have hu := ((deriv_smooth (deriv_smooth hV)).of_le (by simp :
    (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hc
  have hw := ((deriv_smooth hV).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hc
  exact ((contDiffAt_const.mul hu).mul (hc.sub (hd.pow 2))).add
    ((contDiffAt_const.mul hw).mul (contDiffAt_const.sub (hm.mul hd)))

theorem kernel_tame (G : Bounded S N C) : Tame S N (kernel N C) :=
  tame_defect (x := fun p => p.2.1) (y := fun p => p.2.2) G (adjust_smooth _)
    (by fun_prop) (by fun_prop) (fun _ _ _ ha _ _ => ha) (height_tame G)

theorem kernel_swap_tame (G : Bounded S N C) :
    Tame S N (fun t x y => kernel N C t y x) :=
  tame_defect (x := fun p => p.2.2) (y := fun p => p.2.1) G (adjust_smooth _)
    (by fun_prop) (by fun_prop) (fun _ _ _ _ _ hb => hb) (height_tame_swap G)

end

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
