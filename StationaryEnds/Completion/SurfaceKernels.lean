module

public import StationaryEnds.Completion.SurfaceBounds
public import StationaryEnds.Completion.SurfaceRadial

/-!
# First derivatives in families of surface kernels

A bounded family is tame when its tangential first derivatives grow
at most like inverse chord length. The integrable mild class also
allows such growth in the kernel itself.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

abbrev Family := ℝ → E3 → E3 → ℝ

def together (f : Family) (p : ℝ × E3 × E3) := f p.1 p.2.1 p.2.2

variable {S : Set E3} {N : E3 → E3} {f g : Family} {x y v : E3} {t C : ℝ}

structure Regular (S : Set E3) (N : E3 → E3) (f : Family) : Prop where
  joint : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, 0 < chord x y + t →
    ContDiffAt ℝ 1 (together f) (t,x,y)
  slope : ∃ A > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
    ∀ v : E3, ‖v‖ ≤ 1 → ⟪v,N x⟫ = 0 →
      |fderiv ℝ (fun z => f t z y) x v| * ‖x-y‖ ≤ A

structure Tame (S : Set E3) (N : E3 → E3) (f : Family) : Prop extends Regular S N f where
  size : ∃ A > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, |f t x y| ≤ A

structure Mild (S : Set E3) (N : E3 → E3) (f : Family) : Prop extends Regular S N f where
  size : ∃ A > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, |f t x y| * ‖x-y‖ ≤ A

theorem Regular.diff (R : Regular S N f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ S) (hy : y ∈ S) : DifferentiableAt ℝ (fun z => f t z y) x := by
  have hd := R.joint t (Ioc_subset_Icc_self ht) x hx y hy
    (add_pos_of_nonneg_of_pos (chord_nn x y) ht.1)
  exact (hd.differentiableAt one_ne_zero).comp (f := fun z => (t,z,y)) x
    (by fun_prop)

theorem Tame.mild (T : Tame S N f) (G : Bounded S N C) : Mild S N f := by
  obtain ⟨A,hA,h⟩ := T.size
  exact ⟨T.toRegular,A*C,mul_pos hA (one_pos.trans_le G.large),
    fun t ht x hx y hy => mul_le_mul (h t ht x hx y hy) (G.diameter x hx y hy)
      (norm_nonneg _) hA.le⟩

theorem Tame.add (F : Tame S N f) (G : Tame S N g) :
    Tame S N (fun t x y => f t x y + g t x y) := by
  obtain ⟨A,hA,a⟩ := F.size
  obtain ⟨B,hB,b⟩ := G.size
  obtain ⟨L,hL,l⟩ := F.slope
  obtain ⟨K,hK,k⟩ := G.slope
  refine ⟨⟨fun t ht x hx y hy hd =>
    (F.joint t ht x hx y hy hd).add (G.joint t ht x hx y hy hd),L+K,by positivity,?_⟩,
    A+B,by positivity,?_⟩
  · intro t ht x hx y hy v hv hp
    rw [fderiv_fun_add (F.diff ht hx hy) (G.diff ht hx hy),add_apply]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (l t ht x hx y hy v hv hp) (k t ht x hx y hy v hv hp)
  · intro t ht x hx y hy
    exact (abs_add_le _ _).trans (add_le_add (a t ht x hx y hy) (b t ht x hx y hy))

theorem Tame.mul (F : Tame S N f) (G : Tame S N g) :
    Tame S N (fun t x y => f t x y * g t x y) := by
  obtain ⟨A,hA,a⟩ := F.size
  obtain ⟨B,hB,b⟩ := G.size
  obtain ⟨L,hL,l⟩ := F.slope
  obtain ⟨K,hK,k⟩ := G.slope
  refine ⟨⟨fun t ht x hx y hy hd =>
    (F.joint t ht x hx y hy hd).mul (G.joint t ht x hx y hy hd),A*K+B*L,by positivity,?_⟩,
    A*B,by positivity,?_⟩
  · intro t ht x hx y hy v hv hp
    rw [fderiv_fun_mul (F.diff ht hx hy) (G.diff ht hx hy),add_apply]
    simp only [smul_apply,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul,abs_mul,abs_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul (a t (Ioc_subset_Icc_self ht) x hx y hy)
      (k t ht x hx y hy v hv hp) (by positivity) hA.le)
      (mul_le_mul (b t (Ioc_subset_Icc_self ht) x hx y hy)
      (l t ht x hx y hy v hv hp) (by positivity) hB.le)
  · intro t ht x hx y hy
    rw [abs_mul]
    exact mul_le_mul (a t ht x hx y hy) (b t ht x hx y hy) (abs_nonneg _) hA.le

theorem first_fderiv (h : ContDiffAt ℝ 1 (together f) (t,x,y)) (v : E3) :
    fderiv ℝ (fun z => f t z y) x v = fderiv ℝ (together f) (t,x,y) (0,v,0) := by
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun z => (t,z,y)) x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)))
  exact DFunLike.congr_fun hd.fderiv v

theorem Bounded.tame (G : Bounded S N C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, ∀ y ∈ S,
      ContDiffAt ℝ 1 (together f) (t,x,y)) : Tame S N f := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (G.compact.prod G.compact)
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := together f)
    fun ⟨t,x,y⟩ hz => (h t hz.1 x hz.2.1 y hz.2.2).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ (together f))
    fun ⟨t,x,y⟩ hz => ((h t hz.1 x hz.2.1 y hz.2.2).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hc : 0 < C := one_pos.trans_le G.large
  refine ⟨⟨fun t ht x hx y hy _ => h t ht x hx y hy,max 1 D*C,by positivity,?_⟩,
    max 1 A,by positivity,fun t ht x hx y hy =>
      (hA (t,x,y) ⟨ht,hx,hy⟩).trans (le_max_right _ _)⟩
  intro t ht x hx y hy v hv _
  rw [first_fderiv (h t (Ioc_subset_Icc_self ht) x hx y hy),← Real.norm_eq_abs]
  have hv' : ‖((0:ℝ),v,(0:E3))‖ ≤ 1 := by simp [Prod.norm_def,hv]
  refine mul_le_mul ?_ (G.diameter x hx y hy) (norm_nonneg _) (by positivity)
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_right _ _)
  exact (mul_le_of_le_one_right (norm_nonneg _) hv').trans
    (hD (t,x,y) ⟨Ioc_subset_Icc_self ht,hx,hy⟩)

theorem Tame.const (N : E3 → E3) (S : Set E3) (a : ℝ) :
    Tame S N (fun _ _ _ => a) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ => contDiffAt_const,1,one_pos,?_⟩,
    max 1 |a|,by positivity,fun _ _ _ _ _ _ => le_max_right _ _⟩
  intros
  simp

theorem Tame.neg (F : Tame S N f) : Tame S N (fun t x y => -f t x y) := by
  simpa only [neg_one_mul] using (Tame.const N S (-1)).mul F

theorem Tame.sub (F : Tame S N f) (G : Tame S N g) :
    Tame S N (fun t x y => f t x y - g t x y) := by
  simpa only [sub_eq_add_neg] using F.add G.neg

theorem Tame.sq (F : Tame S N f) : Tame S N (fun t x y => f t x y ^ 2) := by
  simpa only [pow_two] using F.mul F

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
