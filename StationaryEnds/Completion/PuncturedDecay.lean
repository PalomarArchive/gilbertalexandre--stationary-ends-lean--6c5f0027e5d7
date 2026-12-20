module

public import StationaryEnds.Completion.PuncturedHolder

/-!
# Local weighted bounds in punctured coordinates

These estimates are germs on the punctured neighborhood, insensitive to
an arbitrary representative at the origin. The rough bounds involve only
three orders of derivatives of a potential.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

/-- A local bound |f(x)| ≤ C |x|ᵖ on a punctured neighborhood of zero. -/
def Decay (p : ℝ) (f : Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] (0:R3), |f x| ≤ C * ‖x‖ ^ p

variable {p q R t : ℝ} {f g : Scalar} {x : R3}

theorem eventually_punct (hR : 0 < R) : ∀ᶠ x : R3 in 𝓝[≠] 0, x ∈ punct R := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:R3) hR)]
    with x hx hb
  exact ⟨hb,hx⟩

theorem punct_of_eventually {P : R3 → Prop} (h : ∀ᶠ x in 𝓝[≠] 0, P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ punct r, P x := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨r,hr,fun x hx => he hx.1 hx.2⟩

theorem eventually_norm_pos : ∀ᶠ x : R3 in 𝓝[≠] 0, 0 < ‖x‖ :=
  (eventually_punct zero_lt_one).mono fun _ h => (mem_punct.mp h).1

theorem scale_punct (ht : 0 < t) :
    Tendsto (fun x : R3 => t • x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (fun x : R3 => t • x) := continuous_id.const_smul t
    simpa only [smul_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}:Set R3)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact smul_ne_zero ht.ne' hx

namespace Decay

theorem congr (hf : Decay p f) (he : g =ᶠ[𝓝[≠] 0] f) : Decay p g := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with x hx hg
  rwa [hg]

theorem on_punct (hf : Decay p f) (hR : 0 < R) (he : EqOn g f (punct R)) : Decay p g :=
  hf.congr ((eventually_punct hR).mono (fun _ hx => he hx))

theorem weaken (hf : Decay p f) (h : q ≤ p) : Decay q f := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,eventually_punct zero_lt_one] with x hx h1
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
    (mem_punct.mp h1).1 (mem_punct.mp h1).2.le h) hC)

theorem zero (p : ℝ) : Decay p 0 :=
  ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩

theorem const (a : ℝ) : Decay 0 (fun _ => a) :=
  ⟨|a|,abs_nonneg _,Eventually.of_forall fun _ => by simp⟩

theorem bounded {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ x in 𝓝[≠] 0, |f x| ≤ C) : Decay 0 f :=
  ⟨C,hC,by simpa only [Real.rpow_zero,mul_one]⟩

theorem add (hf : Decay p f) (hg : Decay p g) : Decay p (fun x => f x + g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hf,hg] with x hx hy
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem neg (hf : Decay p f) : Decay p (fun x => -f x) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,by simpa only [abs_neg]⟩

theorem sub (hf : Decay p f) (hg : Decay p g) : Decay p (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Decay p f) (hg : Decay q g) : Decay (p+q) (fun x => f x * g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hf,hg,eventually_norm_pos] with x hx hy hp
  rw [abs_mul,Real.rpow_add hp,mul_mul_mul_comm]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem const_mul (hf : Decay p f) (a : ℝ) : Decay p (fun x => a * f x) := by
  simpa only [zero_add] using (const a).mul hf

theorem scale (hf : Decay p f) (ht : 0 < t) : Decay p (fun x => f (t • x)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C*t^p,by positivity,?_⟩
  filter_upwards [(scale_punct ht).eventually hf] with x hx
  rw [norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _),← mul_assoc] at hx
  exact hx

theorem sum {ι : Type} [Fintype ι] {F : ι → Scalar}
    (h : ∀ i, Decay p (F i)) : Decay p (fun x => ∑ i, F i x) := by
  choose C hc he using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
  filter_upwards [eventually_all.mpr he] with x hx
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hx i))

theorem radius (p : ℝ) : Decay p (fun x => ‖x‖^p) := by
  refine ⟨1,zero_le_one,Eventually.of_forall (fun x => ?_)⟩
  rw [one_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem radial_square : Decay 2 (fun x => ‖x‖^2) := by
  simpa only [Real.rpow_two] using radius 2

theorem radial_inverse : Decay (-2) (fun x => (‖x‖^2)⁻¹) := by
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_two] using radius (-2)

theorem coord (i : Fin 3) : Decay 1 (fun x => x i) := by
  refine ⟨1,zero_le_one,Eventually.of_forall (fun x => ?_)⟩
  rw [one_mul, Real.rpow_one]
  exact Ernst.vec_le x i

theorem tendsto_zero (hf : Decay p f) (hp : 0 < p) : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf
  have hc : Continuous (fun x : R3 => C * ‖x‖^p) :=
    continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hp.le)
  have ht : Tendsto (fun x : R3 => C * ‖x‖^p) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero, Real.zero_rpow hp.ne', mul_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set R3)ᶜ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  simpa only [Real.norm_eq_abs] using h

theorem shell_bound (hf : Decay p f) (hc : ContinuousOn f shell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ shell, |f y| ≤ C * ‖y‖^p := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨r,hr,ha⟩ := punct_of_eventually h
  have ht : ContinuousOn (fun x => f x * ‖x‖^(-p)) (annulus r) := by
    refine (hc.mono (shell_of_annulus hr)).mul (continuous_norm.continuousOn.rpow_const ?_)
    exact fun _ hx => Or.inl (norm_ne_zero_iff.mpr (nonzero (shell_of_annulus hr hx)))
  obtain ⟨D,hD⟩ := (annulus_compact r).exists_bound_of_continuousOn ht
  refine ⟨max A D,hA.trans (le_max_left _ _),fun y hy => ?_⟩
  by_cases h1 : y ∈ ball (0:R3) r
  · exact (ha y ⟨h1,hy.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hb := hD y ⟨hy.1,h1⟩
  have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr (nonzero hy)) p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv, div_le_iff₀ hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)

theorem bounded_on_shell (hf : Decay 0 f) (hc : ContinuousOn f shell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ shell, |f y| ≤ C := by
  simpa only [Real.rpow_zero, mul_one] using hf.shell_bound hc

end Decay

theorem Decay.abs (hf : Decay p f) : Decay p (fun x => |f x|) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,by simpa only [abs_abs]⟩

theorem Decay.of_le (hg : Decay p g) (h : ∀ᶠ x in 𝓝[≠] 0, |f x| ≤ |g x|) :
    Decay p f := by
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,h] with x hx hy
  exact hy.trans hx

theorem Decay.common {ι : Type} [Fintype ι] {F : ι → Scalar}
    (h : ∀ i, Decay p (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] (0:R3), ∀ i, |F i x| ≤ C * ‖x‖^p := by
  choose c hc he using h
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  filter_upwards [eventually_all.mpr he] with x hx
  exact fun i => (hx i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i)) (by positivity))

theorem decay_gradient (hR : 0 < R) (hf : DifferentiableOn ℝ f (punct R))
    (hd : ∀ i, Decay p (dd i f)) : Decay p (fun x => ‖fderiv ℝ f x‖) := by
  have hb : Decay p (fun x => ∑ i, ‖cproj i‖ * |dd i f x|) :=
    Decay.sum (F := fun i x => ‖cproj i‖ * |dd i f x|)
      (fun i => (hd i).abs.const_mul _)
  refine hb.of_le ?_
  filter_upwards [eventually_punct hR] with x hx
  have h := hasFDerivAt_dd_expand (hf.differentiableAt ((isOpen_punct _).mem_nhds hx))
  rw [h.fderiv, abs_of_nonneg (norm_nonneg _)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => ?_)).trans (le_abs_self _))
  rw [norm_smul, Real.norm_eq_abs, mul_comm]

theorem lapl_regular {S : Set R3} (hs : IsOpen S) (hf : ContDiffOn ℝ 3 f S) :
    ContDiffOn ℝ 1 (lapl f) S := by
  have h : ContDiffOn ℝ ((3:ℕ) : WithTop ℕ∞) f S := by
    simpa only [Nat.cast_ofNat] using hf
  refine ContDiffOn.sum (fun i _ => ?_)
  have hd := ddl_regular_on hs h (j := 1) [i,i] (by simp)
  rw [Nat.cast_one] at hd
  exact hd

theorem lapl_local {S : Set R3} (hs : IsOpen S) (he : EqOn f g S) :
    EqOn (lapl f) (lapl g) S := by
  intro x hx
  exact Finset.sum_congr rfl (fun i _ => dd_eqOn hs (dd_eqOn hs he i) i hx)

theorem lapl_eventually (he : f =ᶠ[𝓝 x] g) : lapl f =ᶠ[𝓝 x] lapl g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  exact Finset.sum_congr rfl (fun i _ => dd_congr_nhds
    ((eventually_eventually_nhds.mpr hy).mono fun _ h => dd_congr_nhds h i) i)

/-- The first three orders of the punctured C³ bounds on a single
potential. The value assigned at zero does not enter. -/
structure Rough (R : ℝ) (u : Scalar) : Prop where
  regular : ContDiffOn ℝ 3 u (punct R)
  value : Decay 0 u
  first : ∀ i, Decay (-1) (dd i u)
  second : ∀ i j, Decay (-2) (dd i (dd j u))
  third : ∀ i j k, Decay (-3) (dd i (dd j (dd k u)))

theorem Rough.grad_lapl (hf : Rough R f) (hR : 0 < R) :
    Decay (-3) (fun x => ‖fderiv ℝ (lapl f) x‖) := by
  have hl := lapl_regular (isOpen_punct _) hf.regular
  refine decay_gradient hR (hl.differentiableOn one_ne_zero) ?_
  intro a
  have hb : Decay (-3) (fun x => ∑ i, dd a (dd i (dd i f)) x) :=
    Decay.sum (F := fun i => dd a (dd i (dd i f))) (fun _ => hf.third _ _ _)
  refine hb.on_punct hR ?_
  intro x hx
  have hh (i : Fin 3) : DifferentiableAt ℝ (dd i (dd i f)) x := by
    have h : ContDiffOn ℝ ((3:ℕ) : WithTop ℕ∞) f (punct R) := by
      simpa only [Nat.cast_ofNat] using hf.regular
    exact ((ddl_regular_on (isOpen_punct _) h (j := 1) [i,i] (by simp)).contDiffAt
      ((isOpen_punct _).mem_nhds hx)).differentiableAt (by norm_num)
  refine (dd_of_hasFDerivAt (HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hh i).hasFDerivAt) a).trans ?_
  exact sum_apply _ _ _

end Punctured

end StationaryEnds.Completion.Coupled
