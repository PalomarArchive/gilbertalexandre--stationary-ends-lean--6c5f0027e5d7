module

public import StationaryEnds.CommonEvaluation
public import StationaryEnds.CommonSeries
public import StationaryEnds.GermBanach

/-!
# Instantiation for the quotient of convergent power series

The directional series and ordinary point models are both realized on
the same quotient by equality as germs. This gives analytic dependence
on the quotient data, including the quantitative Lipschitz orders.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix MeasureTheory XSpace GermQuotient
open scoped Matrix.Norms.Operator Classical

namespace Germs

variable {p q : ℕ}

def ray (p : ℕ) (x : Point) : X p →ₐ[ℝ] PowerSeries ℝ :=
  Ideal.Quotient.liftₐ (null p) (radJet p x) (fun _ hf => mem_null.mp hf x)

lemma ray_proj (x : Point) (f : XSpace p) : ray p x (proj p f) = radJet p x f := rfl

lemma ext {f g : X p} (h : ∀ x, ray p x f = ray p x g) : f = g := by
  obtain ⟨a,rfl⟩ := proj_surj p f
  obtain ⟨b,rfl⟩ := proj_surj p g
  rw [← sub_eq_zero,← map_sub,proj_zero,mem_null]
  intro x
  rw [map_sub,sub_eq_zero]
  exact h x

lemma null_inc (h : p ≤ q) (f : XSpace q) (hf : f ∈ null q) : incl h f ∈ null p := by
  intro y
  rw [radJet_incl]
  exact mem_null.mp hf y

def incL (h : p ≤ q) : X q →L[ℝ] X p := descend _ (null_inc h)

lemma ray_inc (h : p ≤ q) (x : Point) (f : X q) : ray p x (incL h f) = ray q x f := by
  obtain ⟨f,rfl⟩ := proj_surj q f
  exact radJet_incl h x f

def inc (h : p ≤ q) : X q →A[ℝ] X p where
  toFun := incL h
  map_one' := ext fun x => by rw [ray_inc,map_one,map_one]
  map_mul' a b := ext fun x => by rw [ray_inc,map_mul,map_mul,ray_inc,ray_inc]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := ext fun x => by rw [ray_inc,AlgHom.commutes,AlgHom.commutes]
  cont := (incL h).continuous

lemma injective (h : p ≤ q) : Function.Injective (inc h) := by
  intro f g he
  exact ext fun x => (ray_inc h x f).symm.trans
    ((congrArg (ray p x) he).trans (ray_inc h x g))

lemma inc_proj (h : p ≤ q) (f : XSpace q) : inc h (proj q f) = proj p (incl h f) := rfl

lemma value_inc (h : p ≤ q) (a : X q) (x : Point) :
    value (inc h a) x = value a x := by
  obtain ⟨f,rfl⟩ := proj_surj q a
  by_cases hx : InBox x
  · rw [inc_proj,value_proj hx,value_proj hx,evalX_incl]
  simp [value,hx]

abbrev scale : Scale where
  U := X 2
  V := X 1
  W := X 0
  up := inc (by decide : 1 ≤ 2)
  down := inc (by decide : 0 ≤ 1)
  x i := proj 1 (xcoord 1 i)
  D := partialX 1
  d := partialX 0
  J := radial 1 1 one_pos
  L := radial 1 2 two_pos

lemma euler (f : XSpace 1) : scale.E (proj 1 f) = proj 0 (eulerX 0 f) := by
  refine (Scale.E_apply scale _).trans ?_
  change ∑ i, proj 0 (incl (by decide : 0 ≤ 1) (xcoord 1 i)) *
    proj 0 (pderivX 0 i f) = _
  simp only [← map_mul,← map_sum]
  apply proj_eq.mpr
  filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
  have hb := inBox_of_mem_openCube hx
  rw [evalX_eulerX f hb,evalX_sum _ _ hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalX_mul _ _ hb,evalX_incl,evalX_xcoord_one]

def seriesModel : scale.Series where
  ev := ray 0
  sep _ _ := ext
  inj := injective (by decide : 0 ≤ 1)
  coord x i := (ray_inc (by decide : 0 ≤ 1) x (scale.x i)).trans (radJet_xcoord x i)
  euler x f n := by
    obtain ⟨a,rfl⟩ := proj_surj 1 f
    rw [Germs.euler]
    change PowerSeries.coeff _ (radJet 0 x (eulerX 0 a)) =
      n * PowerSeries.coeff n (radJet 0 x (incl (by decide : 0 ≤ 1) a))
    rw [coeff_radJet_eulerX,radJet_incl]
  one x f n := by
    obtain ⟨a,rfl⟩ := proj_surj 1 f
    change PowerSeries.coeff n (radJet 0 x (incl (by decide : 0 ≤ 1)
      (eulerPlusInv 1 1 one_pos a))) =
      (n+1:ℝ)⁻¹ * PowerSeries.coeff n (radJet 0 x (incl (by decide : 0 ≤ 1) a))
    rw [radJet_incl,radJet_incl,coeff_radJet_eulerPlusInv,div_eq_mul_inv,mul_comm]
  two x f n := by
    obtain ⟨a,rfl⟩ := proj_surj 1 f
    change PowerSeries.coeff n (radJet 0 x (incl (by decide : 0 ≤ 1)
      (eulerPlusInv 1 2 two_pos a))) =
      (n+2:ℝ)⁻¹ * PowerSeries.coeff n (radJet 0 x (incl (by decide : 0 ≤ 1) a))
    rw [radJet_incl,radJet_incl,coeff_radJet_eulerPlusInv,div_eq_mul_inv,mul_comm]

lemma eval_E {x : Point} (hx : x ∈ openCube) (f : X 1) :
    value (scale.E f) x = fderiv ℝ (value f) x x := by
  obtain ⟨u,rfl⟩ := proj_surj 1 f
  have hb := inBox_of_mem_openCube hx
  rw [euler,value_proj hb,evalX_eulerX u hb,(near_proj hx u).fderiv_eq]
  have he : ∑ i : Fin 3, x i • (Pi.single i 1 : Point) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => arg 2; rw [← he]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (pd_evalX u hx i).symm

lemma star {x : Point} (hx : x ∈ openCube) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t • x ∈ openCube := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hx i)

lemma derivative {x : Point} (hx : x ∈ openCube) {t : ℝ} (ht : t ∈ Icc 0 1)
    (f : X 1) :
    HasDerivAt (fun s : ℝ => value f (s • x)) (fderiv ℝ (value f) (t • x) x) t := by
  have hd : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  exact (analytic_value f _ (star hx ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

def ev (x : Point) : X 0 →ₐ[ℝ] ℝ :=
  if h : InBox x then evaluate 0 x h else evaluate 0 0 (inBox_of_mem_openCube zero_mem_openCube)

lemma ev_eq {x : Point} (hx : x ∈ openCube) (f : X 0) : ev x f = value f x := by
  simp [ev,value,inBox_of_mem_openCube hx]

lemma down_eq {x : Point} (hx : x ∈ openCube) (f : X 1) :
    ev x (scale.down f) = value f x := by
  rw [ev_eq hx]
  exact value_inc (by decide : 0 ≤ 1) f x

lemma along_E {x : Point} (hx : x ∈ openCube) {t : ℝ} (ht : t ∈ Icc 0 1)
    (f : X 1) :
    ev (t • x) (scale.E f) = t * fderiv ℝ (value f) (t • x) x := by
  rw [ev_eq (star hx ht),eval_E (star hx ht),map_smul,smul_eq_mul]

lemma average {x : Point} (hx : x ∈ openCube) (f : X 1)
    (R : X 1 →L[ℝ] X 1) (k : ℕ)
    (hr : scale.E (R f) + (k+1:X 0) * scale.down (R f) = scale.down f) :
    ev x (scale.down (R f)) = ∫ t in (0:ℝ)..1, t^k * ev (t • x) (scale.down f) := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => s^(k+1) * value (R f) (s • x))
        (t^k * ev (t • x) (scale.down f)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have he := congrArg (ev (t • x)) hr
    rw [map_add,map_mul,map_add,map_natCast,map_one,down_eq (star hx ht),along_E hx ht] at he
    refine (((hasDerivAt_id' t).pow (k+1)).mul (derivative hx ht (R f))).congr_deriv ?_
    rw [← he,Pi.pow_apply]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have hi : IntervalIntegrable (fun t => t^k * ev (t • x) (scale.down f)) volume (0:ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    apply (continuousOn_id.pow k).mul
    exact (show ContinuousOn (fun t => value f (t • x)) (Icc (0:ℝ) 1) from
      fun _ ht => (derivative hx ht f).continuousAt.continuousWithinAt).congr
      (fun _ ht => down_eq (star hx ht) f)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,down_eq hx]
  simp

lemma ev_near {x : Point} (hx : x ∈ openCube) (f : X 1) :
    (fun z => ev z (scale.down f)) =ᶠ[𝓝 x] value f :=
  (isOpen_openCube.eventually_mem hx).mono fun _ hy => down_eq hy _

def functions : scale.Functions where
  B := openCube
  domain := isOpen_openCube
  star hx _ ht := star hx ht
  ev := ev
  sep f g he := by
    apply (eq_iff_germ _ _).mpr
    filter_upwards [openCube_mem_nhds zero_mem_openCube] with x hx
    rw [← ev_eq hx,← ev_eq hx,he x hx]
  inj := injective (by decide : 0 ≤ 1)
  coord x hx i := by
    rw [down_eq hx]
    exact (value_proj (inBox_of_mem_openCube hx) (xcoord 1 i)).trans (evalX_xcoord_one x i)
  diff x hx f := (analytic_value f _ hx).differentiableAt.congr_of_eventuallyEq
    (ev_near hx f)
  low x hx f i := by
    rw [pd_congr (ev_near hx f),ev_eq hx]
    exact (partialX_spec i f hx).symm
  high x hx f i := by
    have he := ev_near hx (scale.up f)
    have hv (y : Point) : value (scale.up f) y = value f y := value_inc _ f y
    rw [pd_congr he,show value (scale.up f) = value f from funext hv,down_eq hx]
    exact (partialX_spec i f hx).symm
  one x hx f := by simpa using average hx f scale.J 0 (by simpa using seriesModel.laws.one f)
  two x hx f := by simpa using average hx f scale.L 1 (by
    simpa [one_add_one_eq_two] using seriesModel.laws.two f)

/-- Instantiation of the Banach-scale contraction on the actual quotient
of the convergent weighted series. The middle unknown, metric output
and full nonlinear source are analytic in the quotient topology. -/
theorem common :
    ∃ a : X 2 × X 2 → Inner (X 1),
      Bound 2 a ∧ Bound 2 (scale.output a) ∧ Bound 3 (scale.source a) ∧
      ∀ᶠ u in 𝓝 0, scale.MetricAt u (a u) ∧
        ∀ x ∈ openCube, functions.SolutionAt u a x :=
  functions.common

end Germs

end StationaryEnds.Common
