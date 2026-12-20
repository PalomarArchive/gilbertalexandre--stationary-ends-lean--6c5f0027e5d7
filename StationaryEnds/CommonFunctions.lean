module

public import StationaryEnds.CommonEuler
public import StationaryEnds.EvaluatedEinsteinErnst

/-!
# Radial averages in a Banach algebra of functions

The radial identities follow by differentiating one-variable
integrals. The point model only assumes a star-shaped open domain,
separation and the ordinary coordinate and derivative evaluations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Common

open Set Filter Topology
open scoped ContDiff


open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Scale

abbrev Point := I → ℝ

structure Functions (S : Scale) where
  B : Set Point
  domain : IsOpen B
  star : ∀ {x}, x ∈ B → ∀ t ∈ Icc (0:ℝ) 1, t • x ∈ B
  ev : Point → S.W →ₐ[ℝ] ℝ
  sep : ∀ f g, (∀ x ∈ B, ev x f = ev x g) → f = g
  inj : Function.Injective S.down
  coord : ∀ x ∈ B, ∀ i, ev x (S.down (S.x i)) = x i
  diff : ∀ x ∈ B, ∀ f, DifferentiableAt ℝ (fun z => ev z (S.down f)) x
  low : ∀ x ∈ B, ∀ f i, pd i (fun z => ev z (S.down f)) x = ev x (S.d i f)
  high : ∀ x ∈ B, ∀ f i,
    pd i (fun z => ev z (S.down (S.up f))) x = ev x (S.down (S.D i f))
  one : ∀ x ∈ B, ∀ f, ev x (S.down (S.J f)) =
    ∫ t in (0:ℝ)..1, ev (t • x) (S.down f)
  two : ∀ x ∈ B, ∀ f, ev x (S.down (S.L f)) =
    ∫ t in (0:ℝ)..1, t * ev (t • x) (S.down f)

namespace Functions

variable {S : Scale} (M : S.Functions) {x : Point}

def val (f : S.V) (x : Point) := M.ev x (S.down f)

lemma along (f : S.V) {t : ℝ} (ht : t • x ∈ M.B) :
    ContinuousAt (fun a : ℝ => M.val f (a • x)) t :=
  (M.diff _ ht f).continuousAt.comp (f := fun a : ℝ => a • x)
    (by fun_prop)

lemma E_eval (hx : x ∈ M.B) (f : S.V) :
    M.ev x (S.E f) = fderiv ℝ (M.val f) x x := by
  have he : ∑ i : I, x i • (Pi.single i 1 : Point) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => arg 2; rw [← he]
  simp only [E_apply,map_sum,map_mul,M.coord x hx,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (M.low x hx f i).symm

lemma radial_derivative (hx : x ∈ M.B) (f : S.V) :
    HasDerivAt (fun a : ℝ => M.val f (a • x)) (M.ev x (S.E f)) 1 := by
  have hd : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hf : DifferentiableAt ℝ (M.val f) ((1:ℝ) • x) := by
    rw [one_smul]; exact M.diff _ hx _
  rw [M.E_eval hx]
  simpa only [Function.comp_def,one_smul] using hf.hasFDerivAt.comp_hasDerivAt 1 hd

include M
lemma coord_euler (i : I) : S.E (S.x i) = S.down (S.x i) := by
  apply M.sep
  intro x hx
  have ht : Tendsto (fun a : ℝ => a • x) (𝓝 1) (𝓝 x) := by
    simpa using! (continuousAt_id.smul continuousAt_const :
      ContinuousAt (fun a : ℝ => a • x) 1).tendsto
  apply (M.radial_derivative hx (S.x i)).unique
  rw [M.coord x hx]
  refine (hasDerivAt_id' (1:ℝ) |>.mul_const (x i) |>.congr_of_eventuallyEq ?_
    |>.congr_deriv (one_mul _))
  filter_upwards [ht.eventually (M.domain.eventually_mem hx)] with t ht'
  exact M.coord _ ht' _

lemma product (f g : S.V) : S.E (f*g) = S.E f * S.down g + S.down f * S.E g := by
  apply M.sep
  intro x hx
  have hd := (M.radial_derivative hx f).mul (M.radial_derivative hx g)
  simp only [one_smul,val] at hd
  rw [map_add,map_mul (M.ev x),map_mul (M.ev x)]
  apply (M.radial_derivative hx (f*g)).unique
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [val])

def Avg (R : S.V →L[ℝ] S.V) (n : ℕ) : Prop :=
  ∀ x ∈ M.B, ∀ f, M.val (R f) x = ∫ t in (0:ℝ)..1, t^n * M.val f (t • x)

lemma regular (hx : x ∈ M.B) (f : S.V) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t^n * M.val f (t • x)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun _ ht =>
    ((continuousAt_id.pow n).mul (M.along f (M.star hx _ ht))).continuousWithinAt

lemma primitive (hx : x ∈ M.B) (f : S.V) (n : ℕ) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..t, r^n * M.val f (r • x)) (M.val f x) 1 := by
  have ht : IsOpen ((fun t : ℝ => t • x) ⁻¹' M.B) :=
    M.domain.preimage (by fun_prop)
  have he : ∀ t ∈ (fun t : ℝ => t • x) ⁻¹' M.B,
      ContinuousAt (fun s : ℝ => s^n * M.val f (s • x)) t :=
    fun t ht' => (continuousAt_id.pow n).mul (M.along _ ht')
  have ho : (1:ℝ) ∈ (fun t : ℝ => t • x) ⁻¹' M.B := by simpa
  simpa only [one_pow,one_mul,one_smul] using intervalIntegral.integral_hasDerivAt_right
    (M.regular hx f n) (ContinuousAt.stronglyMeasurableAtFilter ht he _ ho) (he _ ho)

lemma dilate {R : S.V →L[ℝ] S.V} {n : ℕ} (h : M.Avg R n)
    (hx : x ∈ M.B) (f : S.V) :
    ∀ᶠ t in 𝓝 (1:ℝ), t^(n+1) * M.val (R f) (t • x) =
      ∫ r in (0:ℝ)..t, r^n * M.val f (r • x) := by
  have ht : (fun t : ℝ => t • x) ⁻¹' M.B ∈ 𝓝 1 :=
    (M.domain.preimage (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [ht,eventually_ne_nhds one_ne_zero] with t hu hv
  have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun r => r^n * M.val f (r • x)) hv
  rw [mul_zero,mul_one,smul_eq_mul] at hs
  rw [h _ hu f]
  calc
    _ = t * ∫ r in (0:ℝ)..1, (t*r)^n * M.val f ((t*r) • x) := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [smul_smul,mul_comm r t,mul_pow,pow_succ]
      ring
    _ = _ := by rw [hs,mul_inv_cancel_left₀ hv]

lemma shift {R : S.V →L[ℝ] S.V} {n : ℕ} (h : M.Avg R n) (f : S.V) :
    S.E (R f) + (n+1 : S.W)*S.down (R f) = S.down f := by
  apply M.sep
  intro x hx
  have hd := ((hasDerivAt_id' (1:ℝ)).pow (n+1)).mul (M.radial_derivative hx (R f))
  have he := hd.unique ((M.primitive hx f n).congr_of_eventuallyEq (M.dilate h hx f))
  simp only [Pi.pow_apply,one_pow,one_mul,one_smul,mul_one,val,Nat.cast_add,Nat.cast_one] at he
  rw [map_add,map_mul,map_add,map_natCast,map_one,add_comm]
  exact he

lemma radial {R : S.V →L[ℝ] S.V} {n : ℕ} (h : M.Avg R n) : S.Radial R := by
  intro f hf
  apply M.inj
  apply M.sep
  intro x hx
  simp only [map_sum,map_mul,M.coord x hx,map_zero]
  change ∑ i, M.val (R (f i)) x * x i = 0
  simp_rw [h x hx,← intervalIntegral.integral_mul_const]
  have hr (i : I) := (M.regular hx (f i) n).mul_const (x i)
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hr i)]
  refine (intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans
    (by simp)
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hy := M.star hx t (Ioc_subset_Icc_self ht)
  have he := congrArg (fun z => M.ev (t • x) (S.down z)) hf
  simp only [map_sum,map_mul,M.coord _ hy,Pi.smul_apply,smul_eq_mul,map_zero] at he
  apply mul_left_cancel₀ ht.1.ne'
  rw [mul_zero]
  calc
    _ = t^n * ∑ i, M.ev (t • x) (S.down (f i)) * (t*x i) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold val
      ring
    _ = 0 := by rw [he,mul_zero]

lemma first : M.Avg S.J 0 := by
  intro x hx f
  simpa [val] using M.one x hx f

lemma second : M.Avg S.L 1 := by
  intro x hx f
  simpa [val] using M.two x hx f

theorem laws : S.Laws := by
  refine ⟨M.radial M.first,M.radial M.second,M.coord_euler,M.product,?_,?_⟩
  · intro f
    simpa using M.shift M.first f
  intro f
  simpa [one_add_one_eq_two] using M.shift M.second f

end Functions
end Scale

end StationaryEnds.Common
