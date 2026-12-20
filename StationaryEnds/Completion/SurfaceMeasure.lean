module

public import StationaryEnds.Completion.SurfacePotential

/-!
# Uniform integrability of inverse chord length

Stokes applied to the regularized logarithm bounds a positive
approximate identity uniformly. Its dyadic sum controls the integral
of inverse distance in any small ball without a choice of area charts.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {t : ℝ}

theorem source_positive (ht : 0 < t) (x y : E3) : 0 < source t x y := by
  have h := chord_nn x y
  unfold source
  positivity

theorem source_comm (t : ℝ) (x y : E3) : source t x y = source t y x := by
  rw [source,source,chord_swap]

theorem source_continuous (ht : 0 < t) (x : E3) :
    Continuous (fun y : S => source t x y) := by
  have hc : Continuous (fun y : S => chord x y.val) :=
    ((continuous_const.sub continuous_subtype_val).norm.pow 2)
  exact continuous_const.div ((hc.add continuous_const).pow 2)
    (fun y => pow_ne_zero _ (add_pos_of_nonneg_of_pos (chord_nn x y) ht).ne')

theorem joint_positive {f : Family} (T : Regular S N f)
    (ht : t ∈ Ioc (0:ℝ) 1) (x : S) :
    Continuous (fun y : S => f t x y) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (T.joint _ (Ioc_subset_Icc_self ht) _ x.property _ y.property
    (add_pos_of_nonneg_of_pos (chord_nn x y) ht.1)).continuousAt.comp
    (f := fun z : S => (t,x.val,z.val)) (by fun_prop)

theorem compact_integrable {V : Type*} [NormedAddCommGroup V] [IsFiniteMeasure σ]
    {f : S → V} (hs : IsCompact S) (hc : Continuous f) : Integrable f σ := by
  have := isCompact_iff_compactSpace.mp hs
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Balanced.source (W : Balanced S N σ) (G : Bounded S N C)
    (ht : t ∈ Ioc (0:ℝ) 1) (x : S) :
    (∫ y : S, Surface.source t x y ∂σ) = ∫ y : S, kernel N C t y x ∂σ := by
  have := W.finite
  have hd := W.lap (fun y => potential (adjust (coefficient C)) t y x)
    (fun _ _ => (potential_smooth (adjust_smooth _) ht.1 _).contDiffAt.of_le (by simp))
  have he : (fun y : S => laplace N (fun z => potential (adjust (coefficient C)) t z x) y)
      = (fun y : S => Surface.source t x y - kernel N C t y x) := funext fun y => by
    rw [source_comm t x y]
    exact G.laplace_profile y.property (adjust_smooth _) _ ht.1
  have hs := compact_integrable (σ := σ) G.compact
    (source_continuous (S := S) ht.1 x)
  have hk := compact_integrable (σ := σ) G.compact
    (joint_positive (kernel_swap_tame G).toRegular ht x)
  rw [he,integral_sub hs hk,sub_eq_zero] at hd
  exact hd

theorem Balanced.uniform (W : Balanced S N σ) (G : Bounded S N C) :
    ∃ L > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ x : S, (∫ y : S, Surface.source t x y ∂σ) ≤ L := by
  have := W.finite
  obtain ⟨A,hA,h⟩ := (kernel_swap_tame G).size
  refine ⟨σ.real univ * A + 1,by positivity,?_⟩
  intro t ht x
  rw [W.source G ht x]
  have hk := compact_integrable (σ := σ) G.compact
    (joint_positive (kernel_swap_tame G).toRegular ht x)
  refine (integral_mono hk (integrable_const A) (fun y =>
    (le_abs_self _).trans (h t (Ioc_subset_Icc_self ht) _ x.property _ y.property))).trans ?_
  simp

theorem Balanced.atomless (W : Balanced S N σ) (G : Bounded S N C) : NullSingletonClass σ := by
  have := W.finite
  obtain ⟨L,hL,h⟩ := W.uniform G
  constructor
  intro x
  rw [← measureReal_eq_zero_iff]
  by_contra hp
  have ha : 0 < σ.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  let t := min 1 (σ.real {x}/L)
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨by unfold t; positivity,min_le_left _ _⟩
  have hk := compact_integrable (σ := σ) G.compact
    (source_continuous (S := S) ht.1 x)
  have hi := (setIntegral_le_integral (s := {x}) hk
    (ae_of_all _ fun y => (source_positive ht.1 x y).le)).trans (h _ ht x)
  rw [integral_singleton,smul_eq_mul,Surface.source,Surface.chord,sub_self,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),zero_add,← mul_div_assoc,div_le_iff₀ (by exact pow_pos ht.1 2)] at hi
  have hb := (le_div_iff₀ hL).mp (show t ≤ σ.real {x}/L from min_le_right _ _)
  nlinarith only [mul_pos ha ht.1,mul_le_mul_of_nonneg_right hb ht.1.le,hi]

def limb (r : ℝ) (x : E3) (n : ℕ) (y : E3) :=
  let a := r * (1/2)^n
  4*a * source (a^2) x y

variable {r : ℝ}

theorem limb_pos (hr : 0 < r) (x : E3) (n : ℕ) (y : E3) : 0 < limb r x n y :=
  mul_pos (by positivity) (source_positive (by positivity) x y)

theorem limb_major (hr : 0 < r) {x y : E3} (hx : ‖x-y‖ ≤ r) :
    ‖x-y‖⁻¹ ≤ ∑' n, limb r x n y := by
  have hp (n : ℕ) := (limb_pos hr x n y).le
  by_cases he : x = y
  · rw [he,sub_self,norm_zero,inv_zero]
    exact tsum_nonneg (fun n => (limb_pos hr y n y).le)
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hs : Summable (fun n => limb r x n y) := by
    refine Summable.of_nonneg_of_le hp (f := fun n => (8 * r^3 / chord x y^2) * (1/2)^n)
      ?_ ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    intro n
    let a := r * (1/2)^n
    have ha : 0 < a := by unfold a; positivity
    have hu : a ≤ r :=
      mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hc := chord_pos he
    change 4*a * (2*a^2/(chord x y+a^2)^2) ≤ _
    calc
      _ = 8*a*a^2 / (chord x y + a^2)^2 := by ring
      _ ≤ 8*a*r^2 / (chord x y)^2 := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by unfold a; ring
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hr) ((div_le_one hr).mpr hx)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  let a := r * (1/2)^n
  have ha : 0 < a := by unfold a; positivity
  have hu : ‖x-y‖ ≤ a := by unfold a; rw [mul_comm]; exact (div_le_iff₀ hr).mp hn'
  have hl : a < 2 * ‖x-y‖ := by
    rw [pow_succ,lt_div_iff₀ hr] at hn
    unfold a
    linarith
  refine le_trans ?_ (hs.le_tsum n fun j _ => hp j)
  change ‖x-y‖⁻¹ ≤ 4*a * (2*a^2/(‖x-y‖^2+a^2)^2)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),inv_mul_le_iff₀ hd]
  calc
    _ ≤ (a^2+a^2)^2 := by gcongr
    _ = a * (4*a*a^2) := by ring
    _ ≤ 2 * ‖x-y‖ * (4*a*a^2) := by gcongr
    _ = _ := by ring

theorem Balanced.majorant (W : Balanced S N σ) (G : Bounded S N C) :
    ∃ M > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : S, ∃ b : S → ℝ, Integrable b σ ∧
      (∀ y, 0 ≤ b y) ∧ (∀ y : S, ‖x.val-y.val‖ ≤ r → ‖x.val-y.val‖⁻¹ ≤ b y) ∧
      (∫ y, b y ∂σ) ≤ M*r := by
  have := W.finite
  obtain ⟨L,hL,h⟩ := W.uniform G
  refine ⟨8*L,by positivity,?_⟩
  intro r hr x
  let F : ℕ → S → ℝ := fun n y => limb r x n y
  let a : ℕ → ℝ := fun n => r * (1/2)^n
  have ha (n : ℕ) : (a n)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos (mul_pos hr.1 (by positivity)) 2,pow_le_one₀
      (mul_nonneg hr.1.le (by positivity)) ((mul_le_of_le_one_right hr.1.le
        (pow_le_one₀ (by norm_num) (by norm_num))).trans hr.2)⟩
  have hp (n : ℕ) (y : S) : 0 < F n y := limb_pos hr.1 _ _ _
  have hi (n : ℕ) : Integrable (F n) σ :=
    (compact_integrable G.compact (source_continuous (ha n).1 x)).const_mul (4*a n)
  have hb (n : ℕ) : (∫ y, F n y ∂σ) ≤ (4*r*L)*(1/2)^n := by
    change (∫ y : S, 4*a n * Surface.source (a n^2) x y ∂σ) ≤ _
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h _ (ha n) x)
      (mul_nonneg (by norm_num) (mul_nonneg hr.1.le (by positivity)))).trans ?_
    exact le_of_eq (by ring)
  have hs : Summable (fun n : ℕ => (4*r*L)*(1/2)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hn (n : ℕ) : 0 ≤ ∫ y, F n y ∂σ := integral_nonneg fun y => (hp n y).le
  have hs' := Summable.of_nonneg_of_le hn hb hs
  have he : Summable (fun n => ∫ y, ‖F n y‖ ∂σ) := by
    simp only [Real.norm_eq_abs,abs_of_pos (hp _ _)]
    exact hs'
  have hh := integral_tsum_of_summable_integral_norm hi he
  refine ⟨fun y => ∑' n, F n y,?_,fun y => tsum_nonneg fun n => (hp n y).le,
    fun y hy => limb_major hr.1 hy,?_⟩
  · have hm : 0 < ∫ y, F 0 y ∂σ := by
      rw [integral_pos_iff_support_of_nonneg (fun y => (hp 0 y).le) (hi 0)]
      have hw : Function.support (F 0) = univ := eq_univ_of_forall (fun y => (hp 0 y).ne')
      rw [hw]
      exact W.positive
    by_contra e
    have hl := hs'.tsum_pos hn 0 hm
    rw [hh,integral_undef e] at hl
    exact lt_irrefl _ hl
  · rw [← hh]
    refine (hs'.tsum_le_tsum hb hs).trans ?_
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact le_of_eq (by ring)

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
