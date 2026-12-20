module

public import StationaryEnds.RiemannianAppendix.BlowdownErnst

/-!
# The round link by angular Jacobi fields

In geodesic polar coordinates on the unit level, the Jacobi equation
determines the angular lengths up to the first cut. Gauss–Bonnet and the
area formula exclude an early cut in any direction. This proof does not
assume spherical topology, constant curvature or an injectivity radius
bound on the limiting link.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- Geodesic polar data of the unit level. Azimuths outside `[0,2π]`
are not needed. `J` is positive only up to the first cut, not beyond it. -/
structure PolarLink (Y : Type*) (K : Y → ℝ) where
  north : Y
  exp : ℝ → ℝ → Y
  start : ∀ φ, exp 0 φ = north
  cut : ℝ → ℝ
  cut_cont : Continuous cut
  cut_pos : ∀ φ, 0 < cut φ
  J : ℝ → ℝ → ℝ
  J' : ℝ → ℝ → ℝ
  init : ∀ φ, J φ 0 = 0 ∧ J' φ 0 = 1
  pos : ∀ φ t, 0 < t → t < cut φ → 0 < J φ t
  jacobi : ∀ φ t, 0 ≤ t → t < cut φ → HasDerivAt (J φ) (J' φ t) t ∧
    HasDerivAt (J' φ) (-K (exp t φ) * J φ t) t
  genus : ℕ
  gauss_bonnet : (∫ φ in (0 : ℝ)..2*π, ∫ t in (0 : ℝ)..cut φ, K (exp t φ) * J φ t) =
    2 * π * (2 - 2 * (genus : ℝ))

namespace PolarLink

variable {Y : Type*} {K : Y → ℝ} (L : PolarLink Y K)

theorem sine (hK : ∀ y, K y = 1) {t φ : ℝ} (ht : 0 ≤ t) (hc : t < L.cut φ) :
    L.J φ t = sin t := by
  let E := fun u => (L.J φ u - sin u)^2 + (L.J' φ u - cos u)^2
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) : HasDerivAt E 0 u := by
    rw [uIcc_of_le ht] at hu
    obtain ⟨hj,hj'⟩ := L.jacobi φ u hu.1 (hu.2.trans_lt hc)
    rw [hK] at hj'
    have h := (((hj.sub (hasDerivAt_sin u)).pow 2).add ((hj'.sub (hasDerivAt_cos u)).pow 2))
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ))
    hd intervalIntegrable_const
  obtain ⟨h0,h1⟩ := L.init φ
  simp only [E,intervalIntegral.integral_zero,h0,h1,sin_zero,cos_zero,sub_self] at he
  nlinarith [sq_nonneg (L.J' φ t - cos t)]

theorem cut_le_pi (hK : ∀ y, K y = 1) (φ : ℝ) : L.cut φ ≤ π := by
  by_contra! hlt
  have hp := L.pos φ π pi_pos hlt
  rw [L.sine hK pi_pos.le hlt,sin_pi] at hp
  exact lt_irrefl _ hp

def area : ℝ := ∫ φ in (0 : ℝ)..2*π, (1 - cos (L.cut φ))

theorem link_area (hK : ∀ y, K y = 1) : L.genus = 0 ∧ L.area = 4 * π := by
  have hpos (φ : ℝ) : 0 < 1 - cos (L.cut φ) := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (L.cut_le_pi hK φ) (L.cut_pos φ)
    rw [cos_zero] at h
    exact sub_pos.mpr h
  have harea : 0 < L.area :=
    intervalIntegral.integral_pos (by positivity)
      (continuous_const.sub (Real.continuous_cos.comp L.cut_cont)).continuousOn (fun φ _ => (hpos φ).le)
      ⟨0,⟨le_rfl,by positivity⟩,hpos 0⟩
  have hgb : L.area = 2 * π * (2 - 2 * (L.genus : ℝ)) := by
    refine Eq.trans ?_ L.gauss_bonnet
    apply intervalIntegral.integral_congr
    intro φ _
    have hint : (∫ t in (0 : ℝ)..L.cut φ, K (L.exp t φ) * L.J φ t) =
        ∫ t in (0 : ℝ)..L.cut φ, sin t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume (L.cut φ)] with t ht htc
      rw [uIoc_of_le (L.cut_pos φ).le] at htc
      rw [hK,one_mul,L.sine hK htc.1.le (htc.2.lt_of_ne ht)]
    dsimp only
    rw [hint,integral_sin,cos_zero]
  exact genus_zero_of_positive_curvature harea hgb

/-- Every radial direction remains minimizing until the antipode. -/
theorem cut_eq_pi (hK : ∀ y, K y = 1) {φ : ℝ} (hφ : φ ∈ Icc 0 (2*π)) : L.cut φ = π := by
  refine (L.cut_le_pi hK φ).eq_or_lt.resolve_right fun hlt => ?_
  have hlt' := cos_lt_cos_of_nonneg_of_le_pi (L.cut_pos φ).le le_rfl hlt
  rw [cos_pi] at hlt'
  have hh : L.area < ∫ _ in (0 : ℝ)..2*π, (2:ℝ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) (continuous_const.sub (Real.continuous_cos.comp L.cut_cont)).continuousOn continuousOn_const
      (fun x _ => ?_) ⟨φ,hφ,?_⟩
    · linarith [neg_one_le_cos (L.cut x)]
    · linarith
  rw [(L.link_area hK).2,intervalIntegral.integral_const,smul_eq_mul] at hh
  linarith

end PolarLink

end StationaryEnds.RiemannianAppendix.Blowdown
