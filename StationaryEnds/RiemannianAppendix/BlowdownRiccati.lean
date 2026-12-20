module

public import StationaryEnds.RiemannianAppendix.BlowdownRadialShift

/-!
# The traced Riccati equation from metric curvature

The radial curvature is computed in the same angular coordinates as
the derivative of the area. Combining both traces with nonnegative
Ricci curvature gives equality and forces the shape to be scalar.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection

namespace Chart

variable {H : E3 → Bil3} {t : ℝ} {x : E3}

def rate (H : E3 → Bil3) (x : E3) (i : Fin 3) :=
  dual i (fderiv ℝ (MetricConnection.christoffel H) x (base 0) (base i) (base 0))

namespace Radial

variable (h : ∀ᶠ z in 𝓝 x, Radial H t z)

include h

lemma acceleration (a : E3) :
    fderiv ℝ (MetricConnection.christoffel H) x a (base 0) (base 0) = 0 := by
  have hx := h.self_of_nhds
  have hd := gamma_deriv hx.pos hx.smooth a (base 0) (base 0)
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:E3)).congr_of_eventuallyEq
    (((line x a).eventually h).mono fun _ hq => hq.geodesic))

lemma rate_deriv (i : Fin 3) :
    HasDerivAt (fun s : ℝ => P H (x + s • base 0) i i) (rate H x i) 0 := by
  have hx := h.self_of_nhds
  have hd := gamma_deriv hx.pos hx.smooth (base 0) (base i) (base 0)
  apply ((dual i).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  exact ((line x (base 0)).eventually h).mono fun _ hh =>
    congrArg (dual i) (hh.torsion (base 0) (base i))

lemma R_radial (i : Fin 3) :
    dual i (R H x (base i) (base 0) (base 0)) =
      -(rate H x i) - (P H x 1 i * P H x i 1 + P H x 2 i * P H x i 2) := by
  have hx := h.self_of_nhds
  rw [R_apply]
  dsimp only
  rw [acceleration h,hx.torsion (base i) (base 0)]
  have hg : MetricConnection.christoffel H x (base 0) (base 0) = 0 := hx.geodesic
  have hs : MetricConnection.christoffel H x (base 0) (base i) =
      P H x 1 i • base 1 + P H x 2 i • base 2 := hx.expand_shape i
  rw [hg,map_zero,add_zero,zero_sub,hs,map_add,map_smul,map_smul,map_sub,map_neg,
    map_add,map_smul,map_smul]
  rfl

theorem riccati :
    Ric H x (base 0) (base 0) =
      -(rate H x 1 + rate H x 2) -
        (P H x 1 1 ^ 2 + P H x 2 2 ^ 2 + 2 * P H x 1 2 * P H x 2 1) := by
  rw [Ric,Fin.sum_univ_three,R_zero,map_zero,R_radial h 1,R_radial h 2]
  ring

omit h in
lemma rates (hh : ∀ᶠ z in 𝓝 (0:E3), Radial H t z)
    (hm : ∀ᶠ d in 𝓝 (0:ℝ), P H (d • base 0) 1 1 + P H (d • base 0) 2 2 =
      2 / (1+d)) :
    rate H 0 1 + rate H 0 2 = -2 := by
  have hd := (rate_deriv hh 1).fun_add (rate_deriv hh 2)
  have he : HasDerivAt (fun d : ℝ => 2 / (1+d)) (-2) 0 := by
    convert (hasDerivAt_const (0:ℝ) (2:ℝ)).fun_div
      ((hasDerivAt_id' (0:ℝ)).const_add 1) (by norm_num) using 1
    norm_num
  simp only [zero_add] at hd
  exact hd.unique (he.congr_of_eventuallyEq hm)

omit h in
lemma shear_eq {a b c p q r s : ℝ} (ha : 0 < a) (hd : 0 < a*c - b^2)
    (hr : a*q + b*s = b*p + c*r) (hp : p+s = 2)
    (hb : p^2 + s^2 + 2*q*r ≤ 2) :
    p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1 := by
  have hh : (p-s)^2 + 4*q*r ≤ 0 := by nlinarith [congrArg (fun z : ℝ => z^2) hp]
  have h₁ : (a*(p-s) + 2*b*r)^2 + 4*(a*c-b^2)*r^2 =
      a^2 * ((p-s)^2 + 4*q*r) := by
    linear_combination -4*a*r*hr
  have h₂ : (a*(p-s) + 2*b*r)^2 + 4*(a*c-b^2)*r^2 ≤ 0 :=
    h₁.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hh)
  have hr' : r = 0 := by
    by_contra hn
    have h₃ : 0 < 4*(a*c-b^2)*r^2 := mul_pos (mul_pos (by norm_num) hd) (sq_pos_of_ne_zero hn)
    linarith [sq_nonneg (a*(p-s) + 2*b*r)]
  rw [hr',mul_zero,add_zero] at hh
  have h₄ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  have h₅ : q = 0 := by
    rw [hr',mul_zero,add_zero,h₄] at hr
    exact (mul_eq_zero.mp (by linarith : a*q = 0)).resolve_left ha.ne'
  exact ⟨by linarith,h₅,hr',by linarith⟩

omit h in
lemma rigidity (hh : ∀ᶠ z in 𝓝 (0:E3), Radial H t z)
    (hm : ∀ᶠ d in 𝓝 (0:ℝ), P H (d • base 0) 1 1 + P H (d • base 0) 2 2 =
      2 / (1+d)) (hd : 0 < minor (H 0)) (hR : 0 ≤ Ric H 0 (base 0) (base 0)) :
    shape H 0 (base 1) = base 1 ∧ shape H 0 (base 2) = base 2 ∧
    Ric H 0 (base 0) (base 0) = 0 := by
  have hx := hh.self_of_nhds
  have he := riccati hh
  rw [rates hh hm] at he
  have ha : 0 < Q H 0 1 1 := hx.pos _ (base_ne_zero 1)
  have hp := hm.self_of_nhds
  rw [zero_smul,add_zero,div_one] at hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shear_eq ha (show 0 < Q H 0 1 1 * Q H 0 2 2 -
    Q H 0 1 2 ^ 2 from hd) hx.relation hp (by linarith)
  rw [hx.expand_shape 1,hx.expand_shape 2,h₁,h₂,h₃,h₄]
  rw [h₁,h₂,h₃,h₄] at he
  norm_num [he]

end Radial

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
