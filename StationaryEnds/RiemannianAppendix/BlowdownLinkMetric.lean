module

public import StationaryEnds.RiemannianAppendix.BlowdownShape

/-!
# The intrinsic connection of the unit section

At radius one the projection of the metric onto the fixed angular level
extends the leaf metric as an orthogonal product with a line. Its
connection is the tangential component of the ambient connection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection

namespace Chart

variable {H : E3 → Bil3} {x a b c : E3}

def tangent : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (dual 0).smulRight (base 0)

lemma tangent_eq (u : E3) : tangent u = u - dual 0 u • base 0 := rfl

lemma tangent_fixed (h : dual 0 a = 0) : tangent a = a := by simp [tangent_eq,h]

lemma tangent_eq_transverse (u : E3) : tangent u = transverse u := by
  apply split.injective
  rw [tangent_eq,transverse,split.apply_symm_apply,dual_zero,map_sub,map_smul,split_base₀]
  ext <;> simp

def leaf (H : E3 → Bil3) := H ∘ tangent

def K (H : E3 → Bil3) : ℝ :=
  dual 1 (R (leaf H) 0 (base 1) (base 2) (base 2))

lemma leaf_zero (H : E3 → Bil3) : leaf H 0 = H 0 := by simp [leaf]

namespace Radial

variable (h : Radial H 1 x) (hx : dual 0 x = 0)

include h hx

lemma leaf_smooth : ContDiffAt ℝ ∞ (leaf H) x :=
  (show ContDiffAt ℝ ∞ H (tangent x) by rw [tangent_fixed hx]; exact h.smooth).comp x
    tangent.contDiff.contDiffAt

lemma leaf_deriv (a : E3) : fderiv ℝ (leaf H) x a = fderiv ℝ H x (tangent a) := by
  have hd : DifferentiableAt ℝ H (tangent x) := by
    rw [tangent_fixed hx]
    exact h.smooth.differentiableAt (by simp)
  rw [leaf,fderiv_comp x hd tangent.differentiableAt,tangent_fixed hx,
    tangent.fderiv,ContinuousLinearMap.comp_apply]

lemma leaf_pos : ∀ v, v ≠ 0 → 0 < leaf H x v v := by
  rw [leaf,Function.comp_apply,tangent_fixed hx]
  exact h.pos

lemma leaf_connection (ha : dual 0 a = 0) (hb : dual 0 b = 0) :
    MetricConnection.christoffel (leaf H) x a b =
      MetricConnection.christoffel H x a b + H x (shape H x a) b • base 0 := by
  apply h.ext
  intro c
  have hh := koszul (leaf_pos h hx) a b c
  rw [leaf_deriv h hx,leaf_deriv h hx,leaf_deriv h hx,tangent_fixed ha,tangent_fixed hb,
    tangent_eq,map_sub (fderiv ℝ H x),sub_apply,sub_apply,map_smul,smul_apply,smul_apply,
    smul_eq_mul,h.evolution] at hh
  conv_lhs at hh => rw [show leaf H x = H x by simp [leaf,tangent_fixed hx]]
  rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,h.radial.self_of_nhds]
  linarith [koszul h.pos a b c]

lemma leaf_transverse (ha : dual 0 a = 0) (hb : dual 0 b = 0) :
    dual 0 (MetricConnection.christoffel (leaf H) x a b) = 0 := by
  have hh := koszul h.pos a b (base 0)
  rw [h.radial_const',h.radial_const',h.evolution,h.symmetric.self_of_nhds,
    h.radial.self_of_nhds] at hh
  rw [leaf_connection h hx ha hb,map_add,map_smul,smul_eq_mul,
    show dual 0 (base 0) = 1 by simp]
  linarith

lemma leaf_pair (ha : dual 0 a = 0) (hb : dual 0 b = 0) :
    dual 1 (MetricConnection.christoffel (leaf H) x a b) =
      dual 1 (MetricConnection.christoffel H x a b) := by
  rw [leaf_connection h hx ha hb]
  simp

lemma leaf_product (ha : dual 0 a = 0) (hb : dual 0 b = 0) (hc : dual 0 c = 0) :
    dual 1 (MetricConnection.christoffel (leaf H) x a
        (MetricConnection.christoffel (leaf H) x b c)) =
      dual 1 (MetricConnection.christoffel H x a (MetricConnection.christoffel H x b c)) +
        H x (shape H x b) c * dual 1 (shape H x a) := by
  rw [leaf_pair h hx ha (leaf_transverse h hx hb hc),leaf_connection h hx hb hc,
    map_add,map_smul,map_add,map_smul,smul_eq_mul,h.torsion a (base 0)]
  rfl

omit h in
lemma leaf_diff (hr : ∀ᶠ z in 𝓝 x, Radial H 1 z)
    (ha : dual 0 a = 0) (hb : dual 0 b = 0) (hc : dual 0 c = 0) :
    dual 1 (fderiv ℝ (MetricConnection.christoffel (leaf H)) x a b c) =
      dual 1 (fderiv ℝ (MetricConnection.christoffel H) x a b c) := by
  have h₁ := hr.self_of_nhds
  have hd := gamma_deriv (leaf_pos h₁ hx) (leaf_smooth h₁ hx) a b c
  have ht := gamma_deriv h₁.pos h₁.smooth a b c
  apply ((dual 1).hasFDerivAt.comp_hasDerivAt 0 hd).unique
  apply ((dual 1).hasFDerivAt.comp_hasDerivAt 0 ht).congr_of_eventuallyEq
  filter_upwards [(line x a).eventually hr] with s hs
  exact leaf_pair hs (by simp [hx,ha]) hb hc

omit h hx in
theorem gauss (hr : ∀ᶠ z in 𝓝 (0:E3), Radial H 1 z) (h₀ : H 0 = flatMetric)
    (h₁ : shape H 0 (base 1) = base 1) (h₂ : shape H 0 (base 2) = base 2) :
    K H = dual 1 (R H 0 (base 1) (base 2) (base 2)) + 1 := by
  have hp := hr.self_of_nhds
  have ht : dual 0 (base 1) = 0 := by simp
  have hu : dual 0 (base 2) = 0 := by simp
  have hx : dual 0 0 = 0 := map_zero _
  rw [K,R_apply,R_apply]
  dsimp only
  simp only [map_sub,map_add]
  rw [leaf_diff hx hr ht hu hu,leaf_diff hx hr hu ht hu,leaf_product hp hx ht hu hu,
    leaf_product hp hx hu ht hu,h₁,h₂,h₀,flat_dual,flat_dual]
  norm_num
  ring

end Radial

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
