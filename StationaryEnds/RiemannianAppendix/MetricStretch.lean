module

public import StationaryEnds.RiemannianAppendix.NormalControls

/-!
# Uniform metric stretch of the normalized gradient

In an adapted frame the normalized derivative changes the sign
of the normal row of the Hessian. Thus all components, including
the transverse ones, admit a bound independent of the scale.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace
open Blowdown

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) {f : E3 → ℝ} {x : E3}

theorem component_stretch (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (i j : Fin 3) :
    |g x (C.covD (C.normalized f) x (C.axis f x i)) (C.axis f x j)| =
      |C.components f x i j| / C.gradientSq f x := by
  by_cases hj : j = 2
  · subst j
    have he : g x (C.covD (C.normalized f) x (C.axis f x i)) (C.axis f x 2) =
        -C.components f x i 2 / C.gradientSq f x := by
      rw [C.normalized_pair hf hp,C.normal_pair,ite_eq_left rfl,C.normal,hessian,hessian,
        map_smul,smul_eq_mul,components,hessian]
      have hh := Real.sq_sqrt hp.le
      field_simp
      ring_nf
      linear_combination -2 * g x (C.covD (C.gradient f) x (C.axis f x i)) (C.axis f x 2) * hh
    rw [he,abs_div,abs_neg,abs_of_pos hp]
  rw [C.normalized_pair hf hp,C.normal_pair,ite_eq_right hj,mul_zero,zero_div,sub_zero,
    abs_div,abs_of_pos hp]
  rfl

theorem orthogonal_projection (hp : 0 < C.gradientSq f x) (u : E3) :
    g x (u - (fderiv ℝ f x u) • C.normalized f x) (u - (fderiv ℝ f x u) • C.normalized f x)
      ≤ g x u u := by
  have he : g x (C.normalized f x) (C.normalized f x) = (C.gradientSq f x)⁻¹ := by
    rw [normalized,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← gradientSq]
    field_simp
  have hm : g x (C.normalized f x) u = (C.gradientSq f x)⁻¹ * fderiv ℝ f x u := by
    rw [normalized,map_smul,smul_apply,smul_eq_mul,C.gradient_pair]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,he,hm,
    C.symm x u (C.normalized f x)]
  nlinarith [mul_nonneg (inv_pos.mpr hp).le (sq_nonneg (fderiv ℝ f x u))]

theorem adapted_bound {B : ℝ} (V : E3 → E3)
    (hm : ∀ i j, |g x (C.covD V x (C.axis f x i)) (C.axis f x j)| ≤ B)
    (u : E3) : |g x (C.covD V x u) u| ≤ 9 * B * g x u u := by
  obtain ⟨v,rfl⟩ := frame_onto (C.adapted_ortho f x) u
  have h (i : Fin 3) : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v i
  rw [frame_pairing (C.adapted_ortho f x),real_inner_self_eq_norm_sq]
  conv_lhs => rw [← axes.sum_repr v]
  have hr (i : Fin 3) : axes.repr v i = v i := by simp [axes]
  simp only [hr,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖v‖ * (‖v‖ * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (h _) (mul_le_mul (h _) (hm _ _) (abs_nonneg _) (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    _ = _ := by simp; ring

end MetricConnection

open MetricConnection

namespace Cut.GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {L : ℝ} (F : GradientFlow C Φ T)

def rate (D w L : ℝ) := 9 * (L * (10 * D / w)^2)

theorem rate_nonneg (hL : 0 < L) (D w : ℝ) : 0 ≤ rate D w L := by
  unfold rate
  positivity

theorem stretch (hR : 0 < R) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L)
    (hb : T.Bounds C Φ L) {x : E3} (hx : x ∈ T.strip Φ) (u : E3) :
    |g x (C.covD F.V x u) u| ≤ rate D w L * g x u u := by
  refine C.adapted_bound (f := T.pull Φ) (B := L * (10 * D / w)^2) _ ?_ u
  intro i j
  rw [F.covD_eq hx,C.component_stretch (F.regular x hx) (F.positive x hx)]
  have he : |C.components (T.pull Φ) x i j| / C.gradientSq (T.pull Φ) x =
      |T.metricHessian C Φ (Φ x) i j| * (1 / T.q (Φ x)^2) := by
    rw [RegularCut.metricHessian,Φ.symm_apply_apply,abs_mul,abs_of_pos (by positivity : 0 < R^2),
      F.q_sq hx]
    field_simp
  rw [he]
  exact mul_le_mul (hb.hessian _ hx i j) (Collars.inverse_square hw hD hx) (by positivity) hL.le

end Cut.GradientFlow


namespace Evolutions.FullFlow

variable {g : E3 → Bil3} {V : E3 → E3} (Y : FullFlow V) (hV : ContDiff ℝ ∞ V)
variable (C : MetricConnection g)

def energy (g : E3 → Bil3) (x u : E3) (s : ℝ) :=
  g (Y.map (x,s)) (Y.spaceD x s u) (Y.spaceD x s u)

theorem initial_energy (x u : E3) : Y.energy g x u 0 = g x u u := by
  rw [energy,Y.zero,Y.spaceD_zero]
  rfl

include hV C

theorem energy_pos (x : E3) {u : E3} (hu : u ≠ 0) (s : ℝ) :
    0 < Y.energy g x u s := by
  apply C.pos
  intro he
  have hh := DFunLike.congr_fun (Y.spaceD_compose hV x s (-s)) u
  rw [add_neg_cancel,Y.spaceD_zero,ContinuousLinearMap.comp_apply,he,map_zero] at hh
  exact hu hh

theorem energy_deriv (x u : E3) (s : ℝ) :
    HasDerivAt (Y.energy g x u)
      (2 * g (Y.map (x,s)) (C.covD V (Y.map (x,s)) (Y.spaceD x s u)) (Y.spaceD x s u)) s := by
  have hd := Y.stretch hV C (Y.map (x,s)) (Y.spaceD x s u) (Y.spaceD x s u)
  rw [C.symm _ (Y.spaceD x s u) _,← two_mul,← sub_self s] at hd
  refine (HasDerivAt.comp_sub_const s s hd).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => by
    dsimp only [energy]
    rw [Y.compose hV,← ContinuousLinearMap.comp_apply (Y.spaceD _ (t-s)) (Y.spaceD x s),
      ← Y.spaceD_compose hV,
      show s + (t-s) = t by ring]

end Evolutions.FullFlow

end StationaryEnds.RiemannianAppendix
