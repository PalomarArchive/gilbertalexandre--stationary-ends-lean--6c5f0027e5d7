module

public import StationaryEnds.Completion.SurfaceSymbol

/-!
# Metric chords and their diagonal cancellations

For the symmetric average of the endpoint metrics the leading drift
in the chord differential is quadratic. Its tangent squared norm differs
from the chord by a quartic term. The two weighted defects are expressed
in smooth fixed coordinates before taking any singular quotients.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) (f : E3 → ℝ)
  {S : Set E3} {x : E3}

/-- The arithmetic mean of the endpoint squared lengths. -/
def spanSq (g : E3 → Bil3) (x y : E3) :=
  (g x (x-y) (x-y) + g y (x-y) (x-y)) / 2

theorem spanSq_swap (g : E3 → Bil3) (x y : E3) : spanSq g x y = spanSq g y x := by
  rw [spanSq,spanSq,← neg_sub x y]
  simp only [map_neg,neg_apply,neg_neg,add_comm]

include C in
theorem spanSq_pos {x y : E3} (h : x ≠ y) : 0 < spanSq g x y :=
  half_pos (add_pos (C.pos _ _ (sub_ne_zero.mpr h)) (C.pos _ _ (sub_ne_zero.mpr h)))

include C in
theorem spanSq_nn (x y : E3) : 0 ≤ spanSq g x y := by
  rcases eq_or_ne x y with h|h
  · simp [spanSq,h]
  exact (spanSq_pos C h).le

include C in
theorem spanSq_smooth (y : E3) : ContDiff ℝ ∞ (fun x => spanSq g x y) := by
  have hd : ContDiff ℝ ∞ (fun x : E3 => x-y) := by fun_prop
  exact (((C.smooth.clm_apply hd).clm_apply hd).add
    ((contDiff_const.clm_apply hd).clm_apply hd)).div_const _

def remainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : E3 → V) (x y : E3) :=
  h y - h x + fderiv ℝ h x (x-y)

def drift (x y v : E3) :=
  (remainder g x y v (x-y) - g x (C.Γ x (x-y) (x-y)) v) / 2

include C in
theorem spanSq_first (x y a : E3) :
    fderiv ℝ (fun z => spanSq g z y) x a =
      (g x (x-y) a + g y (x-y) a) + fderiv ℝ g x a (x-y) (x-y) / 2 := by
  have hd := (along (differentiable_id (𝕜 := ℝ) (E := E3)) x a).sub_const y
  have hg := along (C.smooth.differentiable (by simp)) x a
  have hy := hasDerivAt_const (0:ℝ) (g y)
  have he := (((hg.clm_apply hd).clm_apply hd).fun_add
    ((hy.clm_apply hd).clm_apply hd)).div_const (2:ℝ)
  have hs := along ((spanSq_smooth C y).differentiable (by simp)) x a
  rw [hs.unique he]
  simp only [id_eq,fderiv_id,ContinuousLinearMap.id_apply,zero_smul,add_zero,zero_apply,add_apply]
  rw [C.symm x a,C.symm y a]
  ring

theorem spanSq_drift (x y a : E3) :
    fderiv ℝ (fun z => spanSq g z y) x a / 2 = g x (x-y) a + drift C x y a := by
  rw [spanSq_first C,drift,remainder,add_apply,sub_apply,add_apply,sub_apply,
    C.symm x a,C.symm y a,C.metric x a,C.metric x (x-y),C.torsion x a,
    C.symm x (x-y) (C.Γ x (x-y) a),C.symm x a]
  ring

include C in
theorem dg_symm (x a b c : E3) :
    fderiv ℝ g x a b c = fderiv ℝ g x a c b := by
  rw [C.metric,C.metric,C.symm x (C.Γ x a b),C.symm x b]
  ring

theorem spanSq_second (x y a b : E3) :
    fderiv ℝ (fderiv ℝ (fun z => spanSq g z y)) x a b =
      2 * (g x a b + g x (C.Γ x a b) (x-y)) + remainder g x y a b +
      fderiv ℝ (fderiv ℝ g) x a b (x-y) (x-y) / 2 := by
  have hd := (along (differentiable_id (𝕜 := ℝ) (E := E3)) x a).sub_const y
  have hg := along (C.smooth.differentiable (by simp)) x a
  have hy := hasDerivAt_const (0:ℝ) (g y)
  have hb := hasDerivAt_const (0:ℝ) b
  have h₂ := along ((C.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x a
  have he := (((hg.clm_apply hd).clm_apply hb).fun_add
    ((hy.clm_apply hd).clm_apply hb)).fun_add
      ((((h₂.clm_apply hb).clm_apply hd).clm_apply hd).div_const (2:ℝ))
  have hs := (along (((spanSq_smooth C y).fderiv_right (m := ∞)
    (by simp)).differentiable (by simp)) x a).clm_apply hb
  have hv := hs.unique (he.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => spanSq_first C (x+t•a) y b)))
  simp only [id_eq,fderiv_id,ContinuousLinearMap.id_apply,zero_smul,add_zero,zero_apply,add_apply,
    map_zero,zero_add] at hv
  rw [hv,dg_symm C x b (x-y) a,remainder,add_apply,sub_apply,add_apply,sub_apply,
    C.metric x a,C.metric x b,C.metric x (x-y),C.torsion x b a,C.torsion x (x-y) a,
    C.torsion x (x-y) b,C.symm x a (C.Γ x b (x-y)),C.symm x (x-y) (C.Γ x a b)]
  ring

def normalDrift (x y : E3) :=
  (C.gradientSq f x)⁻¹ * remainder f x y + drift C x y (C.normalized f x)

theorem MetricLevel.normalDrift_eq (G : MetricLevel C f S) (hx : x ∈ S) {y : E3}
    (hy : y ∈ S) :
    normalDrift C f x y = fderiv ℝ (fun z => spanSq g z y) x (C.normalized f x) / 2 := by
  obtain ⟨t,ht⟩ := G.levelEq
  rw [spanSq_drift C,normalDrift,remainder,(ht x hx).self_of_nhds.mp hx,
    (ht y hy).self_of_nhds.mp hy,sub_self,zero_add,C.symm x (x-y),normalized,map_smul,
    smul_apply,smul_eq_mul,C.gradient_pair]

def radialTrace (x y : E3) :=
  ∑ i, ∑ j, symbol C f x i j *
    (drift C x y (C.Γ x (ev i) (ev j)) +
      C.hessian f x (ev i) (ev j) * normalDrift C f x y -
      remainder g x y (ev i) (ev j) / 2 -
      fderiv ℝ (fderiv ℝ g) x (ev i) (ev j) (x-y) (x-y) / 4)

def radialSquare (x y : E3) :=
  C.gradientSq f x * normalDrift C f x y ^ 2 -
    (∑ i, drift C x y (ev i) * drift C x y (dualAxis C i x)) -
    remainder g x y (x-y) (x-y) / 2

theorem MetricLevel.trace_eq (G : MetricLevel C f S) (hx : x ∈ S) {y : E3} (hy : y ∈ S) :
    metricLaplace C f (fun z => spanSq g z y) x = 2 * (2 - radialTrace C f x y) := by
  have hg : (∑ i, ∑ j, symbol C f x i j * g x (ev i) (ev j)) = 2 := by
    rw [contract_symbol C f (G.positive _ hx),C.axis_pair,C.axis_pair]
    norm_num
  rw [metricLaplace_symbol C f (G.smoothLevel x hx) (G.positive x hx),radialTrace]
  conv_rhs => arg 2; arg 1; rw [← hg]
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [surfaceHessian,adjustment,map_add,map_smul,smul_eq_mul,spanSq_second C,
    G.normalDrift_eq C f hx hy]
  have he := spanSq_drift C x y (C.Γ x (ev i) (ev j))
  rw [C.symm x (x-y)] at he
  linear_combination -2 * symbol C f x i j * he

theorem MetricLevel.square_eq (G : MetricLevel C f S) (hx : x ∈ S) {y : E3} (hy : y ∈ S) :
    (fderiv ℝ (fun z => spanSq g z y) x (C.axis f x 0))^2 +
      (fderiv ℝ (fun z => spanSq g z y) x (C.axis f x 1))^2 =
      4 * (spanSq g x y - radialSquare C f x y) := by
  have he := square_split C f (G.positive x hx) (x-y)
    ((1/2:ℝ) • fderiv ℝ (fun z => spanSq g z y) x) (drift C x y)
    (fun a => by rw [smul_apply,smul_eq_mul,one_div,inv_mul_eq_div,spanSq_drift C])
  simp only [smul_apply,smul_eq_mul] at he
  rw [radialSquare,G.normalDrift_eq C f hx hy]
  have hu : g x (x-y) (x-y) + 2 * drift C x y (x-y) =
      spanSq g x y + remainder g x y (x-y) (x-y) / 2 := by
    rw [spanSq,drift,remainder,add_apply,sub_apply,add_apply,sub_apply,C.metric,
      C.symm x (x-y) (C.Γ x (x-y) (x-y))]
    ring
  rw [hu] at he
  linear_combination 4*he

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
