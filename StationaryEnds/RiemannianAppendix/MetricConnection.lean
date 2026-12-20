module

public import StationaryEnds.RiemannianAppendix.MetricTransition

/-!
# Coordinate Levi-Civita calculus on the three-dimensional end

The metric and connection are fields of continuous multilinear maps.
Torsion freeness and metric compatibility characterize the Christoffel
field. Differentiating compatibility and commuting ordinary derivatives
give skew-adjointness of curvature.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace

abbrev ChristoffelField := E3 → E3 →L[ℝ] E3 →L[ℝ] E3

structure MetricConnection (g : E3 → Bil3) where
  Γ : ChristoffelField
  smooth : ContDiff ℝ ∞ g
  smoothΓ : ContDiff ℝ ∞ Γ
  symm : ∀ x u v, g x u v = g x v u
  pos : ∀ x u, u ≠ 0 → 0 < g x u u
  torsion : ∀ x u v, Γ x u v = Γ x v u
  metric : ∀ x u v w, fderiv ℝ g x u v w = g x (Γ x u v) w + g x v (Γ x u w)

namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

include C in
theorem ext_vec (x u v : E3) (h : ∀ w, g x u w = g x v w) : u = v := by
  by_contra hn
  have hp := C.pos x (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub (g x) u v,sub_apply,h,sub_self] at hp
  exact (lt_irrefl _) hp

theorem koszul (x u v w : E3) :
    2*g x (C.Γ x u v) w = fderiv ℝ g x u v w + fderiv ℝ g x v u w -
      fderiv ℝ g x w u v := by
  rw [C.metric,C.metric,C.metric,C.torsion x v u,C.torsion x w u,C.torsion x w v,
    C.symm x v (C.Γ x u w)]
  ring

theorem unique (D : MetricConnection g) : C.Γ = D.Γ := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  apply C.ext_vec
  intro w
  linarith [C.koszul x u v w,D.koszul x u v w]

variable {q u v : ℝ → E3} {p a b : E3} {t : ℝ}

theorem product_rule (hq : HasDerivAt q p t) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => g (q s) (u s) (v s))
      (g (q t) (a + C.Γ (q t) p (u t)) (v t) +
       g (q t) (u t) (b + C.Γ (q t) p (v t))) t := by
  have hd := ((C.smooth.differentiable (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t hq)
  refine ((hd.clm_apply hu).clm_apply hv).congr_deriv ?_
  simp only [Function.comp_apply,add_apply,C.metric,map_add]
  ring

theorem connection_rule (hq : HasDerivAt q p t) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => C.Γ (q s) (u s) (v s))
      (fderiv ℝ C.Γ (q t) p (u t) (v t) + C.Γ (q t) a (v t) + C.Γ (q t) (u t) b) t := by
  have hd := ((C.smoothΓ.differentiable (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t hq)
  refine ((hd.clm_apply hu).clm_apply hv).congr_deriv ?_
  simp only [Function.comp_apply,add_apply]

theorem geodesic_speed (hq : HasDerivAt q p t) (hu : HasDerivAt u (-(C.Γ (q t) p (u t))) t) :
    HasDerivAt (fun s => g (q s) (u s) (u s)) 0 t := by
  simpa using C.product_rule hq hu hu

def curvature (x a b c : E3) :=
  fderiv ℝ C.Γ x a b c - fderiv ℝ C.Γ x b a c +
    C.Γ x a (C.Γ x b c) - C.Γ x b (C.Γ x a c)

theorem curvature_same (x a b : E3) : C.curvature x a a b = 0 := by
  simp [curvature]

theorem curvature_swap (x a b c : E3) : C.curvature x a b c = -C.curvature x b a c := by
  unfold curvature
  abel

theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hf : Differentiable ℝ f) (x a : E3) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f x a) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  simpa [Function.comp_def] using ((hf (x + (0:ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 hd)

theorem gamma_symm (x a b c : E3) : fderiv ℝ C.Γ x a b c = fderiv ℝ C.Γ x a c b := by
  have h (b c : E3) : HasDerivAt (fun t : ℝ => C.Γ (x + t • a) b c)
      (fderiv ℝ C.Γ x a b c) 0 := by
    simpa using (((along (C.smoothΓ.differentiable (by simp)) x a).clm_apply
      (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) c))
  exact (h b c).unique ((h c b).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => C.torsion _ _ _))

theorem cyclic (x a b c : E3) :
    C.curvature x a b c + C.curvature x b c a + C.curvature x c a b = 0 := by
  unfold curvature
  rw [C.gamma_symm x b c a,C.gamma_symm x a c b,C.gamma_symm x c b a,
    C.torsion x b c,C.torsion x a c,C.torsion x b a]
  abel

section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1400000

include C in
theorem contracted (c d : E3) :
    ContDiff ℝ ∞ (fun y => g y c d) :=
  (C.smooth.clm_apply contDiff_const).clm_apply contDiff_const

include C in
theorem contracted_deriv (x b c d : E3) :
    fderiv ℝ (fun y => g y c d) x b = fderiv ℝ g x b c d := by
  have h := along ((C.contracted c d).differentiable (by simp)) x b
  have hd := along (C.smooth.differentiable (by simp)) x b
  have h' := (hd.clm_apply (hasDerivAt_const _ c)).clm_apply (hasDerivAt_const _ d)
  simp only [map_zero,add_zero] at h'
  exact h.unique h'

theorem second_metric (x a b c d : E3) :
    fderiv ℝ (fderiv ℝ (fun y => g y c d)) x a b =
      g x (fderiv ℝ C.Γ x a b c + C.Γ x a (C.Γ x b c)) d +
      g x (C.Γ x b c) (C.Γ x a d) + (g x (C.Γ x a c) (C.Γ x b d) +
      g x c (fderiv ℝ C.Γ x a b d + C.Γ x a (C.Γ x b d))) := by
  have h : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • a) b c d)
      (fderiv ℝ (fderiv ℝ (fun y => g y c d)) x a b) 0 := by
    have hd := along (((C.contracted c d).fderiv_right (m := 1)
      (by simp)).differentiable one_ne_zero) x a
    have he := hd.clm_apply (hasDerivAt_const (0:ℝ) b)
    simp only [map_zero,zero_apply,add_zero,C.contracted_deriv] at he
    exact he
  have hq : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have hΓ (w : E3) : HasDerivAt (fun t : ℝ => C.Γ (x+t • a) b w)
      (fderiv ℝ C.Γ x a b w) 0 := by
    simpa using C.connection_rule hq (hasDerivAt_const _ b) (hasDerivAt_const _ w)
  have hh := (C.product_rule hq (hΓ c) (hasDerivAt_const _ d)).fun_add
    (C.product_rule hq (hasDerivAt_const _ c) (hΓ d))
  simp only [zero_smul,add_zero,zero_add] at hh
  exact h.unique (hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => C.metric _ _ _ _))

theorem skew (x a b c d : E3) :
    g x (C.curvature x a b c) d + g x c (C.curvature x a b d) = 0 := by
  have he := (C.contracted c d).contDiffAt.isSymmSndFDerivAt (x := x) (by simp) a b
  rw [C.second_metric,C.second_metric] at he
  simp only [curvature,map_sub,map_add,sub_apply,add_apply] at he ⊢
  linear_combination he

end

theorem orthogonal (x a b c : E3) :
    g x (C.curvature x a b c) c = 0 := by
  have h := C.skew x a b c c
  rw [C.symm x c] at h
  linarith

theorem jacobi_symm (x u v w : E3) :
    g x (C.curvature x v u u) w = g x (C.curvature x w u u) v := by
  have h := congrArg (fun z => g x z u) (C.cyclic x v u w)
  change g x (_ + _ + _) u = _ at h
  rw [C.curvature_swap x u w] at h
  simp only [map_add,add_apply,map_neg,neg_apply,map_zero,zero_apply,
    C.orthogonal] at h
  have h₁ := C.skew x v u w u
  have h₂ := C.skew x w u v u
  rw [C.symm x w] at h₁
  rw [C.symm x v] at h₂
  linarith

end MetricConnection
end StationaryEnds.RiemannianAppendix
