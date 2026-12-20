module

public import StationaryEnds.RiemannianAppendix.BlowdownCurvatureLimit
public import StationaryEnds.RiemannianAppendix.BlowdownBasis

/-!
# The radial Ricci tensor and scalar curvature in blow-down charts

The two traces are computed in the moving coordinate frame, with its
metric dual obtained by raising a coordinate covector. The scalar trace
coincides with the rescaled energy of the physical Ernst pair.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst
set_option maxSynthPendingDepth 6

namespace Chart

variable {g H : E3 → Bil3} {F : E3 → E3} {x : E3} {s : ℝ}

def Ric (H : E3 → Bil3) (x a b : E3) :=
  ∑ i, dual i (R H x (base i) a b)

def Scal (H : E3 → Bil3) (x : E3) :=
  ∑ i, Ric H x (base i) (raised (H x) (dual i))

lemma Ric_natural (C : MetricConnection g) (hs : 0 < s)
    (hr : ∀ᶠ y in 𝓝 x, RegularAt F y) (a b : E3) :
    C.ricciPair (F x) (fderiv ℝ F x a) (fderiv ℝ F x b) =
      Ric (scaledPullback g s F) x a b := by
  have hi := deriv_inverse hr.self_of_nhds
  rw [ricciPair,trace_dual _ _ _ (expand_linear _ hi),Ric]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dual i ((fderiv ℝ F x).inverse
    (C.curvature (F x) (fderiv ℝ F x (base i)) (fderiv ℝ F x a) (fderiv ℝ F x b))) = _
  rw [← natural C hs hr,hi.inverse_apply_self]

lemma gradient_sum (C : MetricConnection g) (hs : 0 < s)
    (hr : RegularAt F x) {f : E3 → ℝ} (hf : DifferentiableAt ℝ f (F x)) :
    let H := scaledPullback g s F x
    let L := fderiv ℝ F x
    let α := fderiv ℝ f (F x)
    ∑ i, α (L (base i)) * α (L (raised H (dual i))) = s^2 * C.gradientSq f (F x) := by
  intro H L α
  let d := fderiv ℝ (f ∘ F) x
  let z := raised H d
  have hd (u) : d u = α (L u) := by
    unfold d
    rw [fderiv_comp x hf (hr.1.differentiableAt (by simp))]
    rfl
  have hp := pull_positive C hs hr
  have hy (a b : E3) : H a b = H b a := by
    rw [scaledPullback_apply,scaledPullback_apply,C.symm]
  have he (i : Fin 3) : α (L (raised H (dual i))) = dual i z :=
    (hd _).symm.trans ((raised_pair hp d _).symm.trans
      ((hy _ _).trans (raised_pair hp _ _)))
  have hh := congrArg (fun u => α (L u)) (expand z)
  rw [map_sum,map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  simp only [he]
  rw [show ∑ i, α (L (base i)) * dual i z = α (L z) by
    simpa only [mul_comm] using hh]
  rw [show L z = s^2 • C.gradient f (F x) from raised_pullback C hs hr hf,
    map_smul,smul_eq_mul,C.gradientPair_self]

theorem Scal_natural (C : MetricConnection g) (hs : 0 < s)
    (hr : ∀ᶠ y in 𝓝 x, RegularAt F y) {v w : E3 → ℝ}
    (he : StationaryAt (chartMetric g) v w (F x)) :
    s^2 * C.ernstEnergy v w (F x) = Scal (scaledPullback g s F) x := by
  have hv := gradient_sum C hs hr.self_of_nhds (he.norm.differentiableAt (by simp))
  have hw := gradient_sum C hs hr.self_of_nhds (he.potential.differentiableAt (by simp))
  rw [Scal,ernstEnergy]
  simp only [← Ric_natural C hs hr,C.ricciPair_orbit he,← Finset.sum_div,
    Finset.sum_add_distrib]
  rw [hv,hw]
  ring

variable {f : ℕ → E3 → Bil3} {U : Set E3}
    (h : JetLimit f H U) (hx : x ∈ U) (hp : ∀ a, a ≠ 0 → 0 < H x a a)

include h hx hp

lemma Ric_limit {a b : ℕ × E3 → E3} {u v : E3}
    (ha : Tendsto a (around x) (𝓝 u)) (hb : Tendsto b (around x) (𝓝 v)) :
    Tendsto (fun p => Ric (f p.1) p.2 (a p) (b p)) (around x) (𝓝 (Ric H x u v)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((dual i).continuous.tendsto _).comp (R_limit h hx hp tendsto_const_nhds ha hb)

lemma Scal_limit :
    Tendsto (fun p => Scal (f p.1) p.2) (around x) (𝓝 (Scal H x)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  exact Ric_limit h hx hp tendsto_const_nhds
    (raised_limit hp (h.tendsto hx) tendsto_const_nhds)

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
