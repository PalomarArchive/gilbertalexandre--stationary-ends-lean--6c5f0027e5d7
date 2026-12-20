module

public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# First variation on a compact time interval

Conjugating the integral equation by the exponential weight gives a
uniform contraction. A candidate linearized trajectory determines the
derivative by the lower Lipschitz bound on identity minus the contraction.
Only one continuous derivative of the vector field is needed.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open scoped NNReal
open Evolutions Completion

namespace Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℝ} {f : E → E} {K : ℝ≥0}

omit [NormedSpace ℝ E] in
theorem contraction_lower (h : ContractingWith (1/2:ℝ≥0) f) (u v : E) :
    ‖u-v‖ ≤ 2 * ‖(u-f u)-(v-f v)‖ := by
  have he := h.toLipschitzWith.dist_le_mul u v
  rw [dist_eq_norm,dist_eq_norm] at he
  norm_num at he
  have hd : u-v = (u-f u)-(v-f v)+(f u-f v) := by abel
  have hh : ‖u-v‖ ≤ ‖(u-f u)-(v-f v)‖ + ‖f u-f v‖ := by
    conv_lhs => rw [hd]
    exact norm_add_le _ _
  linarith

theorem implicit_deriv (h : ContractingWith (1/2:ℝ≥0) f) {u z : ℝ → E}
    {L : E →L[ℝ] E} {a : E} (hd : HasFDerivAt f L (u s))
    (he : ∀ r, u r - f (u r) = z r) (hz : HasDerivAt z (a-L a) s) :
    HasDerivAt u a s := by
  let v := fun r => u s + (r-s) • a
  have hv : HasDerivAt v a s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).sub_const s).smul_const a).const_add (u s)
  have hv₀ : v s = u s := by simp [v]
  rw [← hv₀] at hd
  have hk := hd.comp_hasDerivAt s hv
  have hm : HasDerivAt (fun r => z r - (v r - f (v r))) 0 s := by
    simpa [Function.comp_def] using hz.fun_sub (hv.fun_sub hk)
  rw [hasDerivAt_iff_isLittleO] at hm ⊢
  simp only [hv₀,he,sub_self,smul_zero,sub_zero] at hm
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 2 ?_) hm
  filter_upwards with r
  simpa only [he,← sub_sub,v] using contraction_lower h (u r) (v r)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem post_deriv {f : C(E,E)} (hf : ContDiff ℝ 1 f)
    (u : C(X,E)) :
    HasFDerivAt f.comp (pointwise X E E
      (⟨fun t => fderiv ℝ f (u t),(hf.continuous_fderiv one_ne_zero).comp u.continuous⟩)) u := by
  let H : C(X × E,E) := ⟨fun p => f p.2,f.continuous.comp continuous_snd⟩
  let D : C(X × E,E →L[ℝ] E) :=
    ⟨fun p => fderiv ℝ f p.2,(hf.continuous_fderiv one_ne_zero).comp continuous_snd⟩
  exact superpose_derivative (u := u) (H := H) (D := D)
    (Eventually.of_forall fun v t => (hf.differentiable one_ne_zero (v t)).hasFDerivAt)

variable {T : ℝ} (hT : 0 ≤ T) [CompleteSpace E]

def differential (f : C(E,E)) (hf : ContDiff ℝ 1 f)
    (y : C(Icc 0 T,E)) : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) :=
  pointwise (Icc 0 T) E E
    ⟨fun t => fderiv ℝ f (y t),(hf.continuous_fderiv one_ne_zero).comp y.continuous⟩

def shift (K : ℝ) (f : C(E,E)) : C(Icc 0 T,E) → C(Icc 0 T,E) :=
  weight T (-K) ∘ (primitive hT) ∘ f.comp ∘ weight T K

theorem shift_contraction {f : C(E,E)} (hl : LipschitzWith K f) :
    ContractingWith (1/2:ℝ≥0) (shift hT K f) := by
  have hh : Continuous (Function.uncurry (fun _ : ℝ => (f : E → E))) :=
    f.continuous.comp continuous_snd
  have he : iterate hT K (0:E) (fun _ : ℝ => f) hh = shift hT K f := by
    ext u t
    rw [shift,Function.comp_apply,weight_neg,Function.comp_apply,Function.comp_apply,primitive_apply]
    change (Real.exp (2*(K:ℝ)*t.1))⁻¹ • ((0:E) + ∫ s in (0:ℝ)..t.1, f (extend hT K u s)) = _
    rw [zero_add]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc 0 T := by
      rw [uIcc_of_le t.2.1] at hs
      exact ⟨hs.1,hs.2.trans t.2.2⟩
    simp only [Evolutions.extend,clipped,projIcc_of_mem hT hs',ContinuousMap.comp_apply,weight_apply]
  rw [← he]
  apply contracting hT _ _ _ hh K.coe_nonneg
  intro t _ x y
  simpa only [dist_eq_norm] using hl.dist_le_mul x y

omit [CompleteSpace E] in
theorem weight_cancel (K : ℝ) (u : C(Icc 0 T,E)) :
    weight T K (weight T (-K) u) = u := by
  ext t
  rw [weight_apply,weight_neg,smul_inv_smul₀ (Real.exp_pos _).ne']

theorem derive_solution {f : C(E,E)} (hf : ContDiff ℝ 1 f) (hl : LipschitzWith K f)
    {y : ℝ → C(Icc 0 T,E)} {z : ℝ → E} {d : C(Icc 0 T,E)} {v : E}
    (hy : ∀ r, y r - primitive hT (f.comp (y r)) = constantPath (Icc 0 T) E (z r))
    (hd : d - primitive hT (differential f hf (y s) d) = constantPath (Icc 0 T) E v)
    (hz : HasDerivAt z v s) : HasDerivAt y d s := by
  let A := weight (E := E) T (-(K:ℝ))
  let B := weight (E := E) T K
  let L := constantPath (Icc 0 T) E
  have hab (u) : B (A u) = u := weight_cancel _ u
  have he (r) : A (y r) - shift hT K f (A (y r)) = A (L (z r)) := by
    change A (y r) - A (primitive hT (f.comp (B (A (y r))))) = _
    rw [hab,← map_sub,hy]
  have hD : HasFDerivAt (shift hT K f)
      (A.comp ((primitive hT).comp ((differential f hf (y s)).comp B))) (A (y s)) := by
    have hp : HasFDerivAt f.comp (differential f hf (y s)) (B (A (y s))) := by
      rw [hab]
      exact post_deriv hf _
    exact A.hasFDerivAt.comp _ ((primitive hT).hasFDerivAt.comp _ (hp.comp _ B.hasFDerivAt))
  have hA : HasDerivAt (fun r => A (y r)) (A d) s := by
    apply implicit_deriv (shift_contraction hT hl) hD he
    simp only [ContinuousLinearMap.comp_apply,hab,← map_sub,hd]
    exact A.hasFDerivAt.comp_hasDerivAt _ (L.hasFDerivAt.comp_hasDerivAt _ hz)
  simpa only [Function.comp_def,hab] using B.hasFDerivAt.comp_hasDerivAt _ hA

theorem trajectory {y : ℝ → E} {f : C(Icc 0 T,E)} (hy : Continuous y)
    (h : ∀ t : Icc 0 T, HasDerivAt y (f t) t.val) :
    (⟨fun t => y t.val,hy.comp continuous_subtype_val⟩ : C(Icc 0 T,E)) - primitive hT f =
      constantPath (Icc 0 T) E (y 0) := by
  ext t
  change y t.val - (∫ s in (0:ℝ)..t.val, clipped hT f s) = y 0
  have hh (s) (hs : s ∈ uIcc (0:ℝ) t.val) : HasDerivAt y (clipped hT f s) s := by
    rw [uIcc_of_le t.property.1] at hs
    have hs' := show s ∈ Icc 0 T from ⟨hs.1,hs.2.trans t.property.2⟩
    rw [clipped,projIcc_of_mem hT hs']
    exact h ⟨s,hs'⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    ((continuous_clipped hT f).intervalIntegrable _ _)]
  abel

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
