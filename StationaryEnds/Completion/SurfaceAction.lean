module

public import StationaryEnds.Completion.SurfaceInvariant

/-!
# A twice differentiable action of the additive plane

Two commuting motions on an invariant compact set define the action.
Their first derivatives are the lifted fields. Continuous partial
derivatives give differentiability, then the same identities yield C².
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f g : E → E} {h : ℝ × ℝ → E}

def columns (a b : E) : (ℝ × ℝ) →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) + ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)

theorem columns_apply (a b : E) (z : ℝ × ℝ) :
    columns a b z = z.1 • a + z.2 • b := rfl

theorem columns_regular {n : WithTop ℕ∞} {u v : ℝ × ℝ → E}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun z => columns (u z) (v z)) :=
  (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E) (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp
    hu).add (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp hv)

theorem columns_deriv {u v : ℝ × ℝ → E}
    (hu : ∀ z : ℝ × ℝ, HasDerivAt (fun r => h (r,z.2)) (u z) z.1)
    (hv : ∀ z : ℝ × ℝ, HasDerivAt (fun r => h (z.1,r)) (v z) z.2)
    (cu : Continuous u) (cv : Continuous v) (z : ℝ × ℝ) :
    HasFDerivAt h (columns (u z) (v z)) z := by
  let U := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (u (a,b))
  let V := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (v (a,b))
  have hc₁ : Continuous (Function.uncurry U) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp cu
  have hc₂ : Continuous (Function.uncurry V) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp cv
  have hs := hasStrictFDerivAt_uncurry_coprod (u := z) (f := fun a b => h (a,b))
    (f₁ := U) (f₂ := V) (Eventually.of_forall fun w => (hu w).hasFDerivAt)
    (Eventually.of_forall fun w => (hv w).hasFDerivAt) hc₁.continuousAt hc₂.continuousAt
  exact hs.hasFDerivAt

structure Action (S : Set E) (f g : E → E) where
  run : E → ℝ × ℝ → E
  zero : ∀ p ∈ S, run p 0 = p
  stays : ∀ p ∈ S, ∀ z, run p z ∈ S
  add : ∀ p ∈ S, ∀ z w, run (run p z) w = run p (z+w)
  smooth : ∀ p ∈ S, ContDiff ℝ 2 (run p)
  solve : ∀ p ∈ S, ∀ z, HasFDerivAt (run p) (columns (f (run p z)) (g (run p z))) z

namespace Extension

variable [CompleteSpace E] (A : Extension S f) (B : Extension S g)

def both (p : E) (z : ℝ × ℝ) := A.motion.run (B.motion.run p z.2) z.1

variable {p : E} (hb : ZeroBracket S f g) (hp : p ∈ S)

omit [CompleteSpace E] in
theorem preserve (hp : p ∈ S) (z : ℝ × ℝ) : A.both B p z ∈ S :=
  A.stays _ (B.stays _ hp z.2) z.1

include hb hp

theorem continuous : Continuous (A.both B p) := by
  obtain ⟨K,hK⟩ := A.lip
  obtain ⟨L,hL⟩ := B.lip
  suffices LipschitzWith (K+L) (A.both B p) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro z w
  refine (dist_triangle _ (A.both B p (w.1,z.2)) _).trans ?_
  have he₁ : dist (A.both B p z) (A.both B p (w.1,z.2)) ≤ (K:ℝ)*dist z w :=
    ((hK _).dist_le_mul z.1 w.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg)
  have he₂ : dist (A.both B p (w.1,z.2)) (A.both B p w) ≤ (L:ℝ)*dist z w := by
    rw [both,both,A.commute B hb hp,A.commute B hb hp]
    exact ((hL _).dist_le_mul z.2 w.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg)
  rw [NNReal.coe_add,add_mul]
  exact add_le_add he₁ he₂

theorem derivatives (z : ℝ × ℝ) :
    HasFDerivAt (A.both B p) (columns (A.F (A.both B p z)) (B.F (A.both B p z))) z := by
  apply columns_deriv (h := A.both B p) (u := A.F ∘ A.both B p) (v := B.F ∘ A.both B p)
    _ _ (A.smooth.continuous.comp (A.continuous B hb hp))
    (B.smooth.continuous.comp (A.continuous B hb hp))
  · intro w
    exact A.motion.solve (B.motion.run p w.2) w.1
  · intro w
    have he (t) : A.both B p (w.1,t) = B.motion.run (A.motion.run p w.1) t :=
      A.commute B hb hp _ _
    change HasDerivAt _ (B.F (A.both B p (w.1,w.2))) w.2
    simp_rw [he]
    exact B.motion.solve _ _

theorem add (z w : ℝ × ℝ) : A.both B (A.both B p z) w = A.both B p (z+w) := by
  rw [both,both,both,← A.commute B hb (B.stays _ hp _),A.motion.add,B.motion.add]
  rfl

theorem regular : ContDiff ℝ 2 (A.both B p) := by
  let R := A.both B p
  let D := fun z => columns (A.F (R z)) (B.F (R z))
  have hc : ContDiff ℝ 0 R := contDiff_zero.mpr (A.continuous B hb hp)
  have hd : ContDiff ℝ 0 D := columns_regular
    ((A.smooth.of_le zero_le_one).comp hc) ((B.smooth.of_le zero_le_one).comp hc)
  have h₁ : ContDiff ℝ 1 R :=
    (contDiff_succ_iff_hasFDerivAt (n := 0)).mpr ⟨D,hd,A.derivatives B hb hp⟩
  have h₂ : ContDiff ℝ 1 D :=
    columns_regular (A.smooth.comp h₁) (B.smooth.comp h₁)
  exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr ⟨D,h₂,A.derivatives B hb hp⟩

end Extension

theorem action [FiniteDimensional ℝ E] (F : Field S f) (G : Field S g)
    (h : ZeroBracket S f g) : Nonempty (Action S f g) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨A⟩ := F.extension
  obtain ⟨B⟩ := G.extension
  refine ⟨A.both B,fun p _ => ?_,fun _ hp => A.preserve B hp,fun _ hp => A.add B h hp,
    fun _ hp => A.regular B h hp,fun p hp z => ?_⟩
  · simp [Extension.both,A.motion.zero,B.motion.zero]
  have hk := A.preserve B hp z
  rw [← (A.agree _ hk).self_of_nhds,← (B.agree _ hk).self_of_nhds]
  exact A.derivatives B h hp z

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
