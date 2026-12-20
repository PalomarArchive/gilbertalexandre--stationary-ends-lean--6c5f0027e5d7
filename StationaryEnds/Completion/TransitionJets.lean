module

public import StationaryEnds.Completion.AnnularJets
public import StationaryEnds.RiemannianAppendix.MetricTransition

/-! # Higher derivatives of local changes of annular charts

A differentiated metric identity determines the second derivative of the
transition by the Koszul formula. Iterating this identity gains one order
of decay for the transition over the derivatives of the two metrics.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric RiemannianAppendix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- Symmetrized metric derivative, viewed as a linear form in the last slot. -/
noncomputable def transitionTerm (g h : E3 → Bil3) (T : E3 → E3) (x a b : E3) :
    SpatialDual :=
  let M := fderiv ℝ T x
  let G := fderiv ℝ g x
  let H := fderiv ℝ h x
  (1 / 2 : ℝ) • (G a b - H a (M b) ∘L M + (G b a - H b (M a) ∘L M) -
    ((G.flip a).flip b - (H.flip (M a)).flip (M b)))

section

variable {g h : E3 → Bil3} {T : E3 → E3} {x : E3} {ε δ : ℝ}

theorem transition_term_apply (a b c : E3) :
    transitionTerm g h T x a b c = (1 / 2) *
      (MetricIdentity.metricChange g h T x a b c +
       MetricIdentity.metricChange g h T x b a c -
       MetricIdentity.metricChange g h T x c a b) := rfl

theorem transition_second (e : MetricIdentity g h T x)
    (hg : RiemannianAppendix.MetricNear g ε x) (hh : RiemannianAppendix.MetricNear h δ x)
    (hu : IsUnit (spatialOperator (g x))) (ht : ContDiffAt ℝ 2 T x) (a b : E3) :
    fderiv ℝ (fderiv ℝ T) x a b =
      fderiv ℝ T x (Ring.inverse (spatialOperator (g x)) (raiseFlat (transitionTerm g h T x a b))) := by
  let M := fderiv ℝ T x
  let u := fderiv ℝ (fderiv ℝ T) x a b
  let v := Ring.inverse (spatialOperator (g x)) (raiseFlat (transitionTerm g h T x a b))
  have hi : Function.Injective M := by
    intro a b hab
    have hm := (e.first hg hh (a-b)).2
    change M a = M b at hab
    change _ ≤ 2 * ‖M (a - b)‖ at hm
    rw [map_sub,hab,sub_self,norm_zero,mul_zero] at hm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hm)
  have hs := LinearMap.surjective_of_injective (f:=M.toLinearMap) hi
  have he (c : E3) : h x u (M c) = h x (M v) (M c) := by
    have hw : spatialOperator (g x) v = raiseFlat (transitionTerm g h T x a b) :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) _
    change h x u (M c) = h x (fderiv ℝ T x v) (fderiv ℝ T x c)
    rw [← e.self_of_nhds v c, ← spatialOperator_inner (g x), hw, inner_raiseFlat,transition_term_apply]
    have hk := e.koszul hg hh ht a b c
    change 2 * h x u (M c) = _ at hk
    linarith
  obtain ⟨c,hc⟩ := hs (u-M v)
  change M c = u-M v at hc
  have hm : h x (u-M v) (u-M v) = 0 := by
    rw [map_sub (h x),sub_apply,← hc,he,sub_self]
  have hl := (hh.toQuadNear.coercive (u-M v)).1
  rw [hm] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))

end

section

variable {ι : Type} {L : Filter ι} {x : ι → E3} {n : ℕ}
  {g h : ι → E3 → Bil3} {T : ι → E3 → E3}

theorem Jet.invertible_metric (hg : Jet L x n true (fun i y => g i y - flatForm)) :
    ∀ᶠ i in L, IsUnit (spatialOperator (g i (x i))) ∧
      ‖Ring.inverse (spatialOperator (g i (x i)))‖ ≤ 2 := by
  have ht := (hg.map spatialOperator).rate.small rfl
  filter_upwards [ht.eventually (closedBall_mem_nhds _ (show (0 : ℝ) < 1/2 by norm_num))]
    with i hi
  have h : ‖1 - spatialOperator (g i (x i))‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    simpa [mem_closedBall, map_sub,spatialOperator_flat] using hi
  obtain ⟨hu,_,hb⟩ := linearized_inverse h
  simpa using And.intro hu hb

theorem Jet.inverse_metric (hg : Jet L x n true (fun i y => g i y - flatForm)) :
    Jet L x n false (fun i y => Ring.inverse (spatialOperator (g i y))) := by
  let : CompleteSpace SpatialEnd := FiniteDimensional.completeSpace ℝ SpatialEnd
  have he := hg.invertible_metric
  have hf := hg.of_difference (Rate.of_bound (norm_nonneg _) (Eventually.of_forall fun _ => le_rfl))
  exact (hf.map spatialOperator).ring_inverse (he.mono fun _ h => h.1)
    (Rate.of_bound (by norm_num) (he.mono fun _ h => h.2))

theorem Jet.transition_term
    (hg : Jet L x (n+1) true (fun i y => g i y - flatForm))
    (hh : Jet L x (n+1) true (fun i y => h i y - flatForm))
    (ht : Jet L x (n+1) false T) (a b : E3) :
    Jet L x n true (fun i y => transitionTerm (g i) (h i) (T i) y a b) := by
  have h₁ := hg.derivative_difference
  have h₂ := hh.derivative_difference
  have h₃ := ht.derivative
  have h₄ (a b : E3) := ((h₁.eval a).eval b).sub
    (((h₂.eval a).clm_apply (h₃.eval b)).clm_comp h₃)
  have h₅ := ((h₁.flip.eval a).flip.eval b).sub
    ((h₂.flip.clm_apply (h₃.eval a)).flip.clm_apply (h₃.eval b))
  exact (((h₄ a b).add (h₄ b a)).sub h₅).map ((1/2:ℝ) • ContinuousLinearMap.id ℝ _)

/-- The metric identity and ellipticity on a neighborhood of each of the
moving model points. The second coefficient family already includes its
composition with the transition. -/
def NearTransition (L : Filter ι) (x : ι → E3)
    (g h : ι → E3 → Bil3) (T : ι → E3 → E3) : Prop :=
  ∀ᶠ i in L, ∀ᶠ y in 𝓝 (x i), ContDiffAt ℝ ∞ (T i) y ∧
    MetricIdentity (g i) (h i) (T i) y ∧
    ∃ ε δ, RiemannianAppendix.MetricNear (g i) ε y ∧ RiemannianAppendix.MetricNear (h i) δ y

theorem NearTransition.second (he : NearTransition L x g h T)
    (hg : Jet L x (n+1) true (fun i y => g i y - flatForm))
    (hh : Jet L x (n+1) true (fun i y => h i y - flatForm))
    (ht : Jet L x (n+1) false T) :
    Jet L x n true (fun i => fderiv ℝ (fderiv ℝ (T i))) := by
  apply Jet.test
  intro a
  apply Jet.test
  intro b
  have h := ht.derivative.clm_apply
    (hg.lower.inverse_metric.clm_apply ((hg.transition_term hh ht a b).map raiseFlat))
  apply h.congr
  filter_upwards [he,hg.invertible_metric,hg.smooth] with i hi hu hs
  let : CompleteSpace SpatialEnd := FiniteDimensional.completeSpace ℝ SpatialEnd
  have hc : ContinuousAt (g i) (x i) := by
    have he := hs.continuousAt.add (continuousAt_const (y:=flatForm))
    exact he.congr (Eventually.of_forall fun y => sub_add_cancel _ _)
  filter_upwards [hi,(spatialOperator.continuous.continuousAt.comp hc).eventually
    (Units.isOpen.mem_nhds hu.1)] with y hy hu'
  obtain ⟨h₁,h₂,ε,δ,h₃,h₄⟩ := hy
  exact (transition_second h₂ h₃ h₄ hu' (h₁.of_le (by simp)) a b).symm

theorem NearTransition.first (he : NearTransition L x g h T) :
    Rate L false (fun i => fderiv ℝ (T i) (x i)) := by
  apply Rate.of_bound (C:=2) (by norm_num)
  filter_upwards [he] with i hi
  obtain ⟨_,hid,_,_,hg,hh⟩ := hi.self_of_nhds
  exact hid.opNorm_of_quad hg.toQuadNear hh.toQuadNear

theorem NearTransition.regular (he : NearTransition L x g h T) :
    ∀ᶠ i in L, ContDiffAt ℝ ∞ (T i) (x i) :=
  he.mono fun _ hi => hi.self_of_nhds.1

/-- The coefficients in the second chart are evaluated after dividing
the transition coordinates by two for the dyadic scale change. -/
theorem transition_bounds
    (he : NearTransition L x g (fun i y => h i ((1/2:ℝ) • T i y)) T)
    (hg : ∀ n, Jet L x n true (fun i y => g i y - flatForm))
    (hh : ∀ n, Jet L (fun i => (1/2:ℝ) • T i (x i)) n true (fun i y => h i y - flatForm))
    (ht : Rate L false (fun i => T i (x i))) (n : ℕ) :
    Jet L x (n+1) false T ∧ Jet L x n true (fun i => fderiv ℝ (fderiv ℝ (T i))) := by
  have hs (m : ℕ) : ∀ᶠ i in L, ContDiffAt ℝ m (T i) (x i) :=
    he.regular.mono fun _ h => h.of_le (by simp)
  have hs' (m : ℕ) : ∀ᶠ i in L, ContDiffAt ℝ m (fderiv ℝ (T i)) (x i) :=
    he.regular.mono fun _ h => h.fderiv_right (by simp)
  induction n
  all_goals
    suffices ht' : Jet L x (_ + 1) false T by
      refine ⟨ht',he.second (hg _) ?_ ht'⟩
      have hn := ht'.map ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3)
      exact (hh _).comp (x:=x) (f:=fun i y => (1/2:ℝ) • T i y) hn
  case zero =>
    rw [Jet]
    refine ⟨hs _,ht,?_⟩
    rw [Jet]
    exact ⟨hs' _,he.first,trivial⟩
  case succ n ih =>
    rw [Jet]
    refine ⟨hs _,ht,?_⟩
    rw [Jet]
    exact ⟨hs' _,he.first,ih.2.bounded⟩

end

/-- Zeroth and first order convergence to varying rigid motions suffice
for every higher jet once the metric identity holds. -/
theorem transition_jet
    {ι : Type} {L : Filter ι} {x : ι → E3}
    {g h : ι → E3 → Bil3} {T : ι → E3 → E3} {O : ι → SpatialEnd}
    (he : NearTransition L x g (fun i y => h i ((1/2:ℝ) • T i y)) T)
    (hg : ∀ n, Jet L x n true (fun i y => g i y - flatForm))
    (hh : ∀ n, Jet L (fun i => (1/2:ℝ) • T i (x i)) n true (fun i y => h i y - flatForm))
    (ht : Rate L false (fun i => T i (x i)))
    (h₀ : Tendsto (fun i => T i (x i) - O i (x i)) L (𝓝 0))
    (h₁ : Tendsto (fun i => fderiv ℝ (T i) (x i) - O i) L (𝓝 0)) (n : ℕ) :
    Jet L x n true (fun i y => T i y - O i y) := by
  cases n with
  | zero =>
    rw [Jet]
    exact ⟨he.regular.mono fun i hi => (hi.of_le (by simp)).sub (O i).contDiff.contDiffAt,
      Rate.of_limit h₀,trivial⟩
  | succ n =>
    rw [Jet]
    refine ⟨he.regular.mono fun i hi => (hi.of_le (by simp)).sub (O i).contDiff.contDiffAt,
      Rate.of_limit h₀,?_⟩
    have hs (m : ℕ) : ∀ᶠ i in L, ContDiffAt ℝ m (fun y => fderiv ℝ (T i) y - O i) (x i) :=
      he.regular.mono fun _ hi => (hi.fderiv_right (by simp)).sub contDiffAt_const
    suffices hd : Jet L x n true (fun i y => fderiv ℝ (T i) y - O i) by
      apply hd.congr
      filter_upwards [he] with i hi
      filter_upwards [hi] with y hy
      exact (((hy.1.differentiableAt (by simp)).hasFDerivAt).sub (O i).hasFDerivAt).fderiv.symm
    cases n with
    | zero =>
      rw [Jet]
      exact ⟨hs _,Rate.of_limit h₁,trivial⟩
    | succ m =>
      rw [Jet]
      refine ⟨hs _, Rate.of_limit h₁,(transition_bounds he hg hh ht m).2.congr ?_⟩
      filter_upwards [he] with i hi
      filter_upwards [hi] with y hy
      have hd := (hy.1.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.sub_const (O i)).fderiv.symm

end StationaryEnds.Completion
