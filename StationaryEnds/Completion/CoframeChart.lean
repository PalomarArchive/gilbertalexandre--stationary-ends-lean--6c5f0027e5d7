module

public import StationaryEnds.Completion.CoframeInversion

/-!
# Cartesian coordinates obtained from a closed coframe

The inverse derivative is the pointwise inverse of the coframe.
The exterior decay calculus therefore transfers the small Gram error
to the metric in the new coordinates at every derivative order.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



namespace ClosedCoframe

variable {Q : MetricField} {F : R3 → R3 →L[ℝ] R3} {e : OpenPartialHomeomorph R3 R3}

namespace Integration

theorem lower (h : Integration F e) :
    ∀ᶠ y in infinity, ‖y‖/2 ≤ ‖e.symm y‖ :=
  h.target.mono fun _ hy => (h.bounds hy).1

theorem inverse_estimate (h : Integration F e) (hc : ClosedCoframe Q F) (n : ℕ) :
    Completion.Estimate cartesian n 1 e.symm := by
  have hg : Growth cartesian 1 e.symm := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [h.target] with y hy
    rw [Real.rpow_one]
    exact (h.bounds hy).2
  induction n with
  | zero =>
    exact Completion.Estimate.zero (h.target.mono fun _ hy => (h.smooth_inv _ hy).of_le
      (by simp)) hg
  | succ n ih =>
    refine Completion.Estimate.succ (h.target.mono fun _ hy =>
      (h.derivative hy).differentiableAt) hg ?_
    rw [sub_self]
    have hs := (hc.bound n).comp ih le_rfl h.backward h.lower
    have hu : ∀ᶠ y in infinity, IsUnit (F (e.symm y)) :=
      h.target.mono fun _ hy => (h.good _ (e.map_target hy)).regular.unit
    have hb : Growth cartesian 0 (fun y => Ring.inverse (F (e.symm y))) := by
      refine ⟨2,by norm_num,?_⟩
      filter_upwards [h.target] with y hy
      rw [Real.rpow_zero,mul_one]
      exact (h.good _ (e.map_target hy)).regular.inverse_norm
    let : CompleteSpace (R3 →L[ℝ] R3) := FiniteDimensional.completeSpace ℝ _
    apply (hs.ring_inverse hu hb).congr
    exact h.target.mono fun _ hy => (h.derivative hy).fderiv.symm

theorem metric (h : Integration F e) (hc : ClosedCoframe Q F) (n : ℕ) (i j : Fin 3) :
    Completion.Estimate cartesian n (-(3/2))
      (fun y => changedMetric Q e y i j - (1:Mat3) i j) := by
  have hd := (h.inverse_estimate hc (n+1)).derivative
  rw [sub_self] at hd
  have he (i : Fin 3) := hd.map (ContinuousLinearMap.apply ℝ R3 (ev i))
  have hm := (hc.metric_error n).neg.comp (h.inverse_estimate hc n)
    (by norm_num) h.backward h.lower
  have hg := (hm.clm_apply (he i)).clm_apply (he j)
  rw [add_zero,add_zero] at hg
  apply hg.congr
  filter_upwards [h.target] with y hy
  have ha := (h.good _ (e.map_target hy)).regular
  let D := fderiv ℝ e.symm y
  have hD (v : R3) : F (e.symm y) (D v) = v := by
    unfold D
    rw [(h.derivative hy).fderiv,ha.right]
  change -(gram F (e.symm y) (D (ev i)) (D (ev j)) -
    physicalForm Q (e.symm y) (D (ev i)) (D (ev j))) =
    physicalForm Q (e.symm y) (D (ev i)) (D (ev j)) - (1:Mat3) i j
  rw [gram_apply,hD,hD,neg_sub,← flatForm_apply]
  rfl

theorem symmetric (h : Integration F e) (hq : FlatChart Q) :
    ∀ᶠ y in infinity, (changedMetric Q e y)ᵀ = changedMetric Q e y := by
  filter_upwards [h.backward.eventually hq.symmetric] with y hy
  have he (u v : R3) : physicalForm Q (e.symm y) u v = physicalForm Q (e.symm y) v u := by
    rw [physicalForm,matBil_apply,matBil_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Q (e.symm y) j i = Q (e.symm y) i j by
          exact congrFun (congrFun hy i) j,
        mul_comm (u j)]
  ext i j
  exact he _ _

theorem regular (h : Integration F e) (hq : FlatChart Q) :
    ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun z => changedMetric Q e z i j) y := by
  filter_upwards [h.target,h.backward.eventually hq.smooth] with y hy hs
  intro i j
  have hm : ContDiffAt ℝ ∞ (physicalForm Q) (e.symm y) := contDiffAt_matBil hs
  have hg := h.smooth_inv _ hy
  have hd (i : Fin 3) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ e.symm z (ev i)) y :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((hm.comp y hg).clm_apply (hd i)).clm_apply (hd j)

theorem improved (h : Integration F e) (hc : ClosedCoframe Q F)
    (hq : FlatChart Q) : ImprovedExterior Q e :=
  ⟨h.source,h.target,h.forward,h.backward,h.source.mono fun x hx => (h.good x hx).smooth,
    h.target.mono h.smooth_inv,h.lower,h.symmetric hq,h.regular hq,h.metric hc⟩

end Integration

/-- A primitive of the closed coframe supplies a smooth cofinal change
of chart with the improved decay of the metric in its new coordinates. -/
theorem chart (h : ClosedCoframe Q F) (hq : FlatChart Q) :
    ∃ e : OpenPartialHomeomorph R3 R3, ImprovedExterior Q e ∧
      ∀ᶠ x in infinity, HasFDerivAt e (F x) x := by
  obtain ⟨e,he⟩ := h.integrate hq
  exact ⟨e,he.improved h hq,he.source.mono fun x hx => (he.good x hx).derivative⟩

end ClosedCoframe

theorem vanishing_of_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {p : ℝ} (hp : p < 0)
    (h : ∀ n, Completion.Estimate cartesian n p f) : VanishingJets f := by
  intro n
  have hg : Growth cartesian p (fun y => ‖y‖^n * ‖iteratedFDeriv ℝ n f y‖) := by
    obtain ⟨C,hC,he⟩ := (h n).iterated le_rfl
    refine ⟨C,hC,?_⟩
    filter_upwards [he,ADM.eventually_gt 0] with y hy hy'
    change ‖‖y‖^n * ‖iteratedFDeriv ℝ n f y‖‖ ≤ C * ‖y‖^p
    rw [Real.norm_of_nonneg (by positivity),mul_comm]
    change ‖iteratedFDeriv ℝ n f y‖ ≤ C * ‖y‖^(p-n) at hy
    rw [Real.rpow_sub hy',Real.rpow_natCast,← mul_div_assoc,
      le_div_iff₀ (pow_pos hy' _)] at hy
    exact hy
  exact hg.tendsToZero hp

theorem ImprovedExterior.flat {Q : MetricField} {e : OpenPartialHomeomorph R3 R3}
    (h : ImprovedExterior Q e) : FlatChart (changedMetric Q e) :=
  ⟨h.symmetric,h.regular,fun i j => vanishing_of_estimate (by norm_num : -(3/2:ℝ)<0)
    (fun n => h.metric n i j)⟩

/-- Data obtained from the almost parallel coframe before radial integration. -/
structure AlmostClosedCoframe (Q : MetricField) (F : R3 → R3 →L[ℝ] R3) : Prop where
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ F x
  curl : ∀ n, Completion.Estimate cartesian n (-(5/2))
    (fun x => fderiv ℝ F x - (fderiv ℝ F x).flip)
  bound : ∀ n, Completion.Estimate cartesian n 0 F
  derivative : Tendsto (fun x => ‖x‖ * ‖fderiv ℝ F x‖) infinity (𝓝 0)
  metric : ∀ n i j, Completion.Estimate cartesian n (-(3/2))
    (fun x => ⟪F x (ev i),F x (ev j)⟫ - Q x i j)

end StationaryEnds.Completion.Coupled.Ernst
