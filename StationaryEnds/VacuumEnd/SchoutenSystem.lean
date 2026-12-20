module

public import StationaryEnds.VacuumEnd.PuncturedCalculus

/-!
# The first-order conformal isometry equations in dimension three

The chain rule for the Levi-Civita connection solves for the second
derivatives of the isometry. Tracing the Ricci transformation law solves
for the derivatives of the logarithmic scale one-form. Both right hand sides
use only first derivatives of the transition and the conformal factor.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- Germ of a smooth metric, together with its inverse, at the added point. -/
structure SmoothMetric (q qi : Coefficients) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) 0
  smoothInv : ∀ i j, ContDiffAt ℝ ∞ (fun y => qi y i j) 0
  inv : ∀ᶠ y in 𝓝 0, q y * qi y = 1
  symm : ∀ᶠ y in 𝓝 0, (q y)ᵀ = q y

variable {q qi q' qi' : Coefficients} {F : Coord → Coord} {c : Coord → ℝ} {x : Coord}

theorem SmoothMetric.metricC3 (hq : SmoothMetric q qi) : MetricC3 q qi 0 :=
  ⟨fun i j => (hq.smooth i j).of_le (by norm_num),
    fun i j => (hq.smoothInv i j).of_le (by norm_num), hq.inv, hq.symm⟩

theorem SmoothMetric.connection (hq : SmoothMetric q qi) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (christoffel q qi k i j) 0 := by
  rw [christoffel_eq]
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ => (hq.smoothInv k l).mul
    (((contDiffAt_pd' (hq.smooth l j) top_add_one_le i).add
      (contDiffAt_pd' (hq.smooth l i) top_add_one_le j)).sub
        (contDiffAt_pd' (hq.smooth i j) top_add_one_le l)))

theorem SmoothMetric.curvature (hq : SmoothMetric q qi) (l j : Fin 3) :
    ContDiffAt ℝ ∞ (ricci q qi l j) 0 := by
  apply ContDiffAt.sum
  intro k _
  exact (((contDiffAt_pd' (hq.connection k j l) top_add_one_le k).sub
    (contDiffAt_pd' (hq.connection k k l) top_add_one_le j)).add
      (ContDiffAt.sum fun m _ => (hq.connection k k m).mul (hq.connection m j l))).sub
        (ContDiffAt.sum fun m _ => (hq.connection k j m).mul (hq.connection m k l))

theorem conformal_inverse (hq : MetricNear q qi x) (hc : ContinuousAt c x) (hn : c x ≠ 0)
    (hp : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ∀ᶠ y in 𝓝 x, confInv c qi y * pullMetric F q' y = 1 := by
  filter_upwards [hq.inv, hp, hc.eventually_ne hn] with y hy hpy hcy
  rw [hpy, confMetric, confInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hcy, one_smul, mul_eq_one_comm.mp hy]

/-- Connection equation for the Jacobian. -/
noncomputable def transitionRHS (q qi q' qi' : Coefficients) (F : Coord → Coord)
    (c : Coord → ℝ) (a j i : Fin 3) (x : Coord) : ℝ :=
  (∑ k, jacMat F x a k * (christoffel q qi k i j x +
      confB (q x) (qi x) (fun l => confPhi c l x) k i j)) -
    ∑ m, ∑ p, christoffel q' qi' a m p (F x) * jacMat F x m i * jacMat F x p j

theorem transition_equation (hq : MetricNear q qi x) (hq' : MetricNear q' qi' (F x))
    (hF : ContDiffAt ℝ 2 F x) (hc : DifferentiableAt ℝ c x) (hn : c x ≠ 0)
    (hp : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) (a j i : Fin 3) :
    pd i (fun y => jacMat F y a j) x = transitionRHS q qi q' qi' F c a j i x := by
  have hi := conformal_inverse hq hc.continuousAt hn hp
  have hJK : jacMat F x * pullK F q' (confInv c qi) x = 1 :=
    mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hi).self_of_nhds
  let u (p : Fin 3) :=
    (∑ m, ∑ r, christoffel q' qi' p m r (F x) * jacMat F x m i * jacMat F x r j) +
      hessMat F i x p j
  have hΓ : (fun k => christoffel q qi k i j x +
      confB (q x) (qi x) (fun l => confPhi c l x) k i j) =
      pullK F q' (confInv c qi) x *ᵥ u := by
    funext k
    rw [← christoffel_conf hc hn hq.diff hq.inv_mul,
      ← (christoffel_congr hp (Filter.EventuallyEq.refl _ (confInv c qi)) k i j).self_of_nhds]
    exact christoffel_pull hq' hF k i j
  have huv := congrArg (fun v => (jacMat F x *ᵥ v) a) hΓ
  rw [Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec] at huv
  unfold transitionRHS
  rw [show (∑ k, jacMat F x a k * (christoffel q qi k i j x +
      confB (q x) (qi x) (fun l => confPhi c l x) k i j)) = u a from huv]
  exact (add_sub_cancel_left _ _).symm

theorem trace_identity (hq : MetricNear q qi x) :
    ∑ i, ∑ j, qi x i j * q x i j = 3 := by
  have ht : ∀ i, ∑ j, qi x i j * q x i j = 1 := by
    intro i
    change ∑ j, qi x i j * (q x)ᵀ j i = 1
    rw [← Matrix.mul_apply, hq.symm_at, hq.inv_mul, Matrix.one_apply_eq]
  simp [ht]

/-- Ricci difference with the quadratic terms of the conformal change included. -/
noncomputable def scaleTensor (q qi q' qi' : Coefficients) (F : Coord → Coord)
    (c : Coord → ℝ) (i j : Fin 3) (x : Coord) : ℝ :=
  ricci q qi j i x -
    (∑ a, ∑ b, jacMat F x a j * jacMat F x b i * ricci q' qi' a b (F x)) +
    confPhi c i x * confPhi c j x -
    (∑ m, confPhi c m x * (qi x *ᵥ fun l => confPhi c l x) m) * q x i j

/-- Trace adjustment by 1/4 is the three-dimensional Schouten formula. -/
noncomputable def scaleRHS (q qi q' qi' : Coefficients) (F : Coord → Coord)
    (c : Coord → ℝ) (j i : Fin 3) (x : Coord) : ℝ :=
  (∑ m, christoffel q qi m i j x * confPhi c m x) + scaleTensor q qi q' qi' F c i j x -
    ((∑ a, ∑ b, qi x a b * scaleTensor q qi q' qi' F c a b x) / 4) * q x i j

theorem scale_equation (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 3 F x) (hc : ContDiffAt ℝ 3 c x) (hn : c x ≠ 0)
    (hp : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) (j i : Fin 3) :
    pd i (confPhi c j) x = scaleRHS q qi q' qi' F c j i x := by
  have hi := conformal_inverse hq.metricNear hc.continuousAt hn hp
  have hd : ∀ p r, DifferentiableAt ℝ (fun z => confInv c qi z p r) x :=
    fun p r => ((hc.differentiableAt (by norm_num)).inv hn).mul (hq.metricNear.diffInv p r)
  let B (a b : Fin 3) := pd a (confPhi c b) x -
    ∑ m, christoffel q qi m a b x * confPhi c m x
  let T := ∑ a, ∑ b, qi x a b * B a b
  have hA : ∀ a b, scaleTensor q qi q' qi' F c a b x = B a b + T * q x a b := by
    intro a b
    unfold scaleTensor
    rw [← ricci_pull hq' hF hd hi, ricci_congr hp (Filter.EventuallyEq.refl _ _),
      hq.ricci_conf hc hn]
    change ricci q qi b a x - (ricci q qi b a x -
      ((3 : ℕ) - (2 : ℝ)) * (B a b - confPhi c a x * confPhi c b x) -
      (T + ((3 : ℕ) - (2 : ℝ)) *
        ∑ m, confPhi c m x * (qi x *ᵥ fun l => confPhi c l x) m) * q x a b) +
        confPhi c a x * confPhi c b x -
        (∑ m, confPhi c m x * (qi x *ᵥ fun l => confPhi c l x) m) * q x a b = _
    push_cast
    ring
  have htr : (∑ a, ∑ b, qi x a b * scaleTensor q qi q' qi' F c a b x) / 4 = T := by
    simp only [hA, mul_add, Finset.sum_add_distrib, mul_left_comm (qi x _ _) T,
      ← Finset.mul_sum]
    rw [trace_identity hq.metricNear]
    change (T + T * 3) / 4 = T
    ring
  rw [scaleRHS, htr, hA]
  unfold B
  ring

/-- On the punctured domain the multiplier needs no independent C³ assumption
when the transition has four derivatives. -/
theorem regular_multiplier (hq : MetricC3 q qi x) (hq' : MetricC3 q' qi' (F x))
    (hF : ContDiffAt ℝ 4 F x) (hp : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ContDiffAt ℝ 3 c x := by
  have ht : c =ᶠ[𝓝 x] fun z => (∑ i, ∑ j, qi z i j * pullMetric F q' z i j) / 3 := by
    filter_upwards [hp, hq.eventually] with z hz hqz
    simp only [hz, confMetric, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm (qi z _ _) (c z), ← Finset.mul_sum]
    rw [trace_identity hqz.metricNear]
    ring
  have hJ := contDiffAt_jacMat (m := 3) hF (by norm_num)
  refine ContDiffAt.congr_of_eventuallyEq ?_ ht
  simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply]
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hq.smoothInv i j).mul
    (ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ => (hJ l i).mul
      ((hq'.smooth l k).comp x (hF.of_le (by norm_num)))).mul (hJ k j))).div_const _

end StationaryEnds.ADM
