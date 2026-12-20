module

public import StationaryEnds.MomentTranslation

/-!
# The Hansen recursion commutes with coordinate changes

The induced map on tangent vectors intertwines the geodesic sprays.
Together with the Ricci pullback this gives equality of the unprojected
symbols at every rank.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix
open scoped ContDiff

noncomputable section

open Unrestricted

variable {g h q p : Point → Eikonal.Mat} {Ω κ φ ψ : Point → ℝ}
  {F L : Point → Point} {x : Point} {z : Phase}

structure LocalData (g h : Point → Eikonal.Mat) (φ : Point → ℝ) (x : Point) : Prop where
  valid : MetricC3 g h x
  metric : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x
  inv : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x
  potential : AnalyticAt ℝ φ x

structure Pullback (q p g h : Point → Eikonal.Mat) (ψ φ : Point → ℝ)
    (F : Point → Point) (x : Point) : Prop where
  src : LocalData q p ψ x
  dst : LocalData g h φ (F x)
  change : AnalyticAt ℝ F x
  metric : pullMetric F g =ᶠ[𝓝 x] q
  potential : φ ∘ F =ᶠ[𝓝 x] ψ

theorem LocalData.near (A : LocalData g h φ x) : ∀ᶠ y in 𝓝 x, LocalData g h φ y := by
  filter_upwards [A.valid.eventually, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (A.metric i j).eventually_analyticAt, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (A.inv i j).eventually_analyticAt, A.potential.eventually_analyticAt] with _ a b c d
  exact ⟨a, b, c, d⟩

theorem Pullback.near (A : Pullback q p g h ψ φ F x) :
    ∀ᶠ y in 𝓝 x, Pullback q p g h ψ φ F y := by
  filter_upwards [A.src.near, A.change.continuousAt.tendsto.eventually A.dst.near,
    A.change.eventually_analyticAt, A.metric.eventuallyEq_nhds, A.potential.eventuallyEq_nhds]
      with _ a b c d e
  exact ⟨a,b,c,d,e⟩

def lift (F : Point → Point) (z : Phase) : Phase :=
  ((z.1.1, F z.1.2), jacMat F z.1.2 *ᵥ z.2)

theorem LocalData.family {b : Base} (A : LocalData g h φ b.2) :
    AnalyticMetric (fun _ => g) (fun _ => h) b := by
  have hn : AnalyticAt ℝ (@Prod.snd ℝ Point) b := ContDiffAt.analyticAt (by fun_prop)
  exact ⟨fun i j => (A.metric i j).comp hn, fun i j => (A.inv i j).comp hn⟩

theorem LocalData.field {b : Base} (A : LocalData g h φ b.2) : Regular (fun _ => φ) b :=
  A.potential.comp (f := @Prod.snd ℝ Point) (ContDiffAt.analyticAt (by fun_prop))

def tensorSymbol (g h : Point → Eikonal.Mat) (φ : Point → ℝ) :=
  P (fun _ => g) (fun _ => h) (fun _ => φ)

theorem LocalData.symbol_an (A : LocalData g h φ z.1.2) (n : ℕ) :
    AnalyticAt ℝ (tensorSymbol g h φ n) z := (A.family.moment A.field n).symbol_an

theorem LocalData.step (A : LocalData g h φ z.1.2) (n : ℕ) :
    tensorSymbol g h φ (n + 1) z =
      D (fun _ => g) (fun _ => h) (tensorSymbol g h φ n) z -
        ghCoef n * curvature (fun _ => g) (fun _ => h) z * tensorSymbol g h φ (n - 1) z :=
  P_step (z := z) A.family A.field n

theorem Pullback.inverse (A : Pullback q p g h ψ φ F x) :
    ∀ᶠ y in 𝓝 x, p y * pullMetric F g y = 1 := by
  filter_upwards [A.src.valid.inv, A.metric] with y hi he
  rw [he, mul_eq_one_comm.mp hi]

theorem Pullback.ric (A : Pullback q p g h ψ φ F x) (i j : Fin 3) :
    ricci q p i j x = ∑ m, ∑ l, jacMat F x m i * jacMat F x l j * ricci g h m l (F x) := by
  rw [← (ricci_congr A.metric (EventuallyEq.refl _ p) i j)]
  exact ricci_pull A.dst.valid A.change.contDiffAt
    (fun i j => (A.src.inv i j).differentiableAt) A.inverse i j

theorem Pullback.scalar (A : Pullback q p g h ψ φ F x) :
    scalarCurv q p x = scalarCurv g h (F x) := by
  simp only [scalarCurv, A.ric]
  exact trace_pull A.dst.valid.metricNear A.inverse.self_of_nhds
    (Matrix.of fun i j => ricci g h i j (F x))

theorem Pullback.tf (A : Pullback q p g h ψ φ F x) (i j : Fin 3) :
    tfRicci q p i j x =
      ∑ m, ∑ l, jacMat F x m i * jacMat F x l j * tfRicci g h m l (F x) := by
  simp only [tfRicci, A.ric, A.scalar, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← A.metric.self_of_nhds, pullMetric, Matrix.mul_apply, Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem diag_pull (J T : Eikonal.Mat) (v : Point) :
    (∑ i, ∑ j, (∑ m, ∑ l, J m i * J l j * T m l) * v i * v j) =
      (∑ m, ∑ l, T m l * (J *ᵥ v) m * (J *ᵥ v) l) := by
  simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ i, ∑ m, ∑ l, ∑ j, J m i * J l j * T m l * v i * v j :=
        Finset.sum_congr rfl fun _ _ => sum3_rotate' _
    _ = ∑ m, ∑ l, ∑ i, ∑ j, J m i * J l j * T m l * v i * v j := sum3_rotate' _
    _ = _ := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Pullback.curv (A : Pullback q p g h ψ φ F z.1.2) :
    curvature (fun _ => q) (fun _ => p) z =
      curvature (fun _ => g) (fun _ => h) (lift F z) := by
  simp only [curvature, lift, A.tf]
  exact diag_pull (jacMat F z.1.2) (Matrix.of fun m l => tfRicci g h m l (F z.1.2)) z.2

theorem Pullback.trans (A : Pullback q p g h ψ φ F x) (k i j : Fin 3) :
    pd i (fun y => jacMat F y k j) x =
      (∑ l, jacMat F x k l * christoffel q p l i j x) -
        ∑ b, ∑ d, jacMat F x b i * jacMat F x d j * christoffel g h k b d (F x) := by
  have hp : pullMetric F g =ᶠ[𝓝 x] confMetric (fun _ => 1) q :=
    A.metric.mono fun _ he => by simp [confMetric, he]
  rw [ADM.transition_equation A.src.valid.metricNear A.dst.valid.metricNear A.change.contDiffAt
    (differentiableAt_const _) one_ne_zero hp k j i]
  simp only [ADM.transitionRHS, confB, confPhi, pd, fderiv_const_apply, zero_apply,
    zero_div, ite_self, show (fun _ : Fin 3 => (0 : ℝ)) = 0 by rfl,
    Matrix.mulVec_zero, Pi.zero_apply, mul_zero, sub_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Pullback.acceleration (A : Pullback q p g h ψ φ F x) (v : Point) (k : Fin 3) :
    (∑ j, (fderiv ℝ (fun y => jacMat F y k j) x v * v j +
      jacMat F x k j * (-chrV q p x v) j)) = -chrV g h (F x) (jacMat F x *ᵥ v) k := by
  have htrans (j : Fin 3) : fderiv ℝ (fun y => jacMat F y k j) x v =
      ∑ i, v i * ((∑ l, jacMat F x k l * christoffel q p l i j x) -
        ∑ b, ∑ d, jacMat F x b i * jacMat F x d j * christoffel g h k b d (F x)) := by
    rw [fderiv_apply_eq_sum_pd]
    simp_rw [A.trans]
  have hlin : (∑ j, ∑ i, ∑ l, v i * (jacMat F x k l * christoffel q p l i j x) * v j) =
      ∑ l, jacMat F x k l * chrV q p x v l := by
    rw [sum3_rotate]
    simp only [chrV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hquad := diag_pull (jacMat F x) (Matrix.of fun i j => christoffel g h k i j (F x)) v
  simp only [Matrix.of_apply] at hquad
  rw [show chrV g h (F x) (jacMat F x *ᵥ v) k = _ from hquad.symm]
  simp only [htrans, Finset.sum_add_distrib, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    mul_sub, Finset.sum_sub_distrib, sub_mul]
  have hlin' : (∑ j, (∑ i, v i * ∑ l, jacMat F x k l * christoffel q p l i j x) * v j) =
      ∑ l, jacMat F x k l * chrV q p x v l := by
    simpa only [Finset.mul_sum, Finset.sum_mul] using hlin
  rw [hlin', ← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub]
  congr 1
  rw [Finset.sum_comm (f := fun i j => (∑ m, ∑ l, jacMat F x m i * jacMat F x l j *
    christoffel g h k m l (F x)) * v i * v j)]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def line (q p : Point → Eikonal.Mat) (z : Phase) (t : ℝ) : Phase :=
  ((z.1.1, z.1.2 + t • z.2), z.2 + t • (-chrV q p z.1.2 z.2))

theorem line_zero (q p : Point → Eikonal.Mat) (z : Phase) : line q p z 0 = z := by
  simp [line]

theorem line_derivative (x v : Point) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)

theorem line_deriv (q p : Point → Eikonal.Mat) (z : Phase) :
    HasDerivAt (line q p z) (spray (fun _ => q) (fun _ => p) z) 0 :=
  ((hasDerivAt_const _ z.1.1).prodMk (line_derivative _ _)).prodMk (line_derivative _ _)

theorem compose_line {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → E} {H : E → V} {x v : E}
    (hf : HasDerivAt f v 0) (he : f 0 = x) (hH : DifferentiableAt ℝ H x) :
    HasDerivAt (H ∘ f) (fderiv ℝ H x v) 0 := by
  subst x
  exact hH.hasFDerivAt.comp_hasDerivAt _ hf

theorem Pullback.lift_deriv (A : Pullback q p g h ψ φ F z.1.2) :
    HasDerivAt (lift F ∘ line q p z) (spray (fun _ => g) (fun _ => h) (lift F z)) 0 := by
  have he : z.1.2 + (0 : ℝ) • z.2 = z.1.2 := by simp
  have hx := line_derivative z.1.2 z.2
  have hfx := compose_line hx he A.change.differentiableAt
  rw [← jac_action A.change.differentiableAt] at hfx
  refine ((hasDerivAt_const _ z.1.1).prodMk hfx).prodMk (hasDerivAt_pi.mpr fun k => ?_)
  change HasDerivAt (fun t : ℝ => (jacMat F (z.1.2 + t • z.2) *ᵥ
    (z.2 + t • (-chrV q p z.1.2 z.2))) k) (-chrV g h (F z.1.2) (jacMat F z.1.2 *ᵥ z.2) k) _
  rw [← A.acceleration]
  unfold mulVec dotProduct
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hj : AnalyticAt ℝ (fun y => jacMat F y k j) z.1.2 :=
    analyticAt_pd (ContDiffAt.analyticAt (contDiffAt_pi.mp A.change.contDiffAt k)) j
  have hh := (compose_line hx he hj.differentiableAt).mul
    (hasDerivAt_pi.mp (line_derivative z.2 (-chrV q p z.1.2 z.2)) j)
  simp only [Function.comp_apply, zero_smul, add_zero] at hh
  exact hh

theorem Pullback.geo (A : Pullback q p g h ψ φ F z.1.2) {U V : Phase → ℝ}
    (hU : AnalyticAt ℝ U z) (hV : AnalyticAt ℝ V (lift F z))
    (he : U =ᶠ[𝓝 z] V ∘ lift F) :
    D (fun _ => q) (fun _ => p) U z = D (fun _ => g) (fun _ => h) V (lift F z) := by
  have d := line_deriv q p z
  have hz := line_zero q p z
  have hc : Tendsto (line q p z) (𝓝 0) (𝓝 z) :=
    by simpa only [hz] using d.continuousAt.tendsto
  have dv := compose_line A.lift_deriv (congrArg (lift F) hz) hV.differentiableAt
  exact (compose_line d hz hU.differentiableAt).unique
    (dv.congr_of_eventuallyEq (he.comp_tendsto hc))

theorem Pullback.symbol (n : ℕ) (A : Pullback q p g h ψ φ F z.1.2) :
    tensorSymbol q p ψ n z = tensorSymbol g h φ n (lift F z) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      have he : φ (F z.1.2) = ψ z.1.2 := A.potential.self_of_nhds
      simp [tensorSymbol, P, Hansen.symbol, symF, ghTensor, lift, he]
    | succ m =>
      have ht : Tendsto (fun y : Phase => y.1.2) (𝓝 z) (𝓝 z.1.2) :=
        (continuous_snd.comp continuous_fst).continuousAt
      have he : tensorSymbol q p ψ m =ᶠ[𝓝 z] tensorSymbol g h φ m ∘ lift F :=
        (ht.eventually A.near).mono fun _ h => ih m (by omega) h
      rw [A.src.step (z := z), A.dst.step (z := lift F z), A.curv,
        A.geo (A.src.symbol_an m) (A.dst.symbol_an m) he, ih (m - 1) (by omega) A]

theorem Pullback.moments (A : Pullback q p g h ψ φ F 0) (hv : F 0 = 0)
    (hJ : jacMat F 0 = 1) (n : ℕ) : ghMoment q p ψ n = ghMoment g h φ n := by
  refine stf_of_symT fun v => ?_
  have he := A.symbol (z := ((0, 0), v)) n
  have h : lift F ((0, 0), v) = ((0, 0), v) := by simp [lift, hv, hJ]
  rw [h] at he
  exact he

end

end StationaryEnds.Hansen
