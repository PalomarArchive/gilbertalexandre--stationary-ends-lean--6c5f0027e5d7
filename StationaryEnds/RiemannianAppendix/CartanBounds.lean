module

public import StationaryEnds.RiemannianAppendix.CartanDerivative

/-!
# Bounds for every metric derivative from curvature bounds

The curvature equation first estimates one more ordinary derivative
of the full tensor tower. The radial equations then control the state
through the same order. This induction never shrinks the chart.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Cartan

open Set Filter Topology Metric
open scoped ContDiff

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 900000

attribute [local instance] stateModule
attribute [local instance] Tensor.finite

private theorem finite_proper (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ProperSpace E := by infer_instance

private theorem finite_complete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : E3 → Bil3} {C : MetricConnection g} {S : ℝ}

/-- Zeroth-order control suffices, with the last two conditions
balancing the two off-diagonal blocks of the radial system. -/
structure Control (N : C.NormalFrame S) (J : CurvatureTower C) (ε B d : ℝ)
    (M : ℕ → ℝ) : Prop where
  small : 0 < ε
  upper : ε ≤ 1
  radius : 0 < B
  weight : 0 < d
  constant : ∀ k, 1 ≤ M k
  curvature : ∀ k, ∀ x ∈ closedBall (0:E3) B, ‖N.r J ε k x‖ ≤ M k
  first : d⁻¹ * B ≤ 1/2
  second : d * ε * M 0 * B ≤ 1/2

variable {N : C.NormalFrame S} {J : CurvatureTower C} {ε B d : ℝ} {M : ℕ → ℝ}

theorem Control.matrix_bound (h : Control N J ε B d M) (x : E3)
    (hx : x ∈ closedBall (0:E3) B) :
    ‖matrix d (data N J ε x)‖ ≤ 1/2 :=
  matrix_small h.weight h.radius.le (zero_le_one.trans (h.constant 0))
    (by simpa [data,mem_closedBall] using hx) (h.curvature 0 _ hx)
    h.small.le h.first h.second

variable (J : CurvatureTower C) (B d : ℝ) (M : ℕ → ℝ)

def CurvatureBound (k i : ℕ) (D : ℝ) : Prop :=
  ∀ {S ε : ℝ} (N : C.NormalFrame S), Control N J ε B d M →
    ∀ x ∈ closedBall (0:E3) B, JetAt k D (N.r J ε i) x

def StateBound (k : ℕ) (D : ℝ) : Prop :=
  ∀ {S ε : ℝ} (N : C.NormalFrame S), Control N J ε B d M →
    ∀ x ∈ closedBall (0:E3) B, JetAt k D (state N d ε) x

theorem state_bound {k : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (h : CurvatureBound J B d M k 0 D) : ∃ L : ℝ, 1 ≤ L ∧ StateBound J B d M k L := by
  obtain ⟨R,_,hr⟩ := JetAt.compact (isCompact_closedBall (0:E3) B)
    (f := id) (fun _ _ => contDiff_id.contDiffAt) k
  have : ProperSpace Data := finite_proper Data
  have hmax := hD.trans (le_max_left D R)
  obtain ⟨P,hP,hp⟩ := Radial.composition (G := E3) (matrix_smooth d) k hmax
  obtain ⟨Q,_,hq⟩ := Radial.composition (G := E3) (source_smooth d) k hmax
  have : CompleteSpace State := finite_complete State
  refine ⟨Radial.estimate (max P Q) k, Radial.estimate_ge_one _ _, ?_⟩
  intro S ε N hc x hx
  have hz (y : E3) (hy : y ∈ closedBall (0:E3) B) :
      JetAt k (max D R) (data N J ε) y := by
    have hu : ‖ε‖ ≤ max D R := by
      rw [Real.norm_of_nonneg hc.small.le]
      exact hc.upper.trans hmax
    exact ((hr _ hy).mono le_rfl (le_max_right _ _)).pair
      (((h N hc _ hy).mono le_rfl (le_max_left _ _)).pair
        ((JetAt.constant k y ε).mono le_rfl hu))
  exact Radial.coupled (A := matrix d ∘ data N J ε)
    (state_smooth N d ε) ((matrix_smooth d).comp (data_smooth N J ε))
    ((source_smooth d).comp (data_smooth N J ε)) (state_equation N J d ε hc.weight hc.small)
    hc.matrix_bound (fun y hy => (hp _ _ (hz y hy)).mono le_rfl (le_max_left _ _))
    (fun y hy => (hq _ _ (hz y hy)).mono le_rfl (le_max_right _ _)) x hx

theorem curvature_step {k i : ℕ} {L P Q : ℝ} (hL : 1 ≤ L)
    (hs : StateBound J B d M k L) (hp : CurvatureBound J B d M k i P)
    (hq : CurvatureBound J B d M k (i+1) Q) :
    ∃ D : ℝ, 1 ≤ D ∧ CurvatureBound J B d M (k+1) i D := by
  have : ProperSpace (Inputs i) := finite_proper (Inputs i)
  have hh := hL.trans (le_max_left L (max P Q))
  obtain ⟨R,hR,hr⟩ := Radial.composition (G := E3) (rhs_smooth i d) k hh
  refine ⟨max (M i) R,hR.trans (le_max_right _ _),?_⟩
  intro S ε N hc x hx
  have hu : ‖ε‖ ≤ max L (max P Q) := by
    rw [Real.norm_of_nonneg hc.small.le]
    exact hc.upper.trans hh
  have hd : JetAt k (max L (max P Q)) (inputs N J d ε i) x :=
    ((hs N hc _ hx).mono le_rfl (le_max_left _ _)).pair
      (((JetAt.constant k x ε).mono le_rfl hu).pair
        (((hp N hc _ hx).mono le_rfl ((le_max_left P Q).trans (le_max_right _ _))).pair
          ((hq N hc _ hx).mono le_rfl ((le_max_right P Q).trans (le_max_right _ _)))))
  refine Radial.of_deriv (N.r_smooth J ε i) ?_ (hc.curvature _ _ hx)
  rw [derivative_eq N J d ε hc.weight hc.small]
  exact hr _ _ hd

theorem curvature_bound (k i : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ CurvatureBound J B d M k i D := by
  induction k generalizing i with
  | zero =>
    refine ⟨max 1 (M i),le_max_left _ _,?_⟩
    intro S ε N hc x hx
    refine ⟨(N.r_smooth J ε i).contDiffAt,fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact (hc.curvature _ _ hx).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨_,hD,h⟩ := ih 0
    obtain ⟨_,hL,hs⟩ := state_bound J B d M hD h
    obtain ⟨_,_,hp⟩ := ih i
    obtain ⟨_,_,hq⟩ := ih (i+1)
    exact curvature_step J B d M hL hs hp hq

theorem metric_bound (k : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ {S ε : ℝ} (N : C.NormalFrame S), Control N J ε B d M →
      ∀ x ∈ closedBall (0:E3) B,
        JetAt k (ε*D) (fun y => scaledPullback g S N.F y - flatMetric) x := by
  obtain ⟨_,hD,h⟩ := curvature_bound J B d M k 0
  obtain ⟨_,hL,hs⟩ := state_bound J B d M hD h
  have : ProperSpace (State × ℝ) := finite_proper (State × ℝ)
  obtain ⟨R,hR,hr⟩ := Radial.composition (G := E3) error_smooth k hL
  refine ⟨R,hR,?_⟩
  intro S ε N hc x hx
  have hu : ‖ε‖ ≤ _ := (Real.norm_of_nonneg hc.small.le).trans_le (hc.upper.trans hL)
  have he := (hr _ _ ((hs N hc x hx).pair ((JetAt.constant k x ε).mono le_rfl hu))).smul ε
  rw [abs_of_pos hc.small] at he
  rw [error_eq N d ε hc.small]
  exact he

end StationaryEnds.RiemannianAppendix.MetricConnection.Cartan
