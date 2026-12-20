module

public import StationaryEnds.Completion.AnalyticEnd

/-!
# A single radial chart at all orders

The geodesic contraction uses a cutoff depending on the derivative order.
Uniqueness of its small solution makes all of these branches equal on a
tail. The same outgoing geodesics therefore give all Cartesian derivative
estimates, the exact radial gauge and an analytic conformal completion.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric Elliptic ADM Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The remote part of the fixed point branch is independent of both the
regularity cutoff and the exterior radius used to define the operator. -/
theorem outgoing_branch_eq {Γ : E3 → Acceleration} {R S : ℝ} {n m : ℕ}
    {h : ExteriorBounds R (-(5/2)) n Γ} {k : ExteriorBounds S (-(5/2)) m Γ}
    {W V : E3 → RayProfile} (hb : ContractiveBranch (profileOperator h) W)
    (hc : ContractiveBranch (profileOperator k) V) : W =ᶠ[infinity] V := by
  filter_upwards [hb,hc,ADM.eventually_gt (R+4),ADM.eventually_gt (S+4)] with x hx hy hr hs
  apply hy.2.2 _ hx.1.le
  refine Eq.trans ?_ hx.2.1
  unfold profileOperator
  apply congrArg rayTail
  ext1 τ
  have hp : R+2 < ‖profilePosition (x,W x) τ‖ :=
    lt_of_lt_of_le (show R+2 < ‖x‖ - ‖W x‖ by linarith [hx.1])
      (profilePosition_lower (x,W x) τ)
  have hq : S+2 < ‖profilePosition (x,W x) τ‖ :=
    lt_of_lt_of_le (show S+2 < ‖x‖ - ‖W x‖ by linarith [hx.1])
      (profilePosition_lower (x,W x) τ)
  rw [geodesicForce_eval,geodesicForce_eval,h.family_apply hp,k.family_apply hq]

theorem simultaneous_straightening {Γ : E3 → Acceleration}
    (hg : ∀ n, Estimate cartesian n (-(5/2)) Γ) :
    ∃ w, ∀ n : ℕ, Straightens (n+1) Γ w := by
  obtain ⟨R,h⟩ := (hg (0+1)).exterior_bounds
  obtain ⟨W,hb,_⟩ := fixed_point_decay (profileOperator_estimate h) (by norm_num)
  refine ⟨positionError W,?_⟩
  intro n
  obtain ⟨S,k⟩ := (hg (n+1)).exterior_bounds
  obtain ⟨V,hc,hV⟩ := fixed_point_decay (profileOperator_estimate k) (by norm_num)
  have hw := positionError_estimate (hV.congr (outgoing_branch_eq hc hb))
  have hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (displaced (positionError W)) x :=
    hw.smooth.mono fun x hx => differentiableAt_id.add (hx.differentiableAt (by simp))
  exact ⟨hw, exterior_diffeomorphism (by simp) hw.smooth
    (hw.tendsToZero (by norm_num)) (hw.derivative.tendsToZero (by norm_num)),
    hb.geodesic_change hs, hb.integral_equation hs⟩

namespace Coupled.Ernst

/-- The all-order entry estimates and the smooth analytic completion
are realized by one chart. In particular the chart is fixed before
the order of differentiation is chosen. -/
structure RadialEntry (Q : MetricField) (Z : Pair) (w : R3 → R3) : Prop where
  straight : ∀ n : ℕ, Straightens (n+1) (exteriorConnection (physicalForm Q)) w
  metric : ∀ n, Completion.Estimate cartesian n (-(3/2))
    (fun y => pullForm (physicalForm Q) (displaced w) y - flatForm)
  radial : ∀ᶠ y in infinity, ∀ u,
    pullForm (physicalForm Q) (displaced w) y y u = ⟪y,u⟫
  potential : ∀ n k, Completion.Estimate cartesian n (-1)
    (fun y => Z k (displaced w y))
  analytic : AnalyticEnd Q Z (displaced w)

theorem all_order_entry {Q : MetricField} {Z : Pair}
    (h : ∀ n, PhysicalEnd n Q Z)
    (hs : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y) :
    ∃ w, RadialEntry Q Z w := by
  obtain ⟨w,hw⟩ := simultaneous_straightening
    (fun n => exteriorConnection_estimate (n:=n) (h (n+1)).form_estimate)
  have hc := exteriorConnection_compatible (n:=6) (h 7).form_estimate (h 7).symmetric_form
  have hm := fun n => (hw n).metric (h n).form_estimate
  have hr := ((hw 5).transformed_geometry (n:=4) (h 5).form_estimate hc).2
  have hz := fun n k =>
    (hw n).compose (Nat.le_succ n) (by norm_num) ((h n).potential k)
  refine ⟨w,hw,hm,hr,hz,?_⟩
  have he : ∀ᶠ y in infinity, ∀ v u, pullForm (physicalForm Q) (displaced w) y v u =
      pullForm (physicalForm Q) (displaced w) y u v := by
    filter_upwards [(hw 5).sends.eventually (h 7).symmetric_form] with y hy
    intro v u
    rw [pullForm_apply,pullForm_apply,hy]
  obtain ⟨R,hR⟩ := kelvin_bounds (Z:=fun k y => Z k (displaced w y)) (hm 5) he hr (hz 5)
  have hy : ∀ᶠ y in infinity, ContDiffAt ℝ 3 (displaced w) y :=
    (hw 5).estimate_change.smooth.mono fun _ hy => hy.of_le (by norm_num)
  obtain ⟨r,hb,ho⟩ := (h 7).change (by decide) hy (hw 5).sends hR
  obtain ⟨s,U,ha⟩ := ExteriorCompletion.of_bounds hb ho
    ((hw 5).estimate_change.smooth.mono fun _ h' => h'.of_le (by norm_num))
  exact ⟨(h 7).smooth_chart hs (hw 5) hb ha.metric_analytic,s,U,ha⟩

end Coupled.Ernst

end StationaryEnds.Completion
