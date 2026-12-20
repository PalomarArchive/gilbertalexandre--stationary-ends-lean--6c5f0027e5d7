module

public import StationaryEnds.Completion.CompletePerturbation

/-!
# Filling the compact interior of a smooth exterior

Smooth convex interpolation gives positive global metrics and positive
lapses with unchanged exterior germs. Pointwise matrix coefficients and
bilinear fields are converted in both directions.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open Coupled.Ernst Elliptic Matrix
open ADM (infinity)

theorem smooth_fill {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E3 → Y} {P : Y → Prop} {b : Y} (hb : P b)
    (hc : ∀ x, P x → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P ((1-t) • b + t • x))
    (hf : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ f x ∧ P (f x)) :
    ∃ a : E3 → Y, ContDiff ℝ ∞ a ∧ (∀ x, P (a x)) ∧ a =ᶠ[infinity] f := by
  obtain ⟨R,hR,ha⟩ := ADM.eventually_iff.mp hf
  let χ := fun x : E3 => Real.smoothTransition (‖x‖ - (R+1))
  let a := fun x => (1 - χ x) • b + χ x • f x
  have hz (y : E3) (hy : ‖y‖ < R + 1) : a y = b := by
    simp [a,χ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le)]
  refine ⟨a,contDiff_iff_contDiffAt.mpr fun x => ?_,?_,?_⟩
  · by_cases hx : R < ‖x‖
    · have hn := norm_pos_iff.mp (hR.trans hx)
      have hd : ContDiffAt ℝ ∞ χ x := Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_id.norm ℝ hn).sub contDiffAt_const)
      exact ((contDiffAt_const.sub hd).smul contDiffAt_const).add (hd.smul (ha x hx).1)
    apply (contDiffAt_const (c:=b)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < R + 1 by linarith))] with y hy
    exact hz y hy
  · intro x
    by_cases hx : R < ‖x‖
    · exact hc _ (ha x hx).2 _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    rwa [hz x (by linarith)]
  · filter_upwards [ADM.eventually_gt (R+2)] with x hx
    simp [a,χ,Real.smoothTransition.one_of_one_le
      (show 1 ≤ ‖x‖ - (R+1) by linarith)]

theorem convex_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < (1-t) * a + t * b := by
  rcases ht'.eq_or_lt with h|h
  · simpa [h]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht hb.le)

theorem fill_lapse {v : E3 → ℝ}
    (hv : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ v x ∧ 0 < v x) :
    ∃ w : E3 → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 < w x) ∧ w =ᶠ[infinity] v :=
  smooth_fill (P:=fun x => 0 < x) one_pos (fun _ hp _ ht hs => convex_pos one_pos hp ht hs) hv

def Positive (B : Bil3) : Prop :=
  (∀ u w, B u w = B w u) ∧ ∀ u, u ≠ 0 → 0 < B u u

theorem flat_positive : Positive flatMetric :=
  ⟨fun u w => real_inner_comm w u,fun _ hu => real_inner_self_pos.mpr hu⟩

theorem mat_positive {M : Mat3} (hM : M.PosDef) : Positive (matBil M) := by
  constructor
  · intro u v
    have he : Mᵀ = M := by simpa using hM.isHermitian.eq
    rw [matBil_apply,matBil_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : M j i = M i j := congrArg (fun A => A i j) he
    rw [hij,mul_comm (u.ofLp _)]
  intro u hu
  have he := hM.dotProduct_mulVec_pos (show u.ofLp ≠ 0 from fun hh =>
    hu (congrArg (WithLp.toLp 2) hh))
  simpa only [matBil_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using he

theorem fill_metric {g : E3 → Bil3}
    (hg : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ g x ∧ Positive (g x)) :
    ∃ h : E3 → Bil3, Nonempty (MetricConnection h) ∧ h =ᶠ[infinity] g := by
  have hc (x : Bil3) (hx : Positive x) (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ 1) :
      Positive ((1-t) • flatMetric + t • x) := by
    constructor
    · intro u v
      change (1-t) * ⟪u,v⟫ + t * x u v = (1-t) * ⟪v,u⟫ + t * x v u
      rw [hx.1,real_inner_comm]
    exact fun u hu => convex_pos (flat_positive.2 _ hu) (hx.2 _ hu) ht hs
  obtain ⟨h,hd,hp,he⟩ := smooth_fill flat_positive hc hg
  exact ⟨h,⟨MetricConnection.leviCivita hd (fun x => (hp x).1) (fun x => (hp x).2)⟩,he⟩

theorem physical_smooth {Q : MetricField} {x : E3}
    (hQ : ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) :
    ContDiffAt ℝ ∞ (physicalForm Q) x := by
  unfold physicalForm matBil
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hQ i j).smul contDiffAt_const

theorem physical_limit {Q : MetricField} (hQ : Tendsto Q infinity (𝓝 1)) :
    Tendsto (physicalForm Q) infinity (𝓝 flatMetric) := by
  have hh : matBil 1 = flatMetric := by ext v w; exact ADM.form_identity _ _
  rw [← hh]
  have hc : Continuous (matBil : Mat3 → Bil3) := by
    unfold matBil
    fun_prop
  exact (hc.tendsto _).comp hQ

theorem chart_physical (Q : MetricField) : chartMetric (physicalForm Q) = Q := by
  ext x i j
  exact matBil_single (Q x) i j


end

end StationaryEnds.Completion.Geometry
