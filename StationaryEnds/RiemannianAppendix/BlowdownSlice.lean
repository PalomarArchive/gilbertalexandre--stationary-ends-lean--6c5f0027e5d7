module

public import StationaryEnds.RiemannianAppendix.BlowdownRicci

/-!
# Local slices of a smooth limiting cylinder

This intermediate form of the disk hypotheses keeps only metric
conditions. All curvature limits and nonnegativity follow from smooth
compactness in the charts and the original exterior equations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst Chart

variable {X Y : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {e : Plane → Y}
  {t : ℝ} {H : E3 → Bil3}

structure Slice (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (e : Plane → Y) (t : ℝ) (H : E3 → Bil3) where
  param : Parametrization g S (fun n => U n ∘ normalMap t e) H
  bounded : param.bounded
  pos : ∀ v, v ≠ 0 → 0 < H 0 v v
  gauss : ∀ x ∈ param.K, ∀ v, H x v v =
    (t * (split v).1)^2 + H x (transverse v) (transverse v)
  radius : TendstoUniformlyOn
    (fun n u => dist (Φ (U n (normalMap t e u))) o / S n)
    (fun u => (normalMap t e u).1) atTop param.K

namespace Slice

variable (A : Slice Φ o g S U e t H)

lemma jets (hg : ContDiff ℝ ∞ g) :
    JetLimit (fun n => scaledPullback g (S n) (U n ∘ normalMap t e)) H (interior A.param.K) :=
  A.bounded.jetLimit hg

lemma zero : (0:E3) ∈ interior A.param.K := mem_interior_iff_mem_nhds.mpr A.param.center

include A

lemma smooth (hg : ContDiff ℝ ∞ g) : ∀ᶠ y in 𝓝 (0:E3), ContDiffAt ℝ ∞ H y :=
  eventually_of_mem (isOpen_interior.mem_nhds A.zero) fun _ hy =>
    (A.jets hg).smooth.contDiffAt (isOpen_interior.mem_nhds hy)

lemma regular (hg : ContDiff ℝ ∞ g) (hS : Tendsto S atTop atTop) :
    ∀ᶠ p in around 0, ∀ᶠ y in 𝓝 p.2, RegularAt (U p.1 ∘ normalMap t e) y := by
  obtain ⟨R,c,B,_,hb⟩ := A.param.bounds hg hS A.pos
  have hh : ∀ᶠ u in 𝓝 (0:E3), u ∈ ball 0 (2*R) :=
    ball_mem_nhds _ (mul_pos two_pos hb.radius)
  filter_upwards [tendsto_fst.eventually hb.chart,tendsto_snd.eventually hh.eventually_nhds]
    with p hp hz
  exact hz.mono fun _ hy => hp.regular hy

lemma exterior {P : E3 → Prop} (h : ∀ᶠ z in ADM.infinity, P z) (ht : 0 < t)
    (hS : Tendsto S atTop atTop) :
    ∀ᶠ p in around 0, P (U p.1 (normalMap t e p.2)) := by
  obtain ⟨R,hR⟩ := PhysicalBand.exterior (Φ := Φ) (o := o) h
  have hh : TendstoUniformlyOn
      (fun p : ℕ × E3 => fun u => dist (Φ (U p.1 (normalMap t e u))) o / S p.1)
      (fun u => (normalMap t e u).1) (around 0) A.param.K :=
    fun V hV => tendsto_fst.eventually (A.radius V hV)
  have hs : Tendsto Prod.snd (around 0) (𝓝[A.param.K] (0:E3)) := by
    rw [nhdsWithin_eq_nhds.mpr A.param.center]
    exact tendsto_snd
  have hc : Continuous (fun u => (normalMap t e u).1) := by
    change Continuous (fun u => t * (1 + (split u).1))
    fun_prop
  have h₀ : t/2 < (normalMap t e 0).1 := by simpa [normalMap] using half_lt_self ht
  filter_upwards [(hh.tendsto_comp hc.continuousAt.continuousWithinAt hs).eventually
    (lt_mem_nhds h₀),tendsto_fst.eventually (hS.eventually (eventually_gt_atTop (0:ℝ))),
    tendsto_fst.eventually ((hS.const_mul_atTop (half_pos ht)).eventually (eventually_gt_atTop R))]
      with p h₁ h₂ h₃
  exact (hR _ (lt_trans h₃ ((lt_div_iff₀ h₂).mp h₁))).self_of_nhds

lemma symmetric (C : MetricConnection g) :
    ∀ᶠ x in 𝓝 (0:E3), ∀ v w, H x v w = H x w v := by
  filter_upwards [A.param.center] with x hx v w
  have hc (v w : E3) : Continuous (fun B : Bil3 => B v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have h := A.param.metric.tendsto_at hx
  refine tendsto_nhds_unique_of_eventuallyEq (((hc v w).tendsto _).comp h)
    (((hc w v).tendsto _).comp h) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,scaledPullback_apply]
  rw [C.symm]

theorem ricci (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    {a : ℕ × E3 → E3} {a₀ : E3} (ha : Tendsto a (around 0) (𝓝 a₀)) :
    let T := fun n => U n ∘ normalMap t e
    Tendsto (fun p => C.ricci (T p.1 p.2) (fderiv ℝ (T p.1) p.2 (a p))) (around 0)
      (𝓝 (Ric H 0 a₀ a₀)) := by
  intro T
  apply (Ric_limit (A.jets C.smooth) A.zero A.pos ha ha).congr'
  filter_upwards [A.regular C.smooth hS,tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ)))] with p hr hs
  exact (Ric_natural C hs hr _ _).symm

variable {v w : E3 → ℝ}

theorem trace (C : MetricConnection g) (ht : 0 < t) (hS : Tendsto S atTop atTop)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    let T := fun n => U n ∘ normalMap t e
    Tendsto (fun p => S p.1^2 * C.ernstEnergy v w (T p.1 p.2)) (around 0)
      (𝓝 (Scal H 0)) := by
  intro T
  apply (Scal_limit (A.jets C.smooth) A.zero A.pos).congr'
  filter_upwards [A.regular C.smooth hS,tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ))),A.exterior he ht hS] with p hr hs hv
  exact (Scal_natural C hs hr hv).symm

theorem nonnegative (C : MetricConnection g) (ht : 0 < t) (hS : Tendsto S atTop atTop)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) (a : E3) :
    0 ≤ Ric H 0 a a := by
  have : (around 0).NeBot := by unfold around; infer_instance
  exact ge_of_tendsto (A.ricci C hS tendsto_const_nhds)
    ((A.exterior he ht hS).mono fun _ hh => C.ricci_nonneg hh _)

theorem skew (C : MetricConnection g) (hS : Tendsto S atTop atTop)
    (a b c d : E3) : H 0 (R H 0 a b c) d + H 0 c (R H 0 a b d) = 0 := by
  have : (around 0).NeBot := by unfold around; infer_instance
  let T := fun n => U n ∘ normalMap t e
  let G := fun n => scaledPullback g (S n) (T n)
  have h (w : E3) : Tendsto (fun p => R (G p.1) p.2 a b w) (around 0) (𝓝 (R H 0 a b w)) :=
    R_limit (A.jets C.smooth) A.zero A.pos tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  have hm := (A.jets C.smooth).tendsto A.zero
  have h₁ := apply_limit (apply_limit hm (h c)) (tendsto_const_nhds (x := d))
  have h₂ := apply_limit (apply_limit hm (tendsto_const_nhds (x := c))) (h d)
  apply tendsto_nhds_unique_of_eventuallyEq (h₁.add h₂) tendsto_const_nhds
  filter_upwards [A.regular C.smooth hS,tendsto_fst.eventually
    (hS.eventually (eventually_gt_atTop (0:ℝ)))] with p hr hs
  dsimp only [G,T]
  rw [scaledPullback_apply,scaledPullback_apply,natural C hs hr,natural C hs hr,
    ← mul_add,C.skew,mul_zero]

end Slice

end StationaryEnds.RiemannianAppendix.Blowdown
