module

public import StationaryEnds.RiemannianAppendix.BlowdownGluedEnergy
public import StationaryEnds.RiemannianAppendix.DiskDevelopment
public import StationaryEnds.RiemannianAppendix.FlatRicciIdentity

/-!
# Flatness of every interior limiting disk

The normalized physical Ricci pairings are dominated by the Ernst
energy times the pullback metric. Their limit is zero. The dimension
three curvature identity then supplies a flat metric in each disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Glued

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} {D : Disks P g} (G : Glued D)

open MetricConnection Completion.Coupled.Ernst Chart

variable {v w : E3 → ℝ} {x : E3}

lemma diagonal_bound (C : MetricConnection g) (h : StationaryAt (chartMetric g) v w x)
    (a : E3) : C.ricci x a ≤ C.ernstEnergy v w x * g x a a := by
  have hh (f : E3 → ℝ) : (fderiv ℝ f x a)^2 ≤ C.gradientSq f x * g x a a := by
    rw [← C.gradient_pair]
    exact C.cauchy _ _ _
  rw [C.ricci_orbit h,ernstEnergy,div_mul_eq_mul_div,add_mul]
  exact div_le_div_of_nonneg_right (add_le_add (hh v) (hh w)) (by positivity)

lemma pairing_bound (C : MetricConnection g) (h : StationaryAt (chartMetric g) v w x)
    (a b : E3) : |C.ricciPair x a b| ≤ C.ernstEnergy v w x * (g x a a + g x b b) := by
  rw [mul_add]
  apply le_trans _ (add_le_add (diagonal_bound C h a) (diagonal_bound C h b))
  rw [C.ricciPair_orbit h,C.ricci_orbit h,C.ricci_orbit h,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ 2 * v x^2),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (fderiv ℝ v x a + fderiv ℝ v x b),
    sq_nonneg (fderiv ℝ v x a - fderiv ℝ v x b),sq_nonneg (fderiv ℝ w x a + fderiv ℝ w x b),
    sq_nonneg (fderiv ℝ w x a - fderiv ℝ w x b),sq_nonneg (fderiv ℝ v x a),
    sq_nonneg (fderiv ℝ v x b),sq_nonneg (fderiv ℝ w x a),sq_nonneg (fderiv ℝ w x b)]

lemma rescaled_bound (C : MetricConnection g) {F : E3 → E3} {s : ℝ} (hs : 0 < s)
    (h : StationaryAt (chartMetric g) v w (F x)) (a b : E3) :
    |C.ricciPair (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)| ≤
      s^2 * C.ernstEnergy v w (F x) * (scaledPullback g s F x a a + scaledPullback g s F x b b) := by
  apply (pairing_bound C h _ _).trans_eq
  rw [scaledPullback_apply,scaledPullback_apply]
  field_simp

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ} {C : MetricConnection g}

include G in
lemma ricci_zero (hp : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (h : D.Rigid C) (hal : AlignedNormals μ o r₀)
    (he : ∀ᶠ y in ADM.infinity, StationaryAt (chartMetric g) v w y)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hz : D.radius i x ∈ band) (a b : E3) :
    (D.connection C i).ricciPair x a b = 0 := by
  have : (around x).NeBot := by unfold around; infer_instance
  have hr := G.ricci_limit C hS i hx (tendsto_const_nhds (x:=a)) (tendsto_const_nhds (x:=b))
  have hu := G.energy_limit C hS he i hx hz
  rw [G.scalar_zero hp hg hS h hal he i hx hz] at hu
  have hm := (G.extension_jet C i).tendsto hx
  have ht (a : E3) := apply_limit (apply_limit hm (tendsto_const_nhds (x:=a)))
    (tendsto_const_nhds (x:=a))
  have hd := hu.mul ((ht a).add (ht b))
  rw [zero_mul] at hd
  have hh := (h.smooth i x hx).continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
  refine abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hr.abs hd ?_)
  filter_upwards [tendsto_fst.eventually (G.exterior hS he),tendsto_snd.eventually hh,
    tendsto_fst.eventually (hS.eventually (eventually_gt_atTop 0))] with q hq hv hs
  exact rescaled_bound C hs (F:=G.patch i q.1) (x:=q.2)
    (hq _ (band_glue hv)).self_of_nhds _ _

include G in
theorem flat (C : MetricConnection g) (hp : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (hb : P.Thick μ) (hal : AlignedNormals μ o r₀)
    (he : ∀ᶠ y in ADM.infinity, StationaryAt (chartMetric g) v w y) : D.FlatGeometry C := by
  obtain ⟨_,_,hvol,_⟩ := hal.endNormals.limit
  have h := D.rigid C hp hS hb hvol hal hg he
  intro i x hx hz
  exact ⟨h.smooth i x hx,h.unit i x hx,h.homothetic i x hx,
    (D.connection C i).curvature_of_ricci_zero (G.ricci_zero hp hg hS h hal he i hx hz)⟩

end Glued

end StationaryEnds.RiemannianAppendix.Blowdown
