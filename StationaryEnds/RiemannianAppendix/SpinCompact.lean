module

public import StationaryEnds.RiemannianAppendix.SpinCost

/-!
# The compact-side Neumann obstruction

The boundary phase is the first coordinate of the torus. Its
primitive periods force an odd spin pairing, while the two terms
containing the boundary connection cancel. Sum over disjoint regular
intervals to obtain the estimate for the whole circle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {S : Set E3} {R : Ramp} {f k : E3 → ℝ} {D : Stokes.Form E3}
    {Y Z : Plane → E3} {s : ℤ} {L : ℝ} {W : E3 → ℝ} {B : Plane → ℝ}
    {g : E3 → Bil3} (C : MetricConnection g)

lemma first_period : PeriodicLift Prod.fst 1 0 := by
  exact ⟨contDiff_fst,fun _ => by simp,fun _ => by simp⟩

lemma first_derivative (z : Plane) : fderiv ℝ (Prod.fst : Plane → ℝ) z (1,0) = 1 := by
  rw [fderiv_fst]
  rfl

lemma first_trace (hY : Defining S Y k)
    (hf : SmoothPhase S f D) (ha : Active S R f D)
    (he : ∀ z, (f (Y z) : Circle) = (z.1 : Circle)) :
    RegularTrace S f D Y k Prod.fst 1 0 R := by
  have T : Trace S f D Y k Prod.fst 1 0 := ⟨hY,hf,first_period,fun z => (he z).symm⟩
  refine ⟨T,ha,fun z _ => ⟨fderiv ℝ Y z (1,0),hY.tangent _ _,?_⟩⟩
  rw [← T.pull,first_derivative]
  exact one_ne_zero

lemma compact_rim (T : RegularTrace S f D Y k Prod.fst 1 0 R)
    (hZ : Reference Y (inward Y k) Z) (h : WeightBound R L)
    (hB : BoundaryBound C Y k D B) (hb : IntegrableOn B square)
    (hb' : ∀ z ∈ square, 0 ≤ B z) :
    R.width * |metricRim C R Prod.fst Y (phaseNormal D ∘ Y) (inward Y k) Z| ≤
      2*L * ∫ z in square ∩ {z | R.active (f (Y z))}, B z := by
  rw [T.coordinate_rim C hZ (fun z _ => (first_derivative z).trans_ne one_ne_zero),abs_neg]
  have he : {z | R.active (f (Y z))} = {z : Plane | R.active z.1} :=
    Set.ext fun z => (R.active_of_circle (T.value z)).symm
  rw [he]
  have hi := T.line_weight C h T.inner hB hb hb' (measurable_edge T.lift R)
    inter_subset_left (fun _ hx ha => ⟨hx,ha⟩)
  have hh := mul_nonneg R.width_pos.le (abs_nonneg
    (R.flux Prod.fst C Y (innerAxis g Y D k)))
  unfold innerAxis at *
  linarith

theorem compact_interval (h : WeightBound R L)
    (hs : IsCompact S) (hv : volume (frontier S) = 0) (hY : Defining S Y k)
    (hs' : |s| = 1) (hb : BoundaryStokes S (fun _ : Fin 1 => Y) (fun _ => s))
    (hf : SmoothPhase S f D) (he : ∀ z, (f (Y z) : Circle) = (z.1 : Circle))
    (hW : BulkBound C S D W) (hB : BoundaryBound C Y k D B)
    (hi : IntegrableOn W S) (hj : IntegrableOn B square) (hw : ∀ x ∈ S, 0 ≤ W x)
    (hg : ∀ z ∈ square, 0 ≤ B z) (ha : Active S R f D) :
    π^2*R.width ≤ π*L*((∫ x in S ∩ {x | R.active (f x)}, W x) +
      (∫ z in square ∩ {z | R.active (f (Y z))}, B z)) := by
  obtain ⟨Z,hZ⟩ := hY.reference_exists
  have T := first_trace hY hf ha he
  have h₀ := hb.metric_degree C hs hv hf ha (a := fun _ => 1) (b := fun _ => 0)
    (k := fun _ => k) (F := fun _ => Prod.fst) (Z := fun _ => Z)
    (fun _ => T.toTrace) (fun _ => T.transverse)
    (m := 0) (sign_odd hs') (fun i hi => False.elim (hi (Subsingleton.elim i _)))
    (fun h => sign_odd (by norm_num : |(1:ℤ)| = 1) h.1) (fun _ => hZ)
  have hu := bulk_weight C h hs ha hf hi hw
    (fun _ hx hA => hW _ hx (ha _ hx hA))
    (hf.measurable_active hs.measurableSet R) inter_subset_left
    (fun _ hx hA => ⟨hx,hA⟩)
  have ht := angular_sum (B := fun _ : Fin 1 =>
    ∫ z in square ∩ {z | R.active (f (Y z))}, B z)
    (sign := fun _ => s) (fun _ => hs') R.width_pos h₀ hu
    (fun _ => compact_rim C T hZ h hB hj hg)
  simpa only [Fin.sum_univ_one] using ht

theorem compact_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ {g : E3 → Bil3} (C : MetricConnection g), CompactEstimate C K := by
  obtain ⟨L,hL,h⟩ := Ramp.uniform_bound
  have h₀ := mul_pos pi_pos (zero_lt_one.trans_le hL)
  refine ⟨π*L,h₀,?_⟩
  intro g C S Y k s f D W B hs hv hY hs' hb hf he hW hB hi hj hw hg
  apply regular_sum hs hY.smooth.continuous hY.mem hf.continuous_form hf hi hj hw hg h₀.le
  intro a b ha hab hb' hd
  let R : Ramp := ⟨a,b,ha,hab,hb'⟩
  exact compact_interval C (h R) hs hv hY hs' hb hf he hW hB hi hj hw hg
    (fun _ hx hA => hd _ hx (Ioo_subset_Icc_self hA))

end Spin

end StationaryEnds.RiemannianAppendix.Cut
