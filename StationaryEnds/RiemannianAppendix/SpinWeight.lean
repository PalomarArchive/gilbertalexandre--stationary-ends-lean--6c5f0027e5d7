module

public import StationaryEnds.RiemannianAppendix.SpinCoordinateCost

/-!
# Localization of the phase weight

The weighted volume and boundary expressions vanish off the open
band. We retain the restriction to that band before summing over
a family of disjoint intervals.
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

variable {S : Set E3} {P : Ramp} {f k : E3 → ℝ} {D : Stokes.Form E3}
    {Y Z N : Plane → E3} {F G : Plane → ℝ} {a b : ℤ} {R H L : ℝ}
    {g : E3 → Bil3} (C : MetricConnection g)

def WeightBound (P : Ramp) (L : ℝ) := ∀ s, P.width * |deriv P.degree s| ≤ L

lemma weight_nonneg (h : WeightBound P L) : 0 ≤ L :=
  (mul_nonneg P.width_pos.le (abs_nonneg _)).trans (h 0)

lemma SmoothPhase.measurable_active (hf : SmoothPhase S f D) (hs : MeasurableSet S)
    (P : Ramp) : MeasurableSet (S ∩ {x | P.active (f x)}) := by
  let T := {x | P.active (f x)}
  have he : S ∩ T = S ∩ interior T := by
    refine Set.Subset.antisymm (fun x hx => ⟨hx.1,?_⟩) (inter_subset_inter_right _ interior_subset)
    obtain ⟨u,hu,he⟩ := hf.representative x hx.1
    have hh := (P.active_of_circle he.self_of_nhds).mp hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [he,hu.1.continuousAt.eventually (Ramp.near_active hh)] with y hy ha
    exact (P.active_of_circle hy).mpr ha
  exact he.symm ▸ hs.inter isOpen_interior.measurableSet

lemma measurable_edge (hF : PeriodicLift F a b) (P : Ramp) :
    MeasurableSet (square ∩ {z | P.active (F z)}) := by
  refine measurableSet_Icc.inter (IsOpen.measurableSet ?_)
  exact isOpen_iff_mem_nhds.mpr fun z hz =>
    hF.smooth.continuous.continuousAt.eventually (Ramp.near_active hz)

lemma integral_weight {E : Type*} [MeasureSpace E] {U V : Set E}
    {J W : E → ℝ} {u : E → ℝ}
    (h : WeightBound P L) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hv : V ⊆ U) (hi : ∀ x ∈ U, P.active (u x) → x ∈ V)
    (hj : IntegrableOn J U) (hw : IntegrableOn W U) (hw' : ∀ x ∈ U, 0 ≤ W x)
    (ha : ∀ x ∈ U, P.active (u x) → |J x| ≤ |deriv P.degree (u x)| * W x)
    (hz : ∀ x ∈ U, ¬ P.active (u x) → J x = 0) :
    P.width * |∫ x in U, J x| ≤ L * ∫ x in V, W x := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hv
    (f := J) (fun x hx => hz x hx.1 (mt (hi x hx.1) hx.2))]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs P.width_pos.le).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_mono_on ((hj.mono_set hv).abs.const_mul _)
    ((hw.mono_set hv).const_mul _) hV fun x hx => ?_
  have ht := hw' _ (hv hx)
  by_cases hA : P.active (u x)
  · refine (mul_le_mul_of_nonneg_left (ha _ (hv hx) hA) P.width_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _) ht
  rw [hz _ (hv hx) hA,abs_zero,mul_zero]
  exact mul_nonneg (weight_nonneg h) ht

lemma bulk_weight {W : E3 → ℝ} {V : Set E3} (h : WeightBound P L)
    (hs : IsCompact S) (ha : Active S P f D) (hf : SmoothPhase S f D)
    (hw : IntegrableOn W S) (hw' : ∀ x ∈ S, 0 ≤ W x)
    (hb : ∀ x ∈ S, P.active (f x) → ∀ u, Representative D x u → bulkCost C u x ≤ W x)
    (hV : MeasurableSet V) (hv : V ⊆ S) (hi : ∀ x ∈ S, P.active (f x) → x ∈ V) :
    P.width * |∫ x in S, integrand C P f D x| ≤ L * ∫ x in V, W x := by
  refine integral_weight h hs.measurableSet hV hv hi
    (integrand_integrable C ha hf hs) hw hw' ?_ (fun _ hx => integrand_off C ha hf hx)
  intro x hx hA
  obtain ⟨u,hu,he⟩ := hf.representative _ hx
  rw [integrand_point C ha hf hx hu he (ha _ hx hA),abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ Blowdown.density (g x) * √(C.gradientSq u x) by
      unfold Blowdown.density
      positivity)]
  exact mul_le_mul_of_nonneg_left (hb _ hx hA _ hu) (abs_nonneg _)

lemma frame_weight {Q : Plane → Surface.Basis2} {B : Plane → ℝ} {V : Set Plane}
    (h : WeightBound P L) (hF : PeriodicLift F a b) (hY : ContDiff ℝ 1 Y)
    (hQ : ∀ z, P.active (F z) → ContDiffAt ℝ 1 Q z)
    (hb : IntegrableOn B square) (hb' : ∀ z ∈ square, 0 ≤ B z)
    (he : ∀ z ∈ square, P.active (F z) →
      |P.line F (fun z v => angular C Y Q z v) z| ≤ |deriv P.degree (F z)| * B z)
    (hV : MeasurableSet V) (hv : V ⊆ square) (hi : ∀ z ∈ square, P.active (F z) → z ∈ V) :
    P.width * |P.flux F C Y Q| ≤ L * ∫ z in V, B z :=
  integral_weight h measurableSet_Icc hV hv hi
    ((angular_controlled C hY hQ).integrable hF) hb hb' he
    (fun _ _ hz => (P.line_off hF.smooth.continuous _ hz).self_of_nhds)

lemma RegularTrace.line_weight (T : RegularTrace S f D Y k F a b P)
    {B : Plane → ℝ} {V : Set Plane}
    (h : WeightBound P L) (hN : BandFrame P F N (lineField Y D k))
    (hB : BoundaryBound C Y k D B)
    (hb : IntegrableOn B square) (hb' : ∀ z ∈ square, 0 ≤ B z)
    (hV : MeasurableSet V) (hv : V ⊆ square) (hi : ∀ z ∈ square, P.active (F z) → z ∈ V) :
    P.width * |P.flux F C Y (aligned g Y N (lineField Y D k))| ≤ L * ∫ z in V, B z := by
  have hy := T.boundary.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  exact frame_weight C h T.lift hy (fun _ hz => hN.aligned_smooth C hy hz)
    hb hb' (fun _ hx hz => T.line_bound C hB hN hx hz) hV hv hi

def frameCost (g : E3 → Bil3) (Y : Plane → E3) (R H : ℝ) (G : Plane → ℝ) (z : Plane) :=
  H * G z * areaElement g Y z / R^2

lemma frameCost_nonneg (g : E3 → Bil3) (Y : Plane → E3) (R : ℝ)
    (hH : 0 ≤ H) (hG : ∀ z, 0 ≤ G z) (z : Plane) :
    0 ≤ frameCost g Y R H G z :=
  div_nonneg (mul_nonneg (mul_nonneg hH (hG z)) (sqrt_nonneg _)) (sq_nonneg _)

lemma RegularTrace.reference_weight (T : RegularTrace S f D Y k F a b P)
    (h : WeightBound P L) (hR : 0 < R) (hH : 0 ≤ H)
    (hd : ∀ x ∈ S, ∀ u, g x u u = 1 → R * |D x u| ≤ H)
    (hg : TangentBound C Y R G) (hi : IntegrableOn (frameCost g Y R H G) square)
    (hG : ∀ z, 0 ≤ G z) :
    P.width * |P.flux F C Y (referenceAxis g Y k)| ≤
      L * ∫ z in square, frameCost g Y R H G z := by
  have hy := T.boundary.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  exact frame_weight C h T.lift hy
    (fun _ hz => (T.boundary.direction_frame F P).aligned_smooth C hy hz)
    hi (fun z _ => frameCost_nonneg g Y R hH hG z)
    (fun _ _ hz => T.reference_line C hd hR hg hz) measurableSet_Icc (Subset.refl _) (fun _ hz _ => hz)

theorem RegularTrace.rim_weight (T : RegularTrace S f D Y k F a b P)
    {B : Plane → ℝ} (hZ : Reference Y (inward Y k) Z)
    (h : WeightBound P L) (hR : 0 < R) (hH : 0 ≤ H)
    (hd : ∀ x ∈ S, ∀ u, g x u u = 1 → R * |D x u| ≤ H)
    (hB : BoundaryBound C Y k D B)
    (hb : IntegrableOn B square) (hb' : ∀ z ∈ square, 0 ≤ B z)
    (hg : TangentBound C Y R G) (hi : IntegrableOn (frameCost g Y R H G) square)
    (hG : ∀ z, 0 ≤ G z) :
    P.width * |metricRim C P F Y (phaseNormal D ∘ Y) (inward Y k) Z| ≤
      2*L * ((∫ z in square, B z) + ∫ z in square, frameCost g Y R H G z) := by
  have hs (N) (hn : BandFrame P F N (lineField Y D k)) :=
    T.line_weight (V:=square) C h hn hB hb hb' measurableSet_Icc (Subset.refl square) (fun _ hz _ => hz)
  have h₁ := hs _ T.outer
  have h₂ := hs _ T.inner
  have h₃ := T.reference_weight C h hR hH hd hg hi hG
  rw [T.physical_rim C hZ]
  unfold innerAxis outerAxis
  refine (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) P.width_pos.le).trans ?_
  have h₀ : 0 ≤ L * ∫ z in square, frameCost g Y R H G z :=
    (mul_nonneg P.width_pos.le (abs_nonneg _)).trans h₃
  linarith only [h₁,h₂,h₃,h₀]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
