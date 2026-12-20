module

public import StationaryEnds.RiemannianAppendix.FrameTensorBound
public import StationaryEnds.RiemannianAppendix.IntrinsicDerivatives

/-!
# Scale-invariant decay of every curvature derivative

The stationary equations are imposed only on a tail. Smoothness on the
filled metric and compactness over bounded balls supply the complementary
bound on the inner part of the requested exterior.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MeasureTheory Completeness Horizontal
open Completion.Coupled.Ernst (StationaryAt chartMetric)

variable {g : E3 → Bil3} {C : MetricConnection g} (J : C.CurvatureTower)
    {v w : E3 → ℝ} {k : ℕ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X}

namespace CurvatureTower

theorem component_bound (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) (ho : ∀ᶠ y in cocompact E3, StationaryAt (chartMetric g) v w y)
    (q : Word (k+3)) (a : Index) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, regular g z →
      dist (Φ z.1) o ^ (k+2) * |componentD J q a z| ≤ c := by
  obtain ⟨M,R,hm,_,hg⟩ := derivative_decay C h ha o ho (k+1)
  obtain ⟨c,hc,hd⟩ := (componentD_polynomial J v w q a).bound (Nat.succ_pos k)
    hm (by omega)
  have hs : Continuous (fun z : State => dist (Φ z.1) o ^ (k+2) * |componentD J q a z|) :=
    (((Φ.continuous.comp continuous_fst).dist continuous_const).pow _).mul
      (smooth_componentD J q a).continuous.abs
  obtain ⟨b,hb⟩ := (compact_frames C (compact_domain Φ (Φ.symm o) R)).exists_bound_of_continuousOn
    hs.continuousOn
  refine ⟨max c b,hc.trans (le_max_left _ _),?_⟩
  intro z hz
  rcases le_total R (dist (Φ z.1) o) with he|he
  · have hh := hd (hg z he hz)
    simp only [boundFactor,envelope,Nat.lt_succ_self,ite_true,mul_one] at hh
    exact hh.trans (le_max_left _ _)
  · have hm' : z ∈ frames g (domain Φ (Φ.symm o) R) :=
      ⟨by simpa [domain] using he,hz⟩
    exact (le_abs_self _).trans ((hb z hm').trans (le_max_right _ _))

theorem uniform_components (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) (ho : ∀ᶠ y in cocompact E3, StationaryAt (chartMetric g) v w y) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, regular g z → ∀ (q : Word (k+3)) (a : Index),
      dist (Φ z.1) o ^ (k+2) * |componentD J q a z| ≤ c := by
  choose c hc hd using J.component_bound (k:=k) h ha o ho
  have hh (q : Word (k+3)) : 0 ≤ ∑ a, c q a := Finset.sum_nonneg fun a _ => hc q a
  refine ⟨1+∑ q, ∑ a, c q a, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun q _ => hh q), ?_⟩
  intro z hz q a
  refine (hd q a z hz).trans ?_
  exact (Finset.single_le_sum (f:=c q) (fun i _ => hc q i) (Finset.mem_univ a)).trans
    ((Finset.single_le_sum (f:=fun t => ∑ i, c t i) (fun t _ => hh t)
      (Finset.mem_univ q)).trans (le_add_of_nonneg_left zero_le_one))

/-- Intrinsic curvature bounds on any positive-distance exterior,
derived from the stationary equations at infinity. -/
theorem stationary_decay (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) {r₀ : ℝ} (hr : 0 ≤ r₀)
    (ho : ∀ᶠ y in cocompact E3, StationaryAt (chartMetric g) v w y) :
    J.Decay Φ o r₀ := by
  intro k
  obtain ⟨c,hc,hd⟩ := J.uniform_components h ha o ho k
  refine ⟨3 * Fintype.card (Word (k+3)) * c, by positivity, ?_⟩
  intro x hx V
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  have he : 0 < dist (Φ x) o ^ (k+2) := pow_pos (hr.trans_lt hx) _
  have hh (q : Word (k+3)) (a : Index) : |componentD J q a (x,W)| ≤ c / dist (Φ x) o ^ (k+2) :=
    (le_div_iff₀' he).mpr (hd (x,W) hw q a)
  rw [mul_div_assoc]
  exact tensor_bound (z:=(x,W)) hw (div_nonneg hc.le he.le) (J.D k x) hh V

end CurvatureTower

end StationaryEnds.RiemannianAppendix.MetricConnection
