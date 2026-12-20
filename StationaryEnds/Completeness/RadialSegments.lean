module

public import StationaryEnds.Completeness.LocalReach
public import StationaryEnds.Completeness.TripleVariation

/-!
# Minimizing segments throughout a compact closed ball

Construct the exponential using an auxiliary complete metric agreeing
near the ball. Its unit rays up to the ball radius remain in that ball
for the original distance. They therefore solve the original geodesic
equations for the entire required interval.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}

variable {x : X} {B : Frame} {R S : ℝ}

structure Radial (C : MetricConnection g) (Φ : E3 ≃ₜ X) (x : X) (B : Frame) (R : ℝ) where
  F : E3 → E3
  smooth : ContDiff ℝ ∞ F
  base : Φ (F 0) = x
  initial : fderiv ℝ F 0 = B
  unit : ∀ v : E3, ‖v‖ = 1 → C.UnitArc 0 R
    (fun s => F (s • v)) (fun s => fderiv ℝ F (s • v) v)
  covers : ∀ y ∈ closedBall x R, ∃ v : E3, Φ (F v) = y ∧ ‖v‖ = dist y x

theorem radial_exists [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (hB : OrthonormalAt (g (Φ.symm x)) B)
    (hr : 0 ≤ R) (hk : IsCompact (closedBall x R)) :
    Nonempty (Radial C Φ x B R) := by
  obtain ⟨g',D,hc,hm,he⟩ := auxiliary_metric C (hk.image Φ.symm.continuous)
  have hx : ∀ y ∈ closedBall x R, g' =ᶠ[𝓝 (Φ.symm y)] g :=
    fun y hy => he _ (mem_image_of_mem _ hy)
  have hB' : OrthonormalAt (g' (Φ.symm x)) B := by
    rwa [(hx _ (mem_closedBall_self hr)).self_of_nhds]
  obtain ⟨A,hd⟩ := coercive_exponential D hc Φ x hB'
  have h' := larger_physical h D hm
  refine ⟨A.F,A.smooth,A.base,hd,?_,?_⟩
  · intro v hv
    have hu := A.unit_arc hv 0 R
    have hh (s : ℝ) (hs : s ∈ Icc 0 R) : g' =ᶠ[𝓝 (A.ray v s)] g := by
      have ht := A.length h' (s • v) 0 zero_le_one
      simp only [zero_smul,A.base,sub_zero,one_mul,norm_smul,hv,mul_one,
        Real.norm_of_nonneg hs.1] at ht
      have hi : Φ (A.ray v s) ∈ closedBall x R := mem_closedBall.mpr (ht.trans hs.2)
      simpa only [Φ.symm_apply_apply] using hx _ hi
    refine ⟨⟨hu.tangent,fun s hs => ?_⟩,fun s hs => ?_⟩
    · have he' := hu.motion s hs
      rw [connection_agrees C D (hh s hs)] at he'
      exact he'
    have he' := hu.unit s hs
    rw [(hh s hs).self_of_nhds] at he'
    exact he'
  intro y hy
  exact reaches_to h ha h' hc A (fun z hz =>
    hx _ (closedBall_subset_closedBall (mem_closedBall.mp hy) hz))

lemma arc_distance (h : Physical μ Φ g) (hu : C.UnitArc a b q u) (hab : a ≤ b) :
    dist (Φ (q b)) (Φ (q a)) ≤ b-a := by
  have he : EqOn (fun t => √(g (q t) (u t) (u t))) (fun _ => (1:ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    simp only [hu.unit _ ht,Real.sqrt_one]
  have hd := h.segment_length hab hu.admissible
  rwa [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hd

lemma minimizing_subarc (h : Physical μ Φ g) (hu : C.UnitArc a b q u)
    (hd : dist (Φ (q b)) (Φ (q a)) = b-a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    dist (Φ (q t)) (Φ (q s)) = t-s := by
  have hl := arc_distance h (unit_subarc hu le_rfl (hst.trans htb)) has
  have hr := arc_distance h (unit_subarc hu (has.trans hst) le_rfl) htb
  refine le_antisymm (arc_distance h (unit_subarc hu has htb) hst) ?_
  linarith [dist_triangle (Φ (q b)) (Φ (q t)) (Φ (q a)),
    dist_triangle (Φ (q t)) (Φ (q s)) (Φ (q a))]

namespace Radial

variable (A : Radial C Φ x B R)

omit [MeasurableSpace X] in
theorem agrees (P : Radial C Φ x B S) {v : E3} (hv : ‖v‖ = 1)
    (ht : 0 ≤ t) (hR : t ≤ R) (hS : t ≤ S) :
    A.F (t • v) = P.F (t • v) ∧
      fderiv ℝ A.F (t • v) v = fderiv ℝ P.F (t • v) v := by
  have ha := unit_subarc (A.unit _ hv) le_rfl hR
  have hp := unit_subarc (P.unit _ hv) le_rfl hS
  have hu := ha.toGeodesic.unique hp.toGeodesic
    (by simp only [zero_smul]; exact Φ.injective (A.base.trans P.base.symm))
    (by simp only [zero_smul,A.initial,P.initial])
  exact ⟨hu.1 (right_mem_Icc.mpr ht),hu.2 (right_mem_Icc.mpr ht)⟩

omit [MeasurableSpace X] in
theorem point {y : X} (hr : 0 < R) (hd : dist y x = R) :
    ∃ v : E3, ‖v‖ = 1 ∧ Φ (A.F (R • v)) = y := by
  obtain ⟨u,hu,hh⟩ := A.covers y (mem_closedBall.mpr hd.le)
  rw [hd] at hh
  have hpos : 0 < ‖u‖ := hh.symm ▸ hr
  obtain ⟨hv,he⟩ := RadialMap.unit_vector hpos
  have he' : R • ‖u‖⁻¹ • u = u := by rwa [← hh]
  exact ⟨_,hv,by rwa [he']⟩

end Radial

end StationaryEnds.Completeness
