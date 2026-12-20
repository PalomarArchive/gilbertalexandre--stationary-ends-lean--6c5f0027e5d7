module

public import StationaryEnds.RiemannianAppendix.CalibrationGeodesic
public import StationaryEnds.RiemannianAppendix.GeodesicComparison

/-!
# A minimizing-segment upper gradient

A pointwise bound on the differential gives the integral estimate along
each unit-speed minimizing geodesic. On the outer half of a minimizing
ray the change in the function is bounded by the ray length times the
rescaled integral of the upper gradient.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.SegmentPoincare

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x y z : X} {r t : ℝ}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {f G : X → ℝ}
  {v : E3}


def UpperGradient (C : MetricConnection g) (Φ : E3 ≃ₜ X) (x : X) (r : ℝ)
    (f G : X → ℝ) : Prop :=
  ∀ {a b : ℝ} {q u : ℝ → E3}, a ≤ b → C.UnitArc a b q u →
    MapsTo (Φ ∘ q) (Icc a b) (ball x (3*r)) → dist (Φ (q a)) (Φ (q b)) = b-a →
    |f (Φ (q a)) - f (Φ (q b))| ≤ ∫ t in a..b, G (Φ (q t))

theorem upperGradient_of_deriv (C : MetricConnection g)
    (hG : ContinuousOn G (ball x (4*r)))
    (hd : ∀ z, Φ z ∈ ball x (3*r) → DifferentiableAt ℝ (f ∘ Φ) z ∧
      ∀ v, |fderiv ℝ (f ∘ Φ) z v| ≤ G (Φ z) * √(g z v v)) :
    UpperGradient C Φ x r f G := by
  intro a b q u hab hu hm _
  have hq (s : ℝ) (hs : s ∈ Icc a b) := hu.tangent _ hs
  have hh (s : ℝ) (hs : s ∈ Icc a b) :=
    (hd (q s) (hm hs)).1.hasFDerivAt.comp_hasDerivAt s (hq s hs)
  have hf : ContinuousOn ((f ∘ Φ) ∘ q) (Icc a b) :=
    fun _ hs => (hh _ hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn (Φ ∘ q) (Icc a b) :=
    Φ.continuous.comp_continuousOn fun _ hs => (hq _ hs).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (G ∘ Φ ∘ q) volume a b := by
    refine (hG.comp hc ?_).intervalIntegrable_of_Icc hab
    intro s hs
    rw [mem_ball]
    linarith [mem_ball.mp (hm hs),dist_nonneg (x := (Φ ∘ q) s) (y := x)]
  rw [abs_sub_comm,← Real.norm_eq_abs]
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hf
    (fun _ hs => (hh _ (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun s hs => ?_) hi
  have hs' := Ioo_subset_Icc_self hs
  have h₁ := (hd (q s) (hm hs')).2 (u s)
  rw [hu.unit _ hs',Real.sqrt_one,mul_one] at h₁
  rw [(hh s hs').deriv,Real.norm_eq_abs]
  exact h₁

lemma norm_lt (F : RadialMap y) (hy : y ∈ ball x r)
    (hv : v ∈ F.short) (hz : F.exp v ∈ ball x r) : ‖v‖ < 2*r := by
  have hd : dist (F.exp v) y = ‖v‖ := hv
  linarith [dist_triangle (F.exp v) x y,mem_ball.mp hz,mem_ball'.mp hy]

lemma scaled_inside (F : RadialMap y) (hy : y ∈ ball x r)
    (hv : v ∈ F.short) (hz : F.exp v ∈ ball x r) (ht : t ∈ Icc (0:ℝ) 1) :
    F.exp (t • v) ∈ ball x (3*r) := by
  rw [mem_ball]
  have hh := F.bound (t • v)
  rw [norm_smul,Real.norm_of_nonneg ht.1] at hh
  linarith [dist_triangle (F.exp (t • v)) y x,mem_ball.mp hy,norm_lt F hy hv hz,
    mul_le_of_le_one_left (norm_nonneg v) ht.2]

def Mid (y z w : X) := dist w y = dist z y / 2 ∧ dist z w = dist z y / 2

lemma half_mid (F : RadialMap y) (hv : v ∈ F.short) : Mid y (F.exp v) (F.exp ((1/2:ℝ) • v)) := by
  have hd : dist (F.exp v) y = ‖v‖ := hv
  have hh := F.partial_eq hv (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have he : dist (F.exp ((1/2:ℝ) • v)) y = ‖(1/2:ℝ) • v‖ := hh.1
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at he
  exact ⟨by linarith,by linarith [hh.2]⟩

lemma half_smul (hn : 0 < ‖v‖) :
    (‖v‖/2) • ‖v‖⁻¹ • v = (1/2:ℝ) • v := by
  rw [smul_smul,show ‖v‖/2 * ‖v‖⁻¹ = 1/2 by field_simp]

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) (A : C.Exponential Φ y)
  (ha : A.Reaches)

lemma radial_upper (hy : y ∈ ball x r) (hu : UpperGradient C Φ x r f G)
    (hv : v ∈ (A.radialMap h ha).short) (hz : (A.radialMap h ha).exp v ∈ ball x r)
    (hn : 0 < ‖v‖) :
    |f ((A.radialMap h ha).exp v) - f ((A.radialMap h ha).exp ((1/2:ℝ) • v))| ≤
      ‖v‖ * ∫ t in (1/2:ℝ)..1, G ((A.radialMap h ha).exp (t • v)) := by
  let F := A.radialMap h ha
  let u := ‖v‖⁻¹ • v
  have h₀ : 0 < r := (dist_nonneg.trans_lt (mem_ball.mp hy))
  obtain ⟨h₁,h₂⟩ := RadialMap.unit_vector hn
  have hlen : dist (F.exp v) y = ‖v‖ := hv
  have hdist : dist (Φ (A.ray u (‖v‖/2))) (Φ (A.ray u ‖v‖)) = ‖v‖ - ‖v‖/2 := by
    rw [Exponential.ray,Exponential.ray,show ‖v‖ • u = v from h₂,
      show (‖v‖/2) • u = (1/2:ℝ) • v from half_smul hn,dist_comm]
    change dist (F.exp v) (F.exp ((1/2:ℝ) • v)) = _
    linarith [(half_mid F hv).2]
  have hm : MapsTo (Φ ∘ A.ray u) (Icc (‖v‖/2) ‖v‖) (ball x (3*r)) := by
    intro s hs
    have h₃ : 0 ≤ s := (half_pos hn).le.trans hs.1
    have hd := F.bound (s • u)
    rw [norm_smul,Real.norm_of_nonneg h₃,show ‖u‖ = 1 from h₁,mul_one] at hd
    change dist (F.exp (s • u)) x < 3*r
    linarith [mem_ball.mp hy,dist_triangle (F.exp (s • u)) y x,hs.2,norm_lt F hy hv hz]
  have hl := hu (half_le_self hn.le) (A.unit_arc h₁ _ _) hm hdist
  have he := intervalIntegral.smul_integral_comp_mul_right
    (fun s => G (Φ (A.ray u s))) (a := (1/2:ℝ)) (b := 1) ‖v‖
  rw [smul_eq_mul,one_mul,show (1/2:ℝ)*‖v‖ = ‖v‖/2 by ring] at he
  rw [← he,Exponential.ray,Exponential.ray,show ‖v‖ • u = v from h₂,
    show (‖v‖/2) • u = (1/2:ℝ) • v from half_smul hn,abs_sub_comm] at hl
  have he' : (fun s => G (Φ (A.ray u (s*‖v‖)))) = fun t => G (F.exp (t • v)) := by
    funext s
    rw [Exponential.ray,mul_smul,show ‖v‖ • u = v from h₂]
    rfl
  rw [he'] at hl
  exact hl

/-- Any metric midpoint is obtained by normalizing a minimizing
initial vector. The no-corner continuation and uniqueness of the
uncut ray identify that vector with half the original one. -/
lemma midpoint_unique [ProperSpace X] (hl : LengthApprox Φ g)
    (hv : v ∈ (A.radialMap h ha).uncut) (hn : 0 < ‖v‖)
    {w : X} (hm : Mid y ((A.radialMap h ha).exp v) w) :
    w = (A.radialMap h ha).exp ((1/2:ℝ) • v) := by
  let F := A.radialMap h ha
  have hd : dist (F.exp v) y = ‖v‖ := F.uncut_short hv
  obtain ⟨p,hp,hp'⟩ := ha w
  have he : ‖v‖/2 = ‖p‖ := (congrArg (fun r : ℝ => r/2) hd.symm).trans (hm.1.symm.trans hp')
  obtain ⟨hu,hu'⟩ := RadialMap.unit_vector hn
  obtain ⟨ha₁,ha₂⟩ := RadialMap.unit_vector ((half_pos hn).trans_eq he)
  have hmid : Φ (A.ray (‖p‖⁻¹ • p) (‖v‖/2)) = w := by
    rw [Exponential.ray,he,ha₂,hp]
  have hlast : Φ (A.ray (‖p‖⁻¹ • p) ‖v‖) = F.exp v := by
    refine Cut.Calibration.continue_ray h hl ha₁ (half_pos hn) (half_lt_self hn) ?_ ?_
    · rw [hmid,show dist (F.exp v) w = _ from hm.2]
      change dist (F.exp v) y / 2 = ‖v‖ - ‖v‖/2
      linarith
    rw [Exponential.ray,zero_smul,A.base,sub_zero,hd]
  obtain ⟨T,hT,_,hmin⟩ := F.extension hv hn (‖v‖+1) (by linarith)
  have heq := A.unique_ray h ha hu ha₁ ⟨hn,hT⟩ hmin (by
    apply Φ.injective
    rw [hlast,Exponential.ray,hu']
    rfl)
  rw [← heq,Exponential.ray,half_smul hn] at hmid
  exact hmid.symm

end StationaryEnds.RiemannianAppendix.SegmentPoincare
