module

public import StationaryEnds.RiemannianAppendix.CalibrationFormula

/-!
# A real determination on each lifted disk

Parallel branches of the time-one geodesic increment can differ by
integer periods. Vary the center continuously and compare with its
value over the middle of the same disk.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

open Kernel

variable {ψ : E3 → E3} {z : E3} {c : ℝ}
  (A : Transition P R (4*ε) ψ) (I : Increment P Φ S o δ M f)

/-- The margin includes all endpoint rays in one normal lift, including
the rays with zero kernel weight. -/
structure Fit (A : Transition P R (4*ε) ψ) (Φ : E3 ≃ₜ X) (o p : X) (δ : ℝ) : Prop where
  scale : 0 < R
  center : Φ (ψ 0) = p
  radius : R = dist p o
  smooth : ContDiff ℝ ∞ ψ
  size : ∀ z ∈ Kernel.region, dist (Φ (ψ z)) o ∈ Icc (R/2) (2*R)
  margin : ∀ x ∈ centers, dist (Φ (ψ x)) p + 2*ε*dist (Φ (ψ x)) o < δ*dist p o
  ray : ∀ x ∈ centers, ∀ z ∈ Kernel.region,
    dist (Φ (ψ x)) p + normAt g (ψ x, velocity A x z) < δ*dist p o

def change (x z : E3) := I.w (ψ x,velocity A x z)

def shift (x : E3) := change A I 0 0 - change A I x 0

theorem centers_region : centers ⊆ Kernel.region :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

theorem centers_zero : (0:E3) ∈ centers := mem_ball_self (by norm_num)

theorem region_zero : (0:E3) ∈ Kernel.region := centers_region centers_zero

namespace Fit

variable {A} (H : Fit A Φ o p δ) (hp : p ∈ S)
include H hp

theorem cont : ContinuousOn (Function.uncurry (change A I)) (centers ×ˢ Kernel.region) := by
  have hv := H.smooth.continuous_fderiv (by simp)
  have ht := A.smooth.continuousOn.mono (prod_mono_right (s := centers) region_sub)
  have hq : ContinuousOn (fun z : E3 × E3 => (ψ z.1,velocity A z.1 z.2))
      (centers ×ˢ Kernel.region) :=
    (H.smooth.continuous.comp continuous_fst).continuousOn.prodMk
      ((hv.comp continuous_fst).continuousOn.clm_apply ht)
  exact I.cont.comp hq (fun z hz => ⟨p,hp,H.ray z.1 hz.1 z.2 hz.2⟩)

theorem change_cont (hz : z ∈ Kernel.region) :
    ContinuousOn (fun x => change A I x z) centers :=
  (H.cont I hp).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,hz⟩)

theorem shift_cont : ContinuousOn (shift A I) centers :=
  continuousOn_const.sub (H.change_cont I hp region_zero)

theorem site_cont : ContinuousOn (change A I 0) Kernel.region :=
  (H.cont I hp).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨centers_zero,hz⟩)

theorem total (hx : x ∈ centers) (hz : z ∈ Kernel.region) :
    (change A I x z : Circle) = f (ψ z) - f (ψ x) := by
  rw [change,I.total _ ⟨p,hp,H.ray x hx z hz⟩,velocity,A.lift x hx z hz]

theorem shift_eq (hx : x ∈ centers) :
    (shift A I x : Circle) = f (ψ x) - f (ψ 0) := by
  rw [shift, AddCircle.coe_sub, H.total I hp centers_zero region_zero,
    H.total I hp hx region_zero]
  abel

theorem coherent (hx : x ∈ centers) (hz : z ∈ Kernel.region) :
    shift A I x + change A I x z = change A I 0 z := by
  have hc : PreconnectedSpace centers :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:E3) (5/2)).isPreconnected
  let u := fun t : centers => shift A I t + change A I t z
  have hu : Continuous u := continuousOn_iff_continuous_domRestrict.mp
    ((H.shift_cont I hp).add (H.change_cont I hp hz))
  have he : u = fun _ => change A I 0 z := by
    refine (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hu continuous_const ?_
      ⟨0,centers_zero⟩ (by simp [u,shift])
    · funext t
      change ((shift A I t + change A I t z : ℝ) : Circle) = (change A I 0 z : Circle)
      rw [AddCircle.coe_add,H.shift_eq I hp t.property,H.total I hp t.property hz,
        H.total I hp centers_zero hz]
      abel
  exact congrFun he ⟨x,hx⟩

theorem change_bound (hδ : δ ≤ 1) (hM : 0 < M) (hz : z ∈ Kernel.region) :
    |change A I 0 z| ≤ M*R := by
  have hr := H.ray 0 centers_zero z hz
  refine (I.cost _ ⟨p,hp,hr⟩).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  rw [H.center,dist_self,zero_add,← H.radius] at hr
  exact hr.le.trans (mul_le_of_le_one_left H.scale.le hδ)

omit hp in
theorem range (hz : z ∈ Kernel.region) :
    normalizedRadius Φ o ψ R z ∈ Icc (1/2) 2 :=
  ⟨(le_div_iff₀ H.scale).mpr (by linarith [(H.size z hz).1]),
    (div_le_iff₀ H.scale).mpr (H.size z hz).2⟩

omit hp in
theorem positive (hx : x ∈ centers) : 0 < dist (Φ (ψ x)) o :=
  (half_pos H.scale).trans_le (H.size _ (centers_region hx)).1

omit hp in
theorem radius_continuous : Continuous (normalizedRadius Φ o ψ R) :=
  ((Φ.continuous.comp H.smooth.continuous).dist continuous_const).div_const _

end Fit

theorem division {c : ℝ} (hc : 0 < c) (k : ℕ) (D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u v : E3 → ℝ), JetAt k D (fun x => u x * v x) 0 →
      JetAt k D v 0 → c ≤ v 0 → JetAt k B u 0 := by
  let K := Icc (-D) D ×ˢ Icc c D
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hb (z : ℝ × ℝ) (hz : z ∈ K) :
      ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => u.1/u.2) z :=
    contDiffAt_fst.div contDiffAt_snd (hc.trans_le hz.2.1).ne'
  obtain ⟨B,hB,h⟩ := JetAt.compose_compact (E := E3) hk hb k (le_max_left 1 D)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro u v hu hv he
  have h₁ : |u 0*v 0| ≤ D := hu.value
  have h₂ : |v 0| ≤ D := hv.value
  refine ((h _ _ ((hu.pair hv).mono le_rfl (le_max_right _ _))
    ⟨abs_le.mp h₁,he,(le_abs_self _).trans h₂⟩).mono le_rfl (le_max_right _ _)).congr ?_
  filter_upwards [hv.smooth.continuousAt.eventually
    (lt_mem_nhds (hc.trans_le he))] with x hx
  exact (mul_div_cancel_right₀ _ hx.ne').symm

def localMean (he : 0 < ε) (x : E3) :=
  (shift A I x + mean he P Φ o I.w (ψ x)) / (M*R)

theorem uniform_local (he : 0 < ε) (hε : ε ≤ 1/4) (hc : 0 < c) (k : ℕ) (D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X]
      {μ : Measure X} {Φ : E3 ≃ₜ X} {S : Set X} {o p : X}
      {g : E3 → Bil3} {C : MetricConnection g} {P : Endpoint C} {R δ M : ℝ}
      {f : E3 → Circle} {ψ : E3 → E3}
      {A : Transition P R (4*ε) ψ} (I : Increment P Φ S o δ M f),
      Physical μ Φ g → A.Control k c D → Fit A Φ o p δ →
      p ∈ S → δ ≤ 1 → 0 < M → JetAt k B (localMean A I he) 0 := by
  obtain ⟨N,hN,hj⟩ := kernel_jets he hc k D 1
  obtain ⟨B,hB,hb⟩ := division (lower_pos he) k N
  refine ⟨B,hB,?_⟩
  intro X _ _ μ Φ S o p g C P R δ M f ψ A I h hA H hp hδ hM
  have hr := H.scale
  refine hb _ (fun x => mass he P Φ o (ψ x) / R^3) ?_ ?_ ?_
  · let b (z : E3) := (normalizedRadius Φ o ψ R z,change A I 0 z/(M*R))
    have hh : ContinuousOn b Kernel.region :=
      H.radius_continuous.continuousOn.prodMk ((H.site_cont I hp).div_const _)
    refine hj hA hh (fun z hz => ⟨H.range hz,abs_le.mp ?_⟩) ?_
    · rw [abs_div,abs_of_pos (mul_pos hM hr)]
      exact (div_le_one (mul_pos hM hr)).mpr (H.change_bound I hp hδ hM hz)
    intro x hx
    exact mean_formula he A h hε I hp hr hx (H.positive hx)
      (H.size _ (centers_region hx)).2 (fun z hz => (H.size z hz).1)
      (H.margin x hx) _ _ (change A I 0) (fun z hz => H.coherent I hp hx hz)
  · exact hj hA (H.radius_continuous.continuousOn.prodMk
      (continuousOn_const (c := (1:ℝ)))) (fun z hz => ⟨H.range hz,by norm_num⟩)
      (fun x hx => mass_formula he A h hε hr hx (H.positive hx)
        (H.size _ (centers_region hx)).2 (fun z hz => (H.size z hz).1))
  · rw [le_div_iff₀ (pow_pos hr 3)]
    have hl := mass_lower he h hε P (H.positive centers_zero)
    rwa [H.center,← H.radius] at hl
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
