module

public import StationaryEnds.RiemannianAppendix.PrelimitDisks
public import StationaryEnds.RiemannianAppendix.CurvatureInjectivity
public import StationaryEnds.RiemannianAppendix.PointedCompactness

/-!
# Uniform normal disks on the noncollapsed annular component

Use curvature estimates on a larger coordinate collar and injectivity
from the volume test. A smaller common scale puts the images inside the
uniformly approximated physical neighborhoods.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection Cut Cut.Kernel

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}
    {r₀ a R : ℝ} {C : MetricConnection g} {J : C.CurvatureTower} {x : X}

namespace NormalDisk

theorem metric_eq (A : C.Exponential Φ x) (ha : 0 < a) (hR : 0 < R) :
    scaledPullback g R (chart A a R) = a^2 • Cut.chartMetric A a R := by
  funext y
  simp only [scaledPullback,Cut.chartMetric,Pi.smul_apply,smul_smul]
  rw [show a^2 * ((a*R)^2)⁻¹ = (R^2)⁻¹ by field_simp]

theorem disk (A : C.Exponential Φ x) (ha : 0 < a) (hR : 0 < R) {b : ℝ}
    (hsize : 48*a ≤ b)
    (hi : InjOn A.F (closedBall (0:E3) (b*R)))
    (he : ∀ y ∈ diskCollar, ‖Cut.chartMetric A a R y - flatMetric‖ ≤ 1/2) :
    DiskBound g R a (chart A a R) := by
  refine ⟨?_,fun _ _ => (chart_smooth A a R).contDiffAt,?_⟩
  · have hs (u : E3) (hu : u ∈ diskCollar) : (a*R) • u ∈ closedBall (0:E3) (b*R) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      have ht : ‖u‖ ≤ 48 := by simpa [diskCollar] using hu
      linarith [mul_le_mul_of_nonneg_left ht (mul_pos ha hR).le,
        mul_le_mul_of_nonneg_right hsize hR.le]
    intro u hu v hv h
    exact smul_right_injective E3 (mul_pos ha hR).ne' (hi (hs u hu) (hs v hv) h)
  · intro y hy v
    have h := abs_le.mp (quad_estimate (he y hy) v)
    rw [metric_eq A ha hR,Pi.smul_apply,smul_apply,smul_apply,smul_eq_mul]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 (sq_nonneg a),
      mul_le_mul_of_nonneg_left h.2 (sq_nonneg a),sq_nonneg (a*‖v‖)]

theorem centers (P : PointedGH Φ o S p) (ha : 0 < a) :
    ∃ (m : ℕ) (z : Fin m → P.Z),
      (∀ i, P.s (z i) ∈ diskBand) ∧
      ∀ y, P.s y ∈ diskBand → ∃ i, dist y (z i) < a := by
  classical
  have hc : IsCompact (P.s ⁻¹' diskBand) := (isClosed_Icc.preimage P.continuous).isCompact
  obtain ⟨B,hB,hf,hcover⟩ := hc.finite_cover_balls ha
  let _ : Fintype B := hf.fintype
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B,fun i => (e.symm i : P.Z),fun i => hB (e.symm i).property,?_⟩
  intro y hy
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (hcover hy)
  exact ⟨e ⟨x,hx⟩,by simpa using mem_ball.mp hd⟩

theorem disk_subset_interior : diskBand ⊆ interiorBand := by
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

variable [MeasurableSpace X] [ProperSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]

theorem charts (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hd : J.Decay Φ o r₀) (hS : Tendsto S atTop atTop) (ht : P.Thick μ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/1000 ∧ ∃ D : ℕ → ℝ,
      (∀ᶠ n in atTop, ∀ z, P.s z ∈ diskBand → ∀ A : C.Exponential Φ (P.l n z),
        DiskBound g (S n) a (chart A a (S n)) ∧
        ∀ j : ℕ, ∀ y ∈ unitDisk,
          ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (chart A a (S n))) y‖ ≤ D j) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z, P.s z ∈ diskBand →
        ∀ A : C.Exponential Φ (P.l n z), ∀ y ∈ unitDisk,
        ∃ u, dist (Φ (chart A a (S n) y)) (P.l n u) / S n < ε) := by
  obtain ⟨δ,ν,hδ,hδ',hν,hcover,hvol⟩ := ht
  have hσ : (0:ℝ) < 1/25 := by norm_num
  obtain ⟨r,c,hr,_,hc,hc',hi⟩ := hd.injectivity h ha hσ hν
  obtain ⟨s,hs,_,D,_,hh⟩ := hd.charts h (B:=48) (η:=1/2) (by norm_num) hσ (by norm_num)
  let b := min δ r
  have hb : 0 < b := lt_min hδ hr
  have hb' : b ≤ δ := min_le_left _ _
  let a := min s (c*b/48)
  have hp : 0 < a := by unfold a; positivity
  have hs' : 48*a ≤ c*b := by linarith [show a ≤ c*b/48 from min_le_right _ _]
  have hl : 48*a ≤ δ := hs'.trans ((mul_le_of_le_one_left hb.le hc').trans hb')
  refine ⟨a,hp,by linarith,fun j => a^2*D j,?_,?_⟩
  · filter_upwards [P.buffer,hvol,hS.eventually (eventually_gt_atTop 0),hS.eventually hi,
      hS.eventually hh] with n hn hv hR hi' hh' z hz A
    have hu := disk_subset_interior hz
    have hdist := (le_div_iff₀ hR).mp (hn z hu).1
    have hj := hh' a hp (min_le_left _ _) _ hdist A
    have hinj := hi' b hb (min_le_right _ _) _ hdist (hv z hu _ hb hb') A
    refine ⟨disk A hp hR hs' hinj (fun y hy => (hj y hy).1.value),?_⟩
    intro j y hy
    have he := (((hj y (disk_subset hy)).2 j).smul (a^2)).bound j le_rfl
    rw [metric_eq A hp hR]
    rwa [abs_of_nonneg (sq_nonneg a)] at he
  · intro ε hε
    filter_upwards [hcover _ hε,hS.eventually (eventually_gt_atTop 0)]
      with n hn hR z hz A y hy
    have hm : Φ (chart A a (S n) y) ∈ ball (P.l n z) (δ*S n) := by
      have hy' : ‖y‖ ≤ 8 := by simpa [unitDisk] using hy
      apply mem_ball.mpr
      linarith [chart_distance A h hp hR y,mul_le_mul_of_nonneg_right hl hR.le,
        mul_le_mul_of_nonneg_left hy' (mul_pos hp hR).le,mul_pos hp hR]
    obtain ⟨u,hu⟩ := hn z (disk_subset_interior hz) _ hm
    exact ⟨u,(div_lt_iff₀ hR).mpr hu⟩

theorem prelimit (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hd : J.Decay Φ o r₀) (hS : Tendsto S atTop atTop) (ht : P.Thick μ) :
    Nonempty (Prelimit P g) := by
  obtain ⟨a,hp,hl,D,hc,hb⟩ := charts h ha hd hS ht
  obtain ⟨m,z,hz,hcov⟩ := centers P hp
  let A (n : ℕ) (i : Fin m) : C.Exponential Φ (P.l n (z i)) :=
    Classical.choice (Exponential.nonempty h C _)
  let F (n : ℕ) (i : Fin m) := chart (A n i) a (S n)
  refine ⟨⟨a,hp,hl,m,z,hz,hcov,F,Eventually.of_forall fun _ _ => chart_zero _ _ _,
    hc.mono (fun _ hn i => (hn _ (hz i) (A _ i)).1),?_,?_⟩⟩
  · intro j
    exact ⟨D j,hc.mono fun _ hn i => (hn _ (hz i) (A _ i)).2 j⟩
  · exact fun ε hε => (hb ε hε).mono fun _ hn i => hn _ (hz i) (A _ i)

end NormalDisk

end StationaryEnds.RiemannianAppendix.Blowdown
