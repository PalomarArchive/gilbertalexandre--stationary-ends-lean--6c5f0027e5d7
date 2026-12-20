module

public import StationaryEnds.RiemannianAppendix.BlowdownLapse

/-!
# Vanishing of scalar curvature in the blowdown

A radial cutoff with small radial Ricci contraction rules out any
positive limit of the rescaled energy. The proof uses compact physical
supports and the measured size of a single normal disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
    {g : E3 → Bil3} {C : MetricConnection g} {v w : E3 → ℝ}
    {S : ℕ → ℝ} {T : ℕ → E3 → E3} {H : E3 → Bil3}

/-- Compactly supported tests in the physical coordinates. -/
structure EnergyTests (μ : Measure X) (Φ : E3 ≃ₜ X) {g : E3 → Bil3}
    (C : MetricConnection g) (S : ℕ → ℝ) where
  K : ℕ → Set E3
  f : ℕ → E3 → ℝ
  mass : ∃ B > (0:ℝ), ∀ᶠ n in atTop, μ.real (Φ '' K n) / S n ^ 3 ≤ B
  test : ∀ᶠ n in atTop, IsCompact (K n) ∧ ContDiff ℝ ∞ (f n) ∧
    0 ≤ f n ∧ tsupport (f n) ⊆ K n
  small : ∀ b > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ K n,
    S n ^ 4 * C.ricci x (C.gradient (f n) x) ≤ b^2

namespace EnergyTests

variable (E : EnergyTests μ Φ C S)

def OnEnd (E : EnergyTests μ Φ C S) (v w : E3 → ℝ) :=
  ∀ᶠ n in atTop, ∀ x ∈ E.K n, ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y

def Covers (E : EnergyTests μ Φ C S) (T : ℕ → E3 → E3) :=
  ∀ᶠ p in around 0, T p.1 p.2 ∈ E.K p.1 ∧ E.f p.1 (T p.1 p.2) = 1

theorem positive_patch (A : Parametrization g S T H)
    (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop)
    (h : E.OnEnd v w) (hc : E.Covers T) (hd : 0 < density (H 0))
    {c : ℝ} (hc' : 0 < c)
    (he : Tendsto (fun p => S p.1 ^ 2 * C.ernstEnergy v w (T p.1 p.2))
      (around 0) (𝓝 c)) :
    ∃ m > (0:ℝ), ∀ᶠ n in atTop, ∃ a > (0:ℝ), ∃ A : Set E3, IsCompact A ∧
      A ⊆ E.K n ∧ m ≤ μ.real (Φ '' A) / S n ^ 3 ∧ ∀ x ∈ A,
        E.f n x = 1 ∧ a/2 ≤ v x ∧ v x ≤ 2*a ∧ c/2 ≤ S n^2 * C.ernstEnergy v w x := by
  let d := density (H 0) / 2
  let B := c + ‖H 0‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hM := A.metric_limit hp.smooth
  let P (n : ℕ) (u : E3) := u ∈ A.K ∧ T n u ∈ E.K n ∧ E.f n (T n u) = 1 ∧
    c/2 ≤ S n^2 * C.ernstEnergy v w (T n u) ∧ S n^2 * C.ernstEnergy v w (T n u) ≤ B ∧
    ‖scaledPullback g (S n) (T n) u‖ ≤ B ∧ d ≤ density (scaledPullback g (S n) (T n) u)
  have hh : ∀ᶠ p in around 0, P p.1 p.2 := by
    have h₁ : c < B := by unfold B; linarith [norm_nonneg (H 0)]
    have h₂ : ‖H 0‖ < B := by unfold B; linarith
    have hm {W : Type} [NormedAddCommGroup W] {F : ℕ × E3 → W} {u : W}
        (hF : Tendsto F (around 0) (𝓝 u)) (hu : ‖u‖ < B) :
        ∀ᶠ p in around 0, ‖F p‖ < B :=
      hF.norm.eventually (gt_mem_nhds hu)
    filter_upwards [tendsto_snd.eventually (show ∀ᶠ u in 𝓝 0, u ∈ A.K from A.center),
      hc,he.eventually (Ioo_mem_nhds (half_lt_self hc') h₁),
      hm (W := Bil3) hM h₂,
      ((density_continuous.tendsto _).comp hM).eventually (lt_mem_nhds (half_lt_self hd))]
      with p hp hz hv hb hd'
    exact ⟨hp,hz.1,hz.2,hv.1.le,hv.2.le,hb.le,hd'.le⟩
  obtain ⟨r,hr,hq⟩ := around_ball (P := P) hh
  let ρ := min r (Real.log 2 / 2 / B)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  let U := closedBall (0:E3) ρ
  have hU : IsCompact U := isCompact_closedBall _ _
  have hu : 0 < volume.real U :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_closedBall_pos volume _ hρ)) hU.measure_lt_top.ne
  refine ⟨volume.real U * d,mul_pos hu (half_pos hd),?_⟩
  filter_upwards [h,hq,A.maps,A.inj,hS.eventually (eventually_gt_atTop (0:ℝ))]
    with n hn hq' hf hi hs
  have hu' (u) (hx : u ∈ U) := hq' u (closedBall_subset_closedBall (min_le_left _ _) hx)
  have hsub : U ⊆ A.K := fun _ hx => (hu' _ hx).1
  have hm (u) (hx : u ∈ U) := hf u (hsub hx)
  have h₀ (u) (hx : u ∈ U) := (hn _ (hu' u hx).2.1).self_of_nhds
  refine ⟨v (T n 0),(h₀ 0 (mem_closedBall_self hρ.le)).lapse,T n '' U,
    hU.image_of_continuousOn (fun _ hx => (hm _ hx).continuousAt.continuousWithinAt),
    image_subset_iff.mpr (fun _ hx => (hu' _ hx).2.1),
    local_noncollapse hp hs hU hm (hi.mono hsub) (fun _ hx => (hu' _ hx).2.2.2.2.2.2),?_⟩
  rintro _ ⟨u,hx,rfl⟩
  have hr' : B * ρ ≤ Real.log 2 / 2 := (le_div_iff₀' hB).mp (min_le_right _ _)
  have hv := compare_lapse C hs hB.le hρ hr'
    (fun _ hy => (hm _ hy).differentiableAt (by simp)) h₀
    (fun _ hy => (hu' _ hy).2.2.2.2.1) (fun _ hy => (hu' _ hy).2.2.2.2.2.1) hx
  exact ⟨(hu' _ hx).2.2.1,hv.1,hv.2,(hu' _ hx).2.2.2.1⟩

theorem zero (A : Parametrization g S T H)
    (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop)
    (h : E.OnEnd v w) (hc : E.Covers T) (hd : 0 < density (H 0))
    {c : ℝ} (he : Tendsto (fun p => S p.1 ^ 2 * C.ernstEnergy v w (T p.1 p.2))
      (around 0) (𝓝 c)) : c = 0 := by
  have : (around 0).NeBot := by unfold around; infer_instance
  have hn : 0 ≤ c := ge_of_tendsto he (Eventually.of_forall fun p =>
    mul_nonneg (sq_nonneg _) (C.ernstEnergy_nonneg _ _ _))
  by_contra hne
  have hpos := hn.lt_of_ne (Ne.symm hne)
  obtain ⟨m,hm,ha⟩ := E.positive_patch A hp hS h hc hd hpos he
  obtain ⟨B,hB,hb⟩ := E.mass
  let b := c*m/(72*B)
  have hb' : 0 < b := by unfold b; positivity
  obtain ⟨n,⟨a,ha',D,hD,hsub,hm',hl⟩,hu,⟨hk,hf,hn',hs⟩,hE,hr,hS'⟩ :=
    (ha.and (hb.and (E.test.and (h.and ((E.small b hb').and
      (hS.eventually (eventually_gt_atTop (0:ℝ)))))))).exists
  have hh := (mul_le_mul_of_nonneg_left hm' (show 0 ≤ c/2/18 by positivity)).trans
    ((scaled_energy C hp ha' hb'.le hS' hf hn' hs hE hr hk hD hsub hl).trans
      (mul_le_mul_of_nonneg_left hu hb'.le))
  unfold b at hh
  field_simp at hh
  linarith

end EnergyTests

end StationaryEnds.RiemannianAppendix.Blowdown
