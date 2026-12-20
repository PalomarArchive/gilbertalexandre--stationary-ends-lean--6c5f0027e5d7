module

public import StationaryEnds.RiemannianAppendix.SpinMassEstimate
public import StationaryEnds.RiemannianAppendix.ControlledSurvival

/-!
# Uniform short survival from the angular estimate
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Truncation Spin

private theorem small_mass (m r : ℕ) (D' κ A : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ V : ℝ, 0 ≤ V → V < ε →
      wedgeCost m D' * V < 1 ∧ κ * (A * V) < π^2 * bandWidth m r D' := by
  have h₁ : ∀ᶠ V in 𝓝 (0:ℝ), wedgeCost m D' * V < 1 :=
    (continuous_const.mul continuous_id').continuousAt (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ V in 𝓝 (0:ℝ), κ * (A * V) < π^2 * bandWidth m r D' :=
    (continuous_const.mul (continuous_const.mul continuous_id')).continuousAt
      (gt_mem_nhds (by simp [mul_pos (pow_pos pi_pos _) (bandWidth_pos m r D')]))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  exact ⟨ε,hε,fun V hV hv => h (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hV])⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

variable [NoncompactSpace X] {V : CurvatureTower C}

set_option maxHeartbeats 1000000 in
theorem controlled_survival (hd : V.Decay Φ o r₀) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
    (hg : ExteriorNormals μ o r₀) (σ : Averages X) {κ : ℝ}
    (hκ : 0 < κ) (hp : PhysicalEstimate C κ) :
    ControlledSurvival C h o r₀ σ := by
  obtain ⟨M,hM,hs⟩ := CurvatureTower.section_bound hd
  intro a D L w ha Q hw hw' N
  refine Eventually.of_forall fun K H J₀ hJ c₀ hc => ?_
  have hK := H.pos
  let c := min (c₀/K) (1/(2*K))
  have hpc : 0 < c := by unfold c; positivity
  have hl : K*c ≤ c₀ := by
    rw [mul_comm,← le_div_iff₀ hK]
    exact min_le_left _ _
  have hc' : c < 1/K := by
    refine (min_le_right _ _).trans_lt ?_
    gcongr
    linarith
  obtain ⟨δ,hδ,hscale⟩ := Body.scale hK hpc
  obtain ⟨m,r,B,hB,D',hD,hpart⟩ :=
    uniform_phase_partitions hd h hr hg hw hw' Q ha σ H hδ
  obtain ⟨ε,hε,hsmall⟩ := small_mass m r D' κ (massCost m r B D' M D w L J₀)
  refine ⟨K*c,⟨by positivity,hl⟩,ε,hε,?_⟩
  filter_upwards [hpart,far_decade (eventually_ge_atTop r₀)] with n hn hfar A G J U Y W hY hm
  obtain ⟨l,hl',T,hT,ht,⟨Z⟩⟩ := hn A G J U Y W
  let R := (J.block Q U H Y W).G
  obtain ⟨hwedge,hcost⟩ := hsmall R.mass (size_nonneg R.μ R.parameter) hm
  obtain ⟨γ,hγ,hp'⟩ := J.short_loop Q U H Y W T hκ hp hJ hY hT ht Z
    (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hD) hl' hM hs (hfar J.k) hwedge hcost
  exact (R.carry hK γ hp' hpc hc' (hγ.le.trans hscale)).select

end StationaryEnds.RiemannianAppendix.Cut
