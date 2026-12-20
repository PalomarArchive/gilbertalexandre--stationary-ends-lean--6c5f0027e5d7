module

public import StationaryEnds.RiemannianAppendix.AccelerationKernel
public import StationaryEnds.RiemannianAppendix.JetCalculus

/-! # The geodesic boundary problem under small rescaled metric perturbations -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection BoundaryEvolution
open scoped ContDiff

abbrev differential (H : E3 → Bil3) : E3 → Grad := fderiv ℝ H

def Near (H : E3 → Bil3) (ε : ℝ) : Prop :=
  ∀ x ∈ closedBall (0:E3) 10, JetAt 2 ε (fun y => H y - flatMetric) x

variable {H : E3 → Bil3} {ε D : ℝ} {k : ℕ}

theorem phase_point {p : Phase} (hp : ‖p‖ ≤ 10) : p.1 ∈ closedBall (0:E3) 10 := by
  rw [mem_closedBall,dist_zero_right]
  rw [Prod.norm_def] at hp
  exact (max_le_iff.mp hp).1

theorem data_placement (he : 0 < ε) (he' : ε ≤ 1/2)
    (h : Near H ε) {p : Phase} (hp : ‖p‖ ≤ 10) : data H ε p ∈ inputs := by
  have hh := h p.1 (phase_point hp)
  have hu : ‖H p.1 - flatMetric‖ ≤ ε := hh.value
  refine ⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩
  · exact (dist_eq_norm (H p.1) flatMetric).le.trans (hu.trans he')
  · have hh' : JetAt 1 ε (differential H) p.1 := hh.deriv_of_sub_const
    have heq : dist (data H ε p).2.1 0 = ‖(data H ε p).2.1‖ := dist_zero_right _
    apply heq.le.trans
    have hb := hh'.smul ε⁻¹
    rw [abs_of_pos (by positivity : 0 < ε⁻¹), inv_mul_cancel₀ he.ne'] at hb
    exact hb.value
  · simpa [data] using hp

theorem data_jet {p : Phase} (hH : JetAt k D H p.1)
    (hQ : JetAt k D (ε⁻¹ • differential H) p.1) (hp : JetAt k D id p) :
    JetAt k D (data H ε) p := by
  let L := ContinuousLinearMap.fst ℝ E3 E3
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _
  have h := JetAt.precomp L hl (z := p) (f := H) hH
  have h' := JetAt.precomp L hl (z := p) (f := ε⁻¹ • differential H) hQ
  exact h.pair (h'.pair hp)

theorem force_bound (k : ℕ) (D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/2 → ∀ H, Near H ε →
      (∀ x ∈ closedBall (0:E3) 10, JetAt k D H x ∧ JetAt k D (ε⁻¹ • differential H) x) →
      ∀ p, JetAt k (ε * M) (force H) p := by
  obtain ⟨B,hB,hb⟩ := data_bound k
  obtain ⟨U,hU,hu⟩ := JetAt.compact (isCompact_closedBall (0:Phase) 10) (f := id)
    (fun _ _ => contDiffAt_id) k
  let Q := max D U
  have hQ : 1 ≤ Q := hU.trans (le_max_right _ _)
  let M := k.factorial * B * Q^k
  refine ⟨max 1 M,le_max_left _ _,fun {ε} he he' H hh h' p => ?_⟩
  by_cases hp : ‖p‖ ≤ 10
  · have hdp : JetAt k Q (data H ε) p := by
      obtain ⟨h₁,h₂⟩ := h' p.1 (phase_point hp)
      have h₃ := hu p (by simpa [mem_closedBall] using hp)
      exact data_jet (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono le_rfl (le_max_left _ _))
        (h₃.mono le_rfl (le_max_right _ _))
    have ha := hb _ (data_placement he he' hh hp)
    have hi := (ha.comp hdp (zero_le_one.trans hB) hQ).smul ε
    rw [← force_factor he H,abs_of_pos he] at hi
    exact hi.mono le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) he.le)
  exact (JetAt.zero_of_vanishing k (force_outside (H := H) (lt_of_not_ge hp))).mono le_rfl
    (mul_nonneg he.le (zero_le_one.trans (le_max_left _ _)))

/-- A single threshold suffices for every order of higher control. -/
def Threshold (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1/2 ∧ ∀ H, Near H ε → ∀ p, JetAt 1 (1/32) (force H) p

theorem threshold : ∃ ε, Threshold ε := by
  obtain ⟨M,hM,hm⟩ := force_bound 1 (1 + ‖flatMetric‖)
  have hM' := zero_lt_one.trans_le hM
  let ε := min (1/2 : ℝ) ((1/32) / M)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/2 := min_le_left _ _
  have hb : ε * M ≤ 1/32 := (le_div_iff₀ hM').mp (min_le_right _ _)
  refine ⟨ε,he,he',fun H h p => (hm he he' H h ?_ p).mono le_rfl hb⟩
  intro x hx
  have hh := h x hx
  have h₁ : JetAt 1 ε (differential H) x := hh.deriv_of_sub_const
  have h₂ := h₁.smul ε⁻¹
  rw [abs_of_pos (by positivity : 0 < ε⁻¹),inv_mul_cancel₀ he.ne'] at h₂
  exact ⟨hh.of_sub_const.mono (by norm_num) (by linarith),
    h₂.mono le_rfl (le_add_of_nonneg_right (norm_nonneg flatMetric))⟩

theorem higher_bounds (he : Threshold ε) (k : ℕ) (D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ H, Near H ε →
      (∀ x ∈ closedBall (0:E3) 10, JetAt (k+1) D H x) →
      ∀ p, JetAt k M (force H) p := by
  obtain ⟨B,_,hb⟩ := force_bound k (max D (|ε⁻¹| * D))
  refine ⟨max 1 (ε * B),le_max_left _ _,fun H h hs p =>
    (hb he.1 he.2.1 H h ?_ p).mono le_rfl (le_max_right _ _)⟩
  intro x hx
  exact ⟨(hs x hx).mono (Nat.le_succ _) (le_max_left _ _),
    ((hs x hx).deriv.smul ε⁻¹).mono le_rfl (le_max_right _ _)⟩

theorem force_smooth (he : Threshold ε) (h : Near H ε) :
    ContDiff ℝ ∞ (force H) := contDiff_iff_contDiffAt.mpr fun p => (he.2.2 H h p).smooth

def imposed (he : Threshold ε) (h : Near H ε) : C(Phase,E3) :=
  ⟨force H,(force_smooth he h).continuous⟩

theorem exists_family (he : Threshold ε) (h : Near H ε) :
    Nonempty (Family (imposed he h)) :=
  family (force_smooth he h) (he.2.2 _ h)

theorem uniform_log (he : Threshold ε) (k : ℕ) (D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H, ∀ h : Near H ε,
      (∀ x ∈ closedBall (0:E3) 10, JetAt (k+1) D H x) →
      ∀ F : Family (imposed he h), ∀ p ∈ closedBall (0:Phase) 4, JetAt k B F.log p := by
  obtain ⟨M,hM,hm⟩ := higher_bounds he k D
  obtain ⟨B,hB,hb⟩ := Family.log_bound (E := E3) k hM
  exact ⟨B,hB,fun H h hh => hb (imposed he h) (hm H h hh)⟩

end StationaryEnds.RiemannianAppendix.Lift
