module

public import StationaryEnds.RiemannianAppendix.BlowdownNoncollapse

/-!
# Detecting limiting Jacobians from normal coordinates

It suffices for the radial Jacobians to converge locally in rescaled
measure. The exceptional sets may include cut points and need not be
fixed across scales. Positive mass of a good patch is proved using the
chosen center and exterior comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {p : ℕ → E3} {S : ℕ → ℝ} {o : X} {r₀ : ℝ}

/-- Observation of a radial Jacobian in measure at a fixed limit point.
The factor `l` is the radial part of the three-dimensional Jacobian. -/
def Approximation (μ : Measure X) (o : X) (r₀ : ℝ) (S : ℕ → ℝ) (x : ℕ → X)
    (l b : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ ρ > (0:ℝ), ∀ δ > (0:ℝ), ∃ᶠ n in atTop,
    ∃ (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀) (E : Set X),
      MeasurableSet E ∧ μ E ≤ ENNReal.ofReal (δ * S n^3) ∧
      ∀ y ∈ ball (x n) (ρ * S n) \ (E ∪ C.cut), |l * C.J y l / C.J y 1 - b| < ε

namespace Pointed

def NormalLimit (P : Pointed Φ o g S p) (μ : Measure X) (r₀ : ℝ) : Prop :=
  ∀ y : P.link, ∀ s ∈ band, ∀ t ∈ band, s < t →
    Approximation μ o r₀ S (P.location (t,y)) (s/t)
      ((s/t) * (P.M.D y).J s / (P.M.D y).J t)

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
  {P : Pointed Φ o g S p}

theorem Coherent.observed (h : P.Coherent) (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hS : Tendsto S atTop atTop) (hp : Massive μ S (Φ ∘ p))
    {z : ℝ × P.link} (hz : z ∈ P.cylinder) {l b : ℝ}
    (ha : Approximation μ o r₀ S (P.location z) l b) : Observed μ o r₀ l b := by
  intro ε he
  obtain ⟨ρ,hρ,happrox⟩ := ha ε he
  let d := min ρ (1/100)
  have hd : 0 < d := lt_min hρ (by norm_num)
  have hloc := h.location_bounds hS hz
  have hm := h.massive hn hS hp z hz
  obtain ⟨c,hc,hvol⟩ := hm.transfer hn hS (hloc.mono fun _ hn => hn.1)
    (hS.eventually (eventually_gt_atTop 0) |>.mono fun n hpos =>
      by rw [dist_self]; positivity) hd
  refine ⟨22,by norm_num,c/2,half_pos hc,hS.frequently ?_⟩
  have hlarge := hS.eventually (eventually_gt_atTop (100*r₀))
  refine ((happrox _ (half_pos hc)).and_eventually (hlarge.and (hloc.and hvol))).mono ?_
  rintro n ⟨⟨C,E,hE,hsmall,hj⟩,hl,⟨hlo,hup⟩,hv⟩
  have hs : 0 < S n := by linarith
  let A := ball (P.location z n) (d * S n)
  have hA : MeasurableSet A := measurableSet_ball
  have hrad : d * S n ≤ S n / 100 := by
    have hd' : d ≤ 1/100 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right hd' hs.le]
  refine ⟨C,A \ E,hA.diff hE,?_,?_,?_⟩
  · intro y hy
    have hdist := mem_ball.mp hy.1
    refine ⟨mem_ball.mpr ?_, fun h' => ?_⟩
    · linarith [dist_triangle y (P.location z n) o]
    · linarith [mem_closedBall.mp h',dist_triangle (P.location z n) y o,
        dist_comm y (P.location z n)]
  · have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
    rw [ENNReal.toReal_ofReal (by positivity)] at he'
    have hfin : μ E ≠ ⊤ := (hsmall.trans_lt ENNReal.ofReal_lt_top).ne
    have hb := measureReal_mono (μ := μ) (show A ∩ E ⊆ E from inter_subset_right) hfin
    rw [← sdiff_self_inter,measureReal_sdiff inter_subset_left (hA.inter hE) measure_ball_lt_top.ne]
    change μ.real E ≤ _ at he'
    change c * S n ^ 3 ≤ μ.real A at hv
    linarith
  · intro y hy
    exact hj y ⟨ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le)
      hy.1.1,fun hh => hh.elim hy.1.2 hy.2⟩

theorem NormalLimit.visible (h : P.NormalLimit μ r₀) (hc : P.Coherent)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) (hS : Tendsto S atTop atTop)
    (hp : Massive μ S (Φ ∘ p)) (y : P.link) : (P.M.D y).Visible μ o r₀ := by
  intro s hs t ht hst
  exact hc.observed hn hr hS hp (z := (t,y)) ⟨ht,mem_univ _⟩ (h y s hs t ht hst)

end Pointed

end StationaryEnds.RiemannianAppendix.Blowdown
