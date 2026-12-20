module

public import StationaryEnds.Completion.ScaledHolder
public import StationaryEnds.Completion.WeightedExpansion

/-!
# Dilation bounds for the completed Einstein–Ernst fields

The normalized scalar pair is O(t) in every fixed Hölder norm.
The metric correction, the inverse correction and the Euler field
are O(t²). The constant is shared across all entries and exponents.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled.Ernst.PuncturedSystem
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Punctured Matrix

variable {R : ℝ} {U : Pair} {G I : MetricField}

def DilationEstimates (V : Pair) (G I : MetricField) : Prop :=
  ∀ j : ℕ, ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ ∈ Icc (0:ℝ) 1,
    (∀ k, cjNorm μ j (closedBall 0 1) (dilateU t V k) ≤ ENNReal.ofReal (C*t)) ∧
    ∀ a b,
      cjNorm μ j (closedBall 0 1) (fun x => dilateG t G x a b - (1:Mat3) a b) ≤
        ENNReal.ofReal (C*t^2) ∧
      cjNorm μ j (closedBall 0 1) (fun x => dilateG t I x a b - (1:Mat3) a b) ≤
        ENNReal.ofReal (C*t^2) ∧
      cjNorm μ j (closedBall 0 1) (fun x => dilateG t (metricEuler G) x a b) ≤
        ENNReal.ofReal (C*t^2)

theorem dilation (h : PuncturedSystem R U G I) {r : ℝ} (hr : 0 < r) {V : Pair}
    (ha : LocalCompletion r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G))) :
    DilationEstimates V (completeMetric G) (completeMetric I) := by
  intro j
  have hu (k : Fin 2) := ha.potentials k _ (mem_ball_self hr)
  have h₀ (k : Fin 2) : Decay (↑(0:ℕ)) (V k) := by
    rw [Nat.cast_zero]
    exact decay_zero (hu k).continuousAt
  obtain ⟨C,hC,hc⟩ := finite_dilation hu h₀ j
  let Q : Fin 3 × Fin 3 × Fin 3 → Scalar := fun q =>
    ![(fun x => completeMetric G x q.2.1 q.2.2 - (1:Mat3) q.2.1 q.2.2),
      (fun x => completeMetric I x q.2.1 q.2.2 - (1:Mat3) q.2.1 q.2.2),
      (fun x => metricEuler (completeMetric G) x q.2.1 q.2.2)] q.1
  have hQ (q) : AnalyticAt ℝ (Q q) 0 := by
    rcases q with ⟨a,b,d⟩
    fin_cases a
    · exact (ha.metric b d _ (mem_ball_self hr)).fun_sub analyticAt_const
    · exact (ha.inverse b d _ (mem_ball_self hr)).fun_sub analyticAt_const
    exact ha.euler b d _ (mem_ball_self hr)
  have hD (q) : Decay (↑(2:ℕ)) (Q q) := by
    rcases q with ⟨a,b,d⟩
    fin_cases a
    · refine (h.Gquad b d).on_punct hr ?_
      intro x hx
      simp [Q,completeMetric_eq G hx]
    · refine (h.Iquad b d).on_punct hr ?_
      intro x hx
      simp [Q,completeMetric_eq I hx]
    refine (h.Zquad b d).on_punct hr ?_
    intro x hx
    simp [Q,completeMetric_euler G hx]
  obtain ⟨D,hD',hd⟩ := finite_dilation hQ hD j
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,self_mem_nhdsWithin] with t hc' hd' ht
  change 0 < t at ht
  intro μ hμ
  have h₁ (q) : cjNorm μ j (closedBall 0 1) (fun x => Q q (t • x)) ≤
      ENNReal.ofReal ((C+D)*t^2) := by
    have he := hd' μ hμ 1 q
    simp only [one_mul,abs_one] at he
    exact he.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (sq_nonneg _)))
  refine ⟨?_,fun a b => ⟨h₁ (0,a,b),h₁ (1,a,b),h₁ (2,a,b)⟩⟩
  intro k
  have he := hc' μ hμ t k
  rw [pow_zero,mul_one,abs_of_pos ht,mul_comm] at he
  exact he.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD'.le) ht.le))

theorem scaled_completion (h : PuncturedSystem R U G I) :
    ∃ r ∈ Ioo (0:ℝ) R, ∃ V : Pair, (∀ k, EqOn (V k) (U k) (punct r)) ∧
      LocalCompletion r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) ∧
      DilationEstimates V (completeMetric G) (completeMetric I) := by
  obtain ⟨r,hr,hrR,V,he,ha,_⟩ := h.analytic_extension
  exact ⟨r,⟨hr,hrR⟩,V,he,ha,h.dilation hr ha⟩

end StationaryEnds.Completion.Coupled.Ernst.PuncturedSystem
