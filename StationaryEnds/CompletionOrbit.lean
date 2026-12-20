module

public import StationaryEnds.CompletionNormal

/-!
# Analytic orbit completions supply the eikonal data

The punctured Ricci equation here is the actual sigma-model equation with
potentials Z = √Ω (φ_M, φ_J), χ = √(1/4 + |Z|²). Multiplication by Ω and explicit
differentiation clear the square roots, and every surviving term vanishes to
order two. Thus the analytic quotient and low jets needed for Lemma 6 follow
from the completion and the orbit equation.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Unrestricted Matrix

noncomputable section

variable {Ω M J : Point → ℝ} {g : Point → Mat} {x : Point}

def chiSq (Ω M J : Point → ℝ) (x : Point) : ℝ :=
  1 / 4 + Ω x * (M x ^ 2 + J x ^ 2)

/-- The physical Hansen potentials on the hyperboloid in signature (2,1). -/
def potentials (Ω M J : Point → ℝ) (x : Point) : Point :=
  ![√(Ω x) * M x, √(Ω x) * J x, √(chiSq Ω M J x)]

/-- The completion, in a chart with orthonormal frame, satisfying the orbit Ricci equation. -/
structure Completion (Ω M J : Point → ℝ) (g : Point → Mat) : Prop extends Chart Ω g where
  mass : AnalyticAt ℝ M 0
  current : AnalyticAt ℝ J 0
  orbit : ∀ᶠ x in 𝓝[≠] (0 : Point), ∀ i j,
    ricci (confMetric (factor Ω) g) (confInv (factor Ω) (inverse g)) i j x =
      stressT minkowski21L (potentials Ω M J) i j x

def weightedD (Ω f : Point → ℝ) (i : Fin 3) (x : Point) : ℝ :=
  Ω x * pd i f x + 1 / 2 * f x * pd i Ω x

def chiTerm (Ω M J : Point → ℝ) (i j : Fin 3) (x : Point) : ℝ :=
  pd i (chiSq Ω M J) x * pd j (chiSq Ω M J) x / (4 * chiSq Ω M J x)

def weightedStress (Ω M J : Point → ℝ) (i j : Fin 3) (x : Point) : ℝ :=
  2 * (weightedD Ω M i x * weightedD Ω M j x +
       weightedD Ω J i x * weightedD Ω J j x - Ω x * chiTerm Ω M J i j x)

theorem chi_an (hΩ : AnalyticAt ℝ Ω x) (hM : AnalyticAt ℝ M x) (hJ : AnalyticAt ℝ J x) :
    AnalyticAt ℝ (chiSq Ω M J) x :=
  analyticAt_const.add (hΩ.mul ((hM.pow 2).add (hJ.pow 2)))

theorem chi_pos (hp : 0 < Ω x) : 0 < chiSq Ω M J x := by
  unfold chiSq
  positivity

theorem potentials_diff (hΩ : AnalyticAt ℝ Ω x) (hM : AnalyticAt ℝ M x) (hJ : AnalyticAt ℝ J x)
    (hp : 0 < Ω x) : DifferentiableAt ℝ (potentials Ω M J) x := by
  have hs := hΩ.differentiableAt.sqrt hp.ne'
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hs.fun_mul hM.differentiableAt
  · exact hs.fun_mul hJ.differentiableAt
  · exact (chi_an hΩ hM hJ).differentiableAt.sqrt (chi_pos hp).ne'

private theorem pd_sqrt {f : Point → ℝ} (hf : AnalyticAt ℝ f x) (hp : 0 < f x) (i : Fin 3) :
    pd i (fun y => √(f y)) x = pd i f x / (2 * √(f x)) := by
  rw [pd_of_hasFDerivAt (hf.differentiableAt.hasFDerivAt.sqrt hp.ne')]
  simp only [pd, _root_.smul_apply, smul_eq_mul]
  ring

private theorem sqrt_pd {f : Point → ℝ} (hΩ : AnalyticAt ℝ Ω x) (hf : AnalyticAt ℝ f x)
    (hp : 0 < Ω x) (i : Fin 3) :
    √(Ω x) * pd i (fun y => √(Ω y) * f y) x = weightedD Ω f i x := by
  rw [pd_mul (hΩ.differentiableAt.sqrt hp.ne') hf.differentiableAt, pd_sqrt hΩ hp, weightedD]
  have hn := (Real.sqrt_pos.mpr hp).ne'
  have he := Real.sq_sqrt hp.le
  field_simp
  linear_combination 2 * pd i f x * he

theorem stress_identity (hΩ : AnalyticAt ℝ Ω x) (hM : AnalyticAt ℝ M x)
    (hJ : AnalyticAt ℝ J x) (hp : 0 < Ω x) (i j : Fin 3) :
    weightedStress Ω M J i j x =
      Ω x * stressT minkowski21L (potentials Ω M J) i j x := by
  have hd := potentials_diff hΩ hM hJ hp
  have hz (f : Point → ℝ) (hf : AnalyticAt ℝ f x) :
      weightedD Ω f i x * weightedD Ω f j x =
      Ω x * (pd i (fun y => √(Ω y) * f y) x * pd j (fun y => √(Ω y) * f y) x) := by
    rw [← sqrt_pd hΩ hf hp, ← sqrt_pd hΩ hf hp, mul_mul_mul_comm,
      ← sq, Real.sq_sqrt hp.le]
  have hc : chiTerm Ω M J i j x =
      pd i (fun y => √(chiSq Ω M J y)) x * pd j (fun y => √(chiSq Ω M J y)) x := by
    rw [chiTerm, pd_sqrt (chi_an hΩ hM hJ) (chi_pos hp), pd_sqrt (chi_an hΩ hM hJ) (chi_pos hp),
      div_mul_div_comm, ← sq, mul_pow, Real.sq_sqrt (chi_pos hp).le]
    norm_num
  simp only [weightedStress, hz M hM, hz J hJ, hc, stressT, minkowski21L_apply,
    minkowski21, pd_apply_pi hd, potentials, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  ring!

namespace Completion

theorem weightedD_an {f : Point → ℝ} (D : Completion Ω M J g)
    (hf : AnalyticAt ℝ f 0) (i : Fin 3) : AnalyticAt ℝ (weightedD Ω f i) 0 :=
  (D.an.mul (analyticAt_pd hf i)).add ((analyticAt_const.mul hf).mul (analyticAt_pd D.an i))

theorem chiTerm_an (D : Completion Ω M J g) (i j : Fin 3) :
    AnalyticAt ℝ (chiTerm Ω M J i j) 0 := by
  have ha := chi_an D.an D.mass D.current
  exact ((analyticAt_pd ha i).mul (analyticAt_pd ha j)).div (analyticAt_const.mul ha)
    (by norm_num [chiSq, D.value])

theorem stress_an (D : Completion Ω M J g) (i j : Fin 3) :
    AnalyticAt ℝ (weightedStress Ω M J i j) 0 :=
  analyticAt_const.mul ((((D.weightedD_an D.mass i).mul (D.weightedD_an D.mass j)).add
    ((D.weightedD_an D.current i).mul (D.weightedD_an D.current j))).sub
      (D.an.mul (D.chiTerm_an i j)))

theorem stress_zero (D : Completion Ω M J g) (i j : Fin 3) : weightedStress Ω M J i j 0 = 0 := by
  simp [weightedStress, weightedD, D.grad, D.value]

theorem stress_first (D : Completion Ω M J g) (a i j : Fin 3) :
    pd a (weightedStress Ω M J i j) 0 = 0 := by
  have hm k := (D.weightedD_an D.mass k).differentiableAt
  have hj k := (D.weightedD_an D.current k).differentiableAt
  have hc := (D.chiTerm_an i j).differentiableAt
  have hm' := (hm i).fun_mul (hm j)
  have hj' := (hj i).fun_mul (hj j)
  have hc' := D.an.differentiableAt.fun_mul hc
  unfold weightedStress
  rw [pd_const_mul ((hm'.fun_add hj').fun_sub hc'), pd_sub (hm'.fun_add hj') hc',
    pd_add hm' hj', pd_mul (hm i) (hm j), pd_mul (hj i) (hj j),
    pd_mul D.an.differentiableAt hc]
  simp [weightedD, D.grad, D.value]

theorem source (D : Completion Ω M J g) : Source Ω g (weightedStress Ω M J) where
  toChart := D.toChart
  analytic := D.stress_an
  zero := D.stress_zero
  first := D.stress_first
  eqn := by
    filter_upwards [D.pos, D.orbit, D.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      D.mass.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      D.current.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hp hr hΩ hm hj
    intro i j
    rw [hr, stress_identity hΩ hm hj hp]
    simp only [stressT, minkowski21L_apply, minkowski21]
    ring

/-- Lemma 6, the eikonal PDE with prescribed origin on any analytic orbit completion
written in coordinates orthonormal at the origin. No extension of the quotient, vanishing
of cubic terms, or existence of Taylor lifts is assumed. -/
theorem eikonal_germ (D : Completion Ω M J g) (v : Point) :
    ∃ κ : Point → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
    (∀ y, fderiv ℝ κ 0 y = ∑ a, v a * y a) ∧
    (∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω (inverse g) κ x) ∧
    ∀ w : Point → ℝ, AnalyticAt ℝ w 0 → w 0 = 0 →
      (∀ y, fderiv ℝ w 0 y = ∑ a, v a * y a) →
      (∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω (inverse g) w x) → w =ᶠ[𝓝 0] κ :=
  D.source.normal_data.eikonal_germ D.pos v

end Completion

end

end StationaryEnds.Eikonal
