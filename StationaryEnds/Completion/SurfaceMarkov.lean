module

public import StationaryEnds.Completion.SurfaceBasis

/-!
# A Markov transition acting on continuous densities

A bounded nonnegative kernel normalized by columns preserves the integral.
Its transpose acts on test functions and preserves constants.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X]

/-- A Markov kernel acting on densities by columns. -/
structure Transition (σ : Measure X) where
  k : X → X → ℝ
  measurable : Measurable (Function.uncurry k)
  nonneg : ∀ x y, 0 ≤ k x y
  bound : ∃ A > (0:ℝ), ∀ x y, k x y ≤ A
  minor : ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∀ x y, dist x y < r → c ≤ k x y
  normalized : ∀ y, (∫ x, k x y ∂σ) = 1
  forward : ∀ f : C(X,ℝ), Continuous (fun x => ∫ y, k x y * f y ∂σ)
  adjoint : ∀ f : C(X,ℝ), Continuous (fun y => ∫ x, k x y * f x ∂σ)

namespace Transition

variable {σ : Measure X} (T : Transition σ)

def run (f : C(X,ℝ)) : C(X,ℝ) := ⟨_,T.forward f⟩

def adj (f : C(X,ℝ)) : C(X,ℝ) := ⟨_,T.adjoint f⟩

theorem run_apply (f : C(X,ℝ)) (x : X) :
    T.run f x = ∫ y, T.k x y * f y ∂σ := rfl

theorem adj_apply (f : C(X,ℝ)) (y : X) :
    T.adj f y = ∫ x, T.k x y * f x ∂σ := rfl

theorem run_nonneg {f : C(X,ℝ)} (hf : 0 ≤ f) : 0 ≤ T.run f :=
  fun x => integral_nonneg fun y => mul_nonneg (T.nonneg x y) (hf y)

theorem adj_nonneg {f : C(X,ℝ)} (hf : 0 ≤ f) : 0 ≤ T.adj f :=
  fun y => integral_nonneg fun x => mul_nonneg (T.nonneg x y) (hf x)

theorem adj_one : T.adj 1 = 1 := by
  ext y
  simp [adj_apply,T.normalized]

variable [BorelSpace X] [CompactSpace X] [IsFiniteMeasure σ]

theorem row (x : X) (f : C(X,ℝ)) : Integrable (fun y => T.k x y * f y) σ := by
  obtain ⟨A,hA,h⟩ := T.bound
  apply (integrable_const (A*‖f‖)).mono'
  · exact ((T.measurable.comp (f := fun y => (x,y)) (by fun_prop)).mul
      f.continuous.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (T.nonneg x y)]
      exact mul_le_mul (h x y) (f.norm_coe_le_norm y) (norm_nonneg _) hA.le

theorem col (y : X) (f : C(X,ℝ)) : Integrable (fun x => T.k x y * f x) σ := by
  obtain ⟨A,hA,h⟩ := T.bound
  apply (integrable_const (A*‖f‖)).mono'
  · exact ((T.measurable.comp (f := fun x => (x,y)) (by fun_prop)).mul
      f.continuous.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (T.nonneg x y)]
      exact mul_le_mul (h x y) (f.norm_coe_le_norm x) (norm_nonneg _) hA.le

theorem duality (f g : C(X,ℝ)) :
    (∫ x, T.run f x * g x ∂σ) = ∫ y, T.adj g y * f y ∂σ := by
  obtain ⟨A,hA,h⟩ := T.bound
  have hi : Integrable (Function.uncurry
      (fun x y => T.k x y * f y * g x)) (σ.prod σ) := by
    apply (integrable_const (A*‖f‖*‖g‖)).mono'
    · exact ((T.measurable.mul (f.continuous.measurable.comp measurable_snd)).mul
        (g.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    · refine ae_of_all _ fun ⟨x,y⟩ => ?_
      dsimp only [Function.uncurry]
      rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (T.nonneg x y)]
      exact mul_le_mul (mul_le_mul (h x y) (f.norm_coe_le_norm y) (norm_nonneg _) hA.le)
        (g.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
  simp only [run_apply,adj_apply,← integral_mul_const]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _))

theorem balance (f : C(X,ℝ)) : (∫ x, T.run f x ∂σ) = ∫ x, f x ∂σ := by
  simpa [T.adj_one] using T.duality f 1

theorem run_add (f g : C(X,ℝ)) : T.run (f+g) = T.run f + T.run g := by
  ext x
  simp only [run_apply,ContinuousMap.add_apply,mul_add]
  exact integral_add (T.row x f) (T.row x g)

theorem run_sub (f g : C(X,ℝ)) : T.run (f-g) = T.run f - T.run g := by
  ext x
  simp only [run_apply,ContinuousMap.sub_apply,mul_sub]
  exact integral_sub (T.row x f) (T.row x g)

def total (σ : Measure X) (f : C(X,ℝ)) := ∫ x, |f x| ∂σ

omit [BorelSpace X] [CompactSpace X] [IsFiniteMeasure σ] in
theorem total_nonneg (σ : Measure X) (f : C(X,ℝ)) : 0 ≤ total σ f :=
  integral_nonneg fun _ => abs_nonneg _

theorem run_bound {A : ℝ} (hA : 0 < A) (ha : ∀ x y, T.k x y ≤ A) (f : C(X,ℝ)) :
    ‖T.run f‖ ≤ A * total σ f := by
  apply ((T.run f).norm_le (mul_nonneg hA.le (total_nonneg σ f))).mpr
  intro x
  rw [run_apply,total,← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((f.continuous.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul A)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (T.nonneg x y)]
    exact mul_le_mul_of_nonneg_right (ha x y) (abs_nonneg _)

theorem continuous_run : Continuous T.run := by
  obtain ⟨A,hA,ha⟩ := T.bound
  have h : LipschitzWith (A*σ.real univ).toNNReal T.run := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm,dist_eq_norm,← T.run_sub,Real.coe_toNNReal _ (by positivity)]
    refine (T.run_bound hA ha _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    let h := f-g
    have hi := h.continuous.abs.integrable_of_hasCompactSupport
      (μ := σ) (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hi (integrable_const ‖h‖) (fun x =>
      (show |h x| ≤ ‖h‖ from h.norm_coe_le_norm x))).trans ?_
    rw [integral_const,smul_eq_mul]
  exact h.continuous

omit [BorelSpace X] [CompactSpace X] [IsFiniteMeasure σ] in
theorem iter_nonneg {f : C(X,ℝ)} (hf : 0 ≤ f) (n : ℕ) : 0 ≤ T.run^[n] f := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact T.run_nonneg ih

theorem iter_sub (f g : C(X,ℝ)) (n : ℕ) :
    T.run^[n] (f-g) = T.run^[n] f - T.run^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,T.run_sub]

theorem iter_balance (f : C(X,ℝ)) (n : ℕ) :
    (∫ x, T.run^[n] f x ∂σ) = ∫ x, f x ∂σ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',T.balance]; exact ih

theorem iter_duality (f g : C(X,ℝ)) (n : ℕ) :
    (∫ x, T.run^[n] f x * g x ∂σ) = ∫ x, T.adj^[n] g x * f x ∂σ := by
  induction n generalizing g with
  | zero => exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  | succ n ih =>
    rw [Function.iterate_succ_apply',T.duality]
    simp_rw [mul_comm (T.adj g _)]
    rw [ih,Function.iterate_succ_apply]

end Transition

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
