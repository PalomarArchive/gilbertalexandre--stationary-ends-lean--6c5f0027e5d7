module

public import StationaryEnds.RiemannianAppendix.UniformScalar
public import StationaryEnds.RiemannianAppendix.PieceDistances
public import StationaryEnds.RiemannianAppendix.AngularSpeed

/-!
# Ambient regularity for a distance partition, including both boundary traces
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open _root_.StationaryEnds.RiemannianAppendix.Lift
open Kernel
open scoped ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g}
  {a ε δ R D : ℝ} {p o : X} {P : Endpoint C} {k : ℕ}

variable {Y : Type} [MetricSpace Y] {n : ℕ}

/-- A smooth ambient extension of every partition function with both
derivatives estimated in the metric of the physical exterior. -/
def NetPartition.Ambient (U : NetPartition Y n δ) (C : MetricConnection g)
    (Φ : E3 ≃ₜ X) (e : Y → X) (S : Set X) (R M : ℝ) : Prop :=
  ∃ ψ : Fin n → E3 → ℝ, ∀ i, (∀ y, U.ψ i y = ψ i (Φ.symm (e y))) ∧
    ∀ x ∈ Φ ⁻¹' S, ContDiffAt ℝ ∞ (ψ i) x ∧
      ∀ u v : E3, g x u u = 1 → g x v v = 1 →
        R * |fderiv ℝ (ψ i) x u| ≤ M ∧ R^2 * |C.hessian (ψ i) x u v| ≤ M

/-- The distance control is required only on the annulus containing the piece. -/
structure NetDistances.Extension (A : NetDistances Y n δ) (C : MetricConnection g)
    (Φ : E3 ≃ₜ X) (o : X) (e : Y → X) (R a M : ℝ) where
  f : Fin n → X → ℝ
  restrict : ∀ i, A.d i = f i ∘ e
  exterior : ∀ y, R ≤ dist (e y) o
  control : ∀ i, ScalarControl C Φ o 1 R a M (f i)

namespace NetDistances.Extension

variable {A : NetDistances Y n δ} {e : Y → X} (E : A.Extension C Φ o e R a D)

def weight (i : Fin n) (x : E3) := bump δ (E.f i (Φ x))

def total (x : E3) := ∑ i, E.weight i x

def ψ (i : Fin n) (x : E3) := E.weight i x / E.total x

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem smooth (i : Fin n) (y : Y) : ContDiffAt ℝ ∞ (E.f i ∘ Φ) (Φ.symm (e y)) :=
  (E.control i).smooth _ (by rw [one_mul]; exact E.exterior _)

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem weight_eq (i : Fin n) (y : Y) : E.weight i (Φ.symm (e y)) = A.weight i y := by
  simp only [weight,NetDistances.weight,E.restrict,Function.comp_apply,Φ.apply_symm_apply]

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem total_eq (y : Y) : E.total (Φ.symm (e y)) = A.total y := by
  simp only [total,NetDistances.total,E.weight_eq]

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem ψ_eq (i : Fin n) (y : Y) : A.partition.ψ i y = E.ψ i (Φ.symm (e y)) := by
  rw [ψ,E.weight_eq,E.total_eq]
  rfl

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem ψ_smooth (i : Fin n) (y : Y) : ContDiffAt ℝ ∞ (E.ψ i) (Φ.symm (e y)) := by
  have hw (j) : ContDiffAt ℝ ∞ (E.weight j) (Φ.symm (e y)) :=
    (bump_smooth δ).contDiffAt.comp _ (E.smooth j y)
  exact (hw i).div (ContDiffAt.sum (fun j _ => hw j))
    (by change E.total _ ≠ 0; rw [E.total_eq]; exact (A.total_pos y).ne')

end NetDistances.Extension

end StationaryEnds.RiemannianAppendix.Cut
