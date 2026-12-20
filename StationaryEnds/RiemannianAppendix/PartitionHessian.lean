module

public import StationaryEnds.RiemannianAppendix.NormalDerivatives

/-!
# Physical bounds for the partition on every side of a regular cut
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open _root_.StationaryEnds.RiemannianAppendix.Lift
open Kernel
open scoped ContDiff

variable {X : Type*} [MetricSpace X]
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g}
  {a ε δ R D : ℝ} {p o : X} {P : Endpoint C} {k : ℕ}

namespace NetDistances

variable {Y : Type} [MetricSpace Y] {n : ℕ} {U : NetDistances Y n δ}
    {e : Y → X} {M : ℝ}

theorem Extension.center_jet (E : U.Extension C Φ o e R a M) (i : Fin n)
    (y : Y) (A : C.Exponential Φ (e y)) :
    JetAt 2 M (E.f i ∘ Φ ∘ chart A a R) 0 := by
  have h := (E.control i).jets _ (by rw [one_mul]; exact E.exterior y) A 0
    (mem_closedBall_self (by norm_num))
  have hp := Sard.order_pos (Module.finrank ℝ E3)
  exact h.mono (by unfold liftOrder; omega) le_rfl

/-- Bounds independent of the annulus, the number of sheets, and the
choice of distance extensions. -/
theorem ambient_bound (N : ℕ) (δ : ℝ) (hM : 1 ≤ M) (ha : 0 < a) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (Y : Type) [MetricSpace Y] (n : ℕ) (U : NetDistances Y n δ)
      (e : Y → X) {S : Set X} {R : ℝ}, range e = S → 0 < R → n ≤ N →
      U.Extension C Φ o e R a M → (∀ p, Nonempty (C.Exponential Φ p)) →
      U.partition.Ambient C Φ e S R D := by
  obtain ⟨B,hB,h⟩ := JetAt.compose_compact (E := E3) (isCompact_closedBall (0:ℝ) M)
    (b := bump δ) (fun _ _ => (bump_smooth δ).contDiffAt) 2 hM
  let D := 1 + (1 + (N:ℝ)) * B
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have h₀ : B ≤ D := by unfold D; nlinarith [mul_nonneg (Nat.cast_nonneg N) hB]
  let S := Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) (N:ℝ)
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : ∀ p ∈ S, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1 / z.2) p :=
    fun _ hp => contDiffAt_fst.div contDiffAt_snd (zero_lt_one.trans_le hp.2.1).ne'
  obtain ⟨T,hT,hc⟩ := JetAt.compose_compact (E := E3) hs hf 2 hD
  refine ⟨max 1 (derivativeCost a T), le_max_left _ _, ?_⟩
  intro Y _ n U e V R he hR hn E hA
  refine ⟨E.ψ,fun i => ⟨E.ψ_eq i,?_⟩⟩
  intro x hx
  obtain ⟨y,hy⟩ := he.symm.subset (show Φ x ∈ V from hx)
  obtain ⟨A⟩ := hA (e y)
  have hb : A.F 0 = x := Φ.injective (A.base.trans hy)
  have hz : chart A a R 0 = Φ.symm (e y) := by
    apply Φ.injective
    rw [chart_zero,Φ.apply_symm_apply]
  have hw (j : Fin n) : JetAt 2 B (E.weight j ∘ chart A a R) 0 :=
    h _ _ (E.center_jet j y A) (by
      rw [mem_closedBall,dist_zero_right]; exact (E.center_jet j y A).value)
  have ht : JetAt 2 D (E.total ∘ chart A a R) 0 := by
    have hu := jet_sum hw Finset.univ
    simp only [Finset.card_univ,Fintype.card_fin] at hu
    have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
    exact hu.mono le_rfl (by unfold D; nlinarith [mul_le_mul_of_nonneg_right hn' hB])
  have hj : JetAt 2 T (E.ψ i ∘ chart A a R) 0 := by
    apply hc _ _ (((hw i).mono le_rfl h₀).pair ht)
    simp only [Function.comp_apply,hz,E.weight_eq,E.total_eq]
    exact ⟨U.weight_bounds _ _,(U.total_bounds _).1,
      (U.total_bounds _).2.trans (by exact_mod_cast hn)⟩
  have hu := E.ψ_smooth i y
  rw [hy,Φ.symm_apply_apply,← hb] at hu
  rw [← hb]
  refine ⟨hu,fun _ _ hu' hv' => ?_⟩
  obtain ⟨h₁,h₂⟩ := derivative_bounds A ha hR hu hj hu' hv'
  exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩

end NetDistances

end StationaryEnds.RiemannianAppendix.Cut
