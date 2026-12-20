module

public import StationaryEnds.RiemannianAppendix.SpinPhysicalBudget

/-!
# Physical angular budgets and normalized piece mass
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection Spin

theorem Spin.volume_term_nonneg {V R : ℝ} (hV : 0 ≤ V) (hR : 0 < R) (g : E3 → Bil3) (x : E3) :
    0 ≤ V * density (g x) / R^3 :=
  div_nonneg (mul_nonneg hV (sqrt_nonneg _)) (pow_nonneg hR.le _)

theorem Spin.area_term_nonneg {E : ℝ} (hE : 0 ≤ E) (R : ℝ) (g : E3 → Bil3) (Y : Plane → E3)
    (z : Plane) : 0 ≤ E * areaElement g Y z / R^2 :=
  div_nonneg (mul_nonneg hE (sqrt_nonneg _)) (sq_nonneg _)

namespace Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

theorem volume_integrable (V : ℝ) :
    IntegrableOn (fun x => V * density (g x) / (decade n J.k)^3) (Φ ⁻¹' J.S) := by
  have hc := density_continuous.comp C.smooth.continuous
  exact ((continuous_const.mul hc).div_const _).continuousOn.integrableOn_compact
    (Φ.isCompact_preimage.mpr J.compact)

variable {i : J.Index}

theorem area_density (Y : J.Orient i) (E : ℝ) (z : Plane) :
    E * areaElement g Y.A.u z / (decade n J.k)^2 =
      (E * (decade n (J.level i) / decade n J.k)^2) * Y.A.element g z := by
  change E * areaElement g Y.A.u z / (decade n J.k)^2 =
    _ * (areaElement g Y.A.u z / (decade n (J.level i))^2)
  have hR := decade_pos n (J.level i)
  field_simp

theorem area_integrable (Y : J.Orient i) (E : ℝ) :
    IntegrableOn (fun z => E * areaElement g Y.A.u z / (decade n J.k)^2) square := by
  simp_rw [J.area_density Y]
  exact ((Y.A.regular C).integrableOn_Icc).const_mul _

theorem frame_density (Y : J.Orient i) (H : ℝ) (G' : Plane → ℝ) (z : Plane) :
    H * G' z * areaElement g Y.A.u z / (decade n J.k)^2 =
      (H * (decade n (J.level i) / decade n J.k)^2) * (G' z * Y.A.element g z) := by
  rw [J.area_density Y]
  ring

theorem frame_integrable (Y : J.Orient i) (H : ℝ) {G' : Plane → ℝ}
    (hi : IntegrableOn (fun z => G' z * Y.A.element g z) square) :
    IntegrableOn (fun z => H * G' z * areaElement g Y.A.u z / (decade n J.k)^2) square := by
  simp_rw [J.frame_density Y H G']
  exact hi.const_mul _

theorem area_ratio_le (i : J.Index) :
    (decade n (J.level i) / decade n J.k)^2 ≤ 100 := by
  have hR := decade_pos n J.k
  have hd := decade_pos n (J.level i)
  have ht := (div_le_iff₀ hR).mpr (J.scale_bound i).2
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans (by norm_num)

variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

theorem volume_budget_eq (V : ℝ) :
    (∫ x in Φ ⁻¹' J.S, V * density (g x) / (decade n J.k)^3) =
      V * (J.block Q U H Y W).G.μ.real univ := by
  have he := J.volume_eq Q U H Y W univ
  dsimp only at he
  rw [preimage_univ,univ_inter] at he
  have hv := h.vol _ (Φ.isCompact_preimage.mpr J.compact)
  rw [image_preimage_eq _ Φ.surjective] at hv
  rw [integral_div,integral_const_mul,he,hv,mul_div_assoc]

theorem area_budget_le {E : ℝ} (hE : 0 ≤ E) (j : Fin J.count) :
    (∫ z in square, E * areaElement g (Y (J.enumerate j)).A.u z / (decade n J.k)^2) ≤
      100 * E * ((J.block Q U H Y W).G.parameter j).area := by
  simp_rw [J.area_density (Y (J.enumerate j))]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; gcongr; exact J.area_ratio_le _)
    (TorusParameter.area_nonneg ((J.block Q U H Y W).G.parameter j))

theorem frame_budget_le {H' M : ℝ} (hH : 0 ≤ H') (hM : 0 ≤ M)
    (j : Fin J.count) {G' : Plane → ℝ}
    (hG : (∫ z in square, G' z * (Y (J.enumerate j)).A.element g z) ≤
        M * ∫ z in square, (Y (J.enumerate j)).A.element g z) :
    (∫ z in square, H' * G' z * areaElement g (Y (J.enumerate j)).A.u z / (decade n J.k)^2) ≤
      100 * H' * M * ((J.block Q U H Y W).G.parameter j).area := by
  simp_rw [J.frame_density (Y (J.enumerate j)) H' G']
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hG (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (TorusParameter.area_nonneg ((J.block Q U H Y W).G.parameter j))
  exact mul_le_mul_of_nonneg_right
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (J.area_ratio_le _) hH) hM

theorem budget_mass {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E) :
    (∫ x in Φ ⁻¹' J.S, V * density (g x) / (decade n J.k)^3) +
      (∑ j : Fin J.count, ∫ z in square,
        E * areaElement g (Y (J.enumerate j)).A.u z / (decade n J.k)^2) ≤
      (V + 100 * E) * (J.block Q U H Y W).G.mass := by
  rw [J.volume_budget_eq Q U H Y W,add_mul]
  have hm : (J.block Q U H Y W).G.μ.real univ ≤ (J.block Q U H Y W).G.mass :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => TorusParameter.area_nonneg _)
  refine add_le_add (mul_le_mul_of_nonneg_left hm hV)
    ((Finset.sum_le_sum fun j _ => J.area_budget_le Q U H Y W hE j).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left measureReal_nonneg) (by positivity)

theorem frame_mass {H' M : ℝ} (hH : 0 ≤ H') (hM : 0 ≤ M)
    {G' : Fin J.count → Plane → ℝ}
    (hG : ∀ j, (∫ z in square, G' j z * (Y (J.enumerate j)).A.element g z) ≤
        M * ∫ z in square, (Y (J.enumerate j)).A.element g z) :
    (∑ j : Fin J.count, ∫ z in square,
      H' * G' j z * areaElement g (Y (J.enumerate j)).A.u z / (decade n J.k)^2) ≤
      100 * H' * M * (J.block Q U H Y W).G.mass := by
  refine (Finset.sum_le_sum fun j _ => J.frame_budget_le Q U H Y W hH hM j (hG j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left measureReal_nonneg) (by positivity)

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
