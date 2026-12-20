module

public import StationaryEnds.RiemannianAppendix.MinimizingJoin

/-!
# Three-piece index inequality from distance minimization

The root and the two affine ramps have independent derivatives on their
closed defining intervals. Only their values need to match at the joins.
Apply the length bound to all three varied paths and differentiate the
sum of the kinetic energies twice. The boundary corrections cancel.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


theorem unit_subarc {d e : ℝ} (h : C.UnitArc a b q u) (hd : a ≤ d) (he : e ≤ b) :
    C.UnitArc d e q u := by
  have hi : Icc d e ⊆ Icc a b := Icc_subset_Icc hd he
  exact ⟨⟨fun x hx => h.tangent x (hi hx),fun x hx => h.motion x (hi hx)⟩,
    fun x hx => h.unit x (hi hx)⟩

variable {v₁ v₂ v₃ w₁ w₂ w₃ : ℝ → E3}
  (h : Physical μ Φ g) (hmin : dist (Φ (q b)) (Φ (q a)) = b-a)
  (hu : C.UnitArc a b q u) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
  (h₁ : IndexForm.Admissible a s v₁ w₁) (h₂ : IndexForm.Admissible s t v₂ w₂)
  (h₃ : IndexForm.Admissible t b v₃ w₃)
  (ha : v₁ a = 0) (hs : v₁ s = v₂ s) (ht : v₂ t = v₃ t) (hb : v₃ b = 0)

include h hmin hu has hst htb h₁ h₂ h₃ ha hs ht hb

theorem three_minimum (r : ℝ) :
    action (kinetic g) a s q u v₁ w₁ 0 + action (kinetic g) s t q u v₂ w₂ 0 +
    action (kinetic g) t b q u v₃ w₃ 0 ≤
    action (kinetic g) a s q u v₁ w₁ r + action (kinetic g) s t q u v₂ w₂ r +
    action (kinetic g) t b q u v₃ w₃ r := by
  have j₁ := unit_subarc hu le_rfl (hst.trans htb)
  have j₂ := unit_subarc hu has htb
  have j₃ := unit_subarc hu (has.trans hst) le_rfl
  have hl := varied_energy h has j₁.admissible h₁ r
  have hm := varied_energy h hst j₂.admissible h₂ r
  have hr := varied_energy h htb j₃.admissible h₃ r
  rw [ha,smul_zero,add_zero,hs] at hl
  rw [ht] at hm
  rw [hb,smul_zero,add_zero] at hr
  have hd := dist_triangle (Φ (q b)) (Φ (q t + r • v₃ t)) (Φ (q a))
  have hd' := dist_triangle (Φ (q t + r • v₃ t)) (Φ (q s + r • v₂ s)) (Φ (q a))
  rw [j₁.kinetic_zero has,j₂.kinetic_zero hst,j₃.kinetic_zero htb]
  linarith

theorem three_index :
    0 ≤ action C.indexDensity a s q u v₁ w₁ 0 + action C.indexDensity s t q u v₂ w₂ 0 +
      action C.indexDensity t b q u v₃ w₃ 0 := by
  have j₁ := unit_subarc hu le_rfl (hst.trans htb)
  have j₂ := unit_subarc hu has htb
  have j₃ := unit_subarc hu (has.trans hst) le_rfl
  have hd := IndexForm.second_nonnegative
    (three_minimum h hmin hu has hst htb h₁ h₂ h₃ ha hs ht hb)
    (fun r => ((j₁.first_deriv h₁ has r).fun_add (j₂.first_deriv h₂ hst r)).fun_add
      (j₃.first_deriv h₃ htb r))
    (((j₁.second_deriv h₁ has 0).fun_add (j₂.second_deriv h₂ hst 0)).fun_add
      (j₃.second_deriv h₃ htb 0))
  have hl := j₁.second_boundary h₁ has
  have hm := j₂.second_boundary h₂ hst
  have hr := j₃.second_boundary h₃ htb
  have hz (x y : E3) : C.correction x y 0 = 0 := by simp [correction]
  rw [ha,hz,hs] at hl
  rw [ht] at hm
  rw [hb,hz] at hr
  linarith

end StationaryEnds.Completeness
