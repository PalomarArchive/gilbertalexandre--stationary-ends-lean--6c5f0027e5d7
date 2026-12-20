module

public import StationaryEnds.RiemannianAppendix.LocalInverse

/-!
# Straightening the level of a scalar function in a controlled exponential chart
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

/-- A regular level normalized by one transverse vector. -/
structure Phase (k : ℕ) (D : ℝ) where
  f : E3 → ℝ
  v : E3
  zero : f 0 = 0
  jets : ∀ x ∈ closedBall (0:E3) 1, JetAt k D f x
  unit : fderiv ℝ f 0 v = 1
  bound : ‖v‖ ≤ D

namespace Phase

variable (P : Phase k D)
abbrev L := fderiv ℝ P.f 0

def T (x : E3) := (P.L x - P.f x) • P.v

def proj (x : E3) := x - P.L x • P.v

lemma L_norm (hk : 2 ≤ k) : ‖P.L‖ ≤ D :=
  ((P.jets 0 (mem_closedBall_self zero_le_one)).mono (show 1 ≤ k by omega) le_rfl).deriv.value

lemma f_bound (hk : 2 ≤ k) {x : E3} (hx : x ∈ closedBall (0:E3) 1) :
    |P.f x| ≤ D * ‖x‖ := by
  have h := (convex_closedBall (0:E3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (P.jets z hz).smooth.differentiableAt (by simp))
    (fun z hz => ((P.jets z hz).mono (show 1 ≤ k by omega) le_rfl).deriv.value)
    (mem_closedBall_self zero_le_one) hx
  simpa only [P.zero,sub_zero,Real.norm_eq_abs] using h

lemma first : fderiv ℝ P.T 0 = 0 := by
  have h := (P.jets 0 (mem_closedBall_self zero_le_one)).smooth.differentiableAt (by simp)
  have he := ((P.L.hasFDerivAt).sub h.hasFDerivAt).smul_const P.v
  rw [show fderiv ℝ P.T 0 = _ from he.fderiv]
  ext
  simp [L]

lemma T_zero : P.T 0 = 0 := by simp [T,P.zero]

theorem remainder_bound (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P : Phase k D, Remainder P.T k B := by
  obtain ⟨A,hA,ha⟩ := JetAt.compact (isCompact_closedBall (0:E3) 1)
    (f := id) (fun _ _ => contDiffAt_id) k
  let M := max A D
  have hm : 1 ≤ M := hD.trans (le_max_right _ _)
  let b : ((E3 →L[ℝ] ℝ) × E3 × E3 × ℝ) → E3 :=
    fun w => (w.1 w.2.2.1 - w.2.2.2) • w.2.1
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  obtain ⟨B,_,hc⟩ := JetAt.compose_compact (E := E3) (isCompact_closedBall 0 M)
    (b := b) (fun _ _ => hb.contDiffAt) k hm
  refine ⟨max B 1,le_max_right _ _,fun P => ⟨P.T_zero,P.first,fun x hx => ?_⟩⟩
  have hj := ((JetAt.constant k x P.L).mono le_rfl ((P.L_norm hk).trans
    (le_max_right A D))).pair (((JetAt.constant k x P.v).mono le_rfl
      (P.bound.trans (le_max_right A D))).pair
    (((ha x hx).mono le_rfl (le_max_left A D)).pair
      ((P.jets x hx).mono le_rfl (le_max_right A D))))
  exact (hc _ x hj (by rw [mem_closedBall,dist_zero_right]; exact hj.value)).mono
    le_rfl (le_max_left _ _)

theorem inverse (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ r ∈ Ioc (0:ℝ) (1/2), ∃ B : ℝ, 1 ≤ B ∧
      ∀ P : Phase k D, Nonempty (LocalInverse P.T r k B) := by
  obtain ⟨A,hA,ha⟩ := remainder_bound hk hD
  obtain ⟨r,hr,B,hB,hb⟩ := uniform_inverse hk hA
  exact ⟨r,hr,B,hB,fun P => hb P.T (ha P)⟩

end Phase

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
