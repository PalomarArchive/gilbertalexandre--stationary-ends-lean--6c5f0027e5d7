module

public import StationaryEnds.RiemannianAppendix.BlowdownParallelepiped

/-!
# Two-sided estimates at a single differentiability point

Conjugate by the derivative to compare the image of the reference
slab and a tangent cell. No continuity of the derivative is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

def probe (x : E3) (A : E3 ≃L[ℝ] E3) (u : E3) := ‖split (A.symm (u-x))‖

variable {x u : E3} {A : E3 ≃L[ℝ] E3} {r k : ℝ}

lemma continuous_probe (x : E3) (A : E3 ≃L[ℝ] E3) : Continuous (probe x A) := by
  unfold probe
  fun_prop

lemma mem_cell : u ∈ cell x A r ↔ probe x A u ≤ r := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa only [probe,aff,add_sub_cancel_left,A.symm_apply_apply,slab,mem_preimage,
      mem_closedBall,dist_zero_right] using hv
  intro hu
  refine ⟨A.symm (u-x),?_,?_⟩
  · simpa only [probe,slab,mem_preimage,mem_closedBall,dist_zero_right] using hu
  · rw [aff,A.apply_symm_apply,add_sub_cancel]

lemma cell_center (x : E3) (A : E3 ≃L[ℝ] E3) (hr : 0 ≤ r) : x ∈ cell x A r := by
  rw [mem_cell]
  simpa only [probe,sub_self,map_zero,norm_zero] using hr

private lemma ratios {a b c : ℝ} (hk : 1 < k) (ha : 0 ≤ a)
    (hc : c ≤ 2*a) (h : |b-a| ≤ ((k-1)/(2*k))*c) :
    b ≤ k*a ∧ a ≤ k*b := by
  have hk' : 0 < k := zero_lt_one.trans hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hk.le))
  constructor
  · have hh := (mul_le_mul_of_nonneg_left (le_abs_self (b-a)) hk'.le)
    apply le_of_mul_le_mul_left _ hk'
    nlinarith [mul_nonneg (sq_nonneg (k-1)) ha]
  · nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (b-a)) hk'.le]

lemma tangent_cells {f : E3 → E3} (hf : HasFDerivAt f A.toContinuousLinearMap x)
    (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, probe (f x) A (f y) ≤ k * probe x (.refl ℝ E3) y ∧
      probe x (.refl ℝ E3) y ≤ k * probe (f x) A (f y) := by
  have hd := split.hasFDerivAt.comp x
    (A.symm.hasFDerivAt.comp x (hf.sub_const (f x)))
  have ht := hd.isLittleO.bound (show 0 < (k-1)/(2*k) from
    div_pos (sub_pos.mpr hk) (mul_pos two_pos (zero_lt_one.trans hk)))
  filter_upwards [ht] with y hy
  simp only [Function.comp_apply,sub_self,map_zero,sub_zero,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_apply,A.symm_apply_apply] at hy
  have h₁ : ‖y-x‖ ≤ 2 * ‖split (y-x)‖ :=
    slab_le (norm_nonneg _) (by rw [slab,mem_preimage,mem_closedBall,dist_zero_right])
  exact ratios hk (norm_nonneg _) h₁ ((abs_norm_sub_norm_le _ _).trans hy)

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
