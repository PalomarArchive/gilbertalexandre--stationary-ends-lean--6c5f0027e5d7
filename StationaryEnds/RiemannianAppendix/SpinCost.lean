module

public import StationaryEnds.RiemannianAppendix.SpinWeight

/-!
# The controlled annulus estimate

An odd boundary phase requires uniformly positive interior curvature
or boundary bending. The constants are independent of the number of
boundary components, the metric and the phase interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] {sign : ι → ℤ}

lemma sign_odd {k : ℤ} (h : |k| = 1) : ¬ Even k := by
  rintro ⟨z,hz⟩
  rcases le_total 0 k with hk|hk
  · rw [abs_of_nonneg hk] at h
    omega
  rw [abs_of_nonpos hk] at h
  omega

lemma angular_sum {u w L W : ℝ} {v B : ι → ℝ}
    (hs : ∀ i, |sign i| = 1) (hw : 0 < w)
    (h : 2*π ≤ |u + ∑ i, (sign i:ℝ) * v i|)
    (hu : w * |u| ≤ L * W) (hv : ∀ i, w * |v i| ≤ 2 * L * B i) :
    π^2*w ≤ π*L * (W + ∑ i, B i) := by
  have hi : w * |∑ i, (sign i:ℝ) * v i| ≤ 2*L * ∑ i, B i := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : |(sign i:ℝ)| = 1 := by exact_mod_cast hs i
    rw [abs_mul,he,one_mul]
    exact hv i
  have h₀ := mul_le_mul_of_nonneg_left (h.trans (abs_add_le _ _)) hw.le
  have h₁ : 0 ≤ L * W := (mul_nonneg hw.le (abs_nonneg _)).trans hu
  have h₂ : 2*π*w ≤ 2*L*(W + ∑ i, B i) := by linarith
  linarith [mul_le_mul_of_nonneg_left h₂ pi_pos.le]

theorem physical_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ {g : E3 → Bil3} (C : MetricConnection g), PhysicalEstimate C K := by
  obtain ⟨L,hL,h⟩ := Ramp.uniform_bound
  refine ⟨π*L,mul_pos pi_pos (zero_lt_one.trans_le hL),?_⟩
  intro g C ι inst S Y sign k F a b m f D P R H W B G
    hS hc hs hsign hf ha hT ht he hodd hR hH hd hw hb hg hW hB hG hw' hb' hg'
  choose Z hZ using fun i => (hT i).boundary.reference_exists
  have h₀ := hS.metric_degree C hc hs hf ha hT ht
    (sign_odd (hsign m)) he hodd hZ
  have T (i : ι) : RegularTrace S f D (Y i) (k i) (F i) (a i) (b i) P :=
    ⟨hT i,ha,ht i⟩
  refine angular_sum hsign P.width_pos h₀ ?_ ?_
  · exact bulk_weight C (h P) hc ha hf hW hw' hw hc.measurableSet
      (Subset.refl _) (fun _ hx _ => hx)
  exact fun i => (T i).rim_weight C (hZ i) (h P) hR hH hd
    (hb i) (hB i) (hb' i) (hg i) (hG i) (hg' i)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
