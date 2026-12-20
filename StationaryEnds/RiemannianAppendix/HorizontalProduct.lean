module

public import StationaryEnds.RiemannianAppendix.HorizontalPaths

/-!
# Product and trace rules for horizontal derivatives

All rules are local on the full frame space. Each extra derivative
is justified using the finite differentiability supplied by smoothness
at the chosen frame.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f h : Field} {z : State} {i j k : Index}

theorem nearby_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt one_ne_zero

theorem L_add (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z) :
    L C (fun y => f y + h y) z = L C f z + L C h z := by
  rw [L,L,L,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : H C i (fun y => f y + h y) =ᶠ[𝓝 z] fun y => H C i f y + H C i h y := by
    filter_upwards [nearby_one hf,nearby_one hh] with y hu hv
    change fderiv ℝ (f+h) y (horizontal C i y) = _
    rw [fderiv_add hu hv,add_apply]
    rfl
  exact (H_local C i he).trans (H_add C i (smooth_H C i hf) (smooth_H C i hh))

theorem L_sum {ι : Type} [Fintype ι] {f : ι → Field}
    (hf : ∀ k, ContDiffAt ℝ ∞ (f k) z) :
    L C (fun y => ∑ k, f k y) z = ∑ k, L C (f k) z := by
  unfold L
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : H C i (fun y => ∑ k, f k y) =ᶠ[𝓝 z] fun y => ∑ k, H C i (f k) y := by
    filter_upwards [eventually_all.mpr fun k => nearby_one (hf k)] with y hy
    have h := HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun k _ => (hy k).hasFDerivAt)
    rw [H,h.fderiv,sum_apply]
    rfl
  exact (H_local C i he).trans (H_sum C i (fun k => smooth_H C i (hf k)))

theorem L_mul (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z) :
    L C (fun y => f y * h y) z = L C f z * h z + f z * L C h z +
      2 * ∑ i, H C i f z * H C i h z := by
  unfold L
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : H C i (fun y => f y * h y) =ᶠ[𝓝 z] fun y => H C i f y * h y + f y * H C i h y := by
    filter_upwards [nearby_one hf,nearby_one hh] with y hu hv
    change fderiv ℝ (f*h) y (horizontal C i y) = _
    rw [fderiv_mul hu hv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,H,H]
    ring
  rw [H_local C i he,H_add C i ((smooth_H C i hf).mul hh) (hf.mul (smooth_H C i hh)),
    H_mul C i (smooth_H C i hf) hh,H_mul C i hf (smooth_H C i hh)]
  ring

theorem L_square (hf : ContDiffAt ℝ ∞ f z) :
    L C (fun y => f y ^ 2) z = 2 * f z * L C f z +
      2 * ∑ i, (H C i f z)^2 := by
  simp only [sq,L_mul C hf hf]
  ring

theorem L_const (c : ℝ) (z : State) : L C (fun _ => c) z = 0 := by
  have he (i : Index) : H C i (fun _ => c) = (fun _ => 0) := funext (H_const C i c)
  simp only [L,he,H_const,Finset.sum_const_zero]

theorem L_scale (c : ℝ) (hf : ContDiffAt ℝ ∞ f z) :
    L C (fun y => c * f y) z = c * L C f z := by
  rw [L_mul C contDiffAt_const hf,L_const]
  simp [H_const]

theorem L_congr (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hh : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ h y)
    (hz : regular g z) (he : ∀ᶠ y in 𝓝 z, regular g y → f y = h y) :
    L C f z = L C h z := by
  unfold L
  refine Finset.sum_congr rfl fun i _ => ?_
  apply H_congr C i (smooth_H C i hf.self_of_nhds) (smooth_H C i hh.self_of_nhds) hz
  filter_upwards [hf,hh,eventually_eventually_nhds.mpr he] with y hu hv he'
  exact fun hy => H_congr C i hu hv hy he'

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
