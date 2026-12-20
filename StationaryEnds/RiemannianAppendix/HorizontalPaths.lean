module

public import StationaryEnds.RiemannianAppendix.HorizontalFrame

/-!
# A horizontal maximum principle

Local integral curves of the horizontal vector fields preserve the
orthonormality constraint. This justifies differentiating identities
known only for orthonormal frames, and testing smooth functions on the
full frame space at constrained maxima.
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

theorem horizontal_curve (hz : regular g z) (i : Index) :
    ∃ α : ℝ → State, α 0 = z ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt α (horizontal C i (α t)) t ∧ regular g (α t) := by
  have h : ContDiffAt ℝ 1 (horizontal C i) z :=
    (smooth_horizontal C i).contDiffAt.of_le (by simp)
  obtain ⟨α,ha,ε,hε,hd⟩ :=
    h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let I := Ioo (0-ε) (0+ε)
  have hi : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hf (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun r => (α r).1) (column i (α t)) t :=
    (ContinuousLinearMap.fst ℝ E3 Frame).hasFDerivAt.comp_hasDerivAt _ (hd t ht)
  have hs (t : ℝ) (ht : t ∈ I) (u : E3) : HasDerivAt (fun r => (α r).2 u)
      (-(C.Γ (α t).1 (column i (α t)) ((α t).2 u))) t :=
    ((ContinuousLinearMap.apply ℝ E3 u).comp (ContinuousLinearMap.snd ℝ E3 Frame))
      |>.hasFDerivAt.comp_hasDerivAt _ (hd t ht)
  refine ⟨α,ha,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht
  refine ⟨hd t ht,ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_⟩
  let p := fun r => g (α r).1 ((α r).2 u) ((α r).2 v)
  have hp (r : ℝ) (hr : r ∈ I) : HasDerivAt p 0 r := by
    simpa only [neg_add_cancel,map_zero,zero_apply,add_zero] using
      C.product_rule (hf r hr) (hs r hr u) (hs r hr v)
  have he : p t = p 0 :=
    (convex_Ioo _ _).is_const_of_fderivWithin_eq_zero (𝕜:=ℝ)
      (fun r hr => (hp r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by rw [fderivWithin_of_isOpen isOpen_Ioo hr,(hp r hr).hasFDerivAt.fderiv]; simp)
      ht hi
  apply he.trans
  unfold p
  rw [ha]
  exact frame_pairing hz u v

theorem H_congr (i : Index) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : State → F} (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z)
    (hz : regular g z) (he : ∀ᶠ y in 𝓝 z, regular g y → f y = h y) :
    H C i f z = H C i h z := by
  obtain ⟨α,ha,hd⟩ := horizontal_curve C hz i
  have hd₀ := hd.self_of_nhds.1
  have ht := hd₀.continuousAt.tendsto
  rw [ha] at ht hd₀
  have hf' : DifferentiableAt ℝ f (α 0) := by rw [ha]; exact hf.differentiableAt (by simp)
  have hh' : DifferentiableAt ℝ h (α 0) := by rw [ha]; exact hh.differentiableAt (by simp)
  have e : f ∘ α =ᶠ[𝓝 0] h ∘ α := by
    filter_upwards [ht.eventually he,hd] with t ht' hα using ht' hα.2
  have hc := (hf'.hasFDerivAt.comp_hasDerivAt 0 hd₀).unique
    ((hh'.hasFDerivAt.comp_hasDerivAt 0 hd₀).congr_of_eventuallyEq e)
  rw [ha] at hc
  exact hc

theorem H_nonpos (i : Index) (hf : ContDiffAt ℝ ∞ f z) (hz : regular g z)
    (hm : ∀ᶠ y in 𝓝 z, regular g y → f y ≤ f z) :
    H C i (H C i f) z ≤ 0 := by
  obtain ⟨α,ha,hd⟩ := horizontal_curve C hz i
  have hd₀ := hd.self_of_nhds.1
  have ht := hd₀.continuousAt.tendsto
  rw [ha] at ht hd₀
  have hm' : IsLocalMax (f ∘ α) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f (α t) ≤ f (α 0)
    rw [ha]
    filter_upwards [ht.eventually hm,hd] with t ht' hα using ht' hα.2
  apply Completion.second_deriv_nonpos (g:=H C i f ∘ α) hm'
  · filter_upwards [ht.eventually ((hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually
      (by simp)),hd] with t ht' hα
    exact (ht'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hα.1
  · have hh : DifferentiableAt ℝ (H C i f) (α 0) := by
      rw [ha]
      exact (smooth_H C i hf).differentiableAt (by simp)
    have hp := hh.hasFDerivAt.comp_hasDerivAt 0 hd₀
    rw [ha] at hp
    exact hp

theorem L_nonpos (hf : ContDiffAt ℝ ∞ f z) (hz : regular g z)
    (hm : ∀ᶠ y in 𝓝 z, regular g y → f y ≤ f z) : L C f z ≤ 0 :=
  Finset.sum_nonpos fun i _ => H_nonpos C i hf hz hm

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
