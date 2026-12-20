module

public import StationaryEnds.RiemannianAppendix.HorizontalProduct
public import StationaryEnds.RiemannianAppendix.CompleteSpray
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
# Maximum principle for functions of a point and orthonormal frame

Compactness of the frame bundle over a compact subset follows from
uniform positivity on the coordinate unit sphere. Horizontal derivatives
at the maximum are taken along exact parallel-frame paths.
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

/-- Restriction of the orthonormal frame bundle to a base set. -/
def frames (g : E3 → Bil3) (S : Set E3) := {z : State | z.1 ∈ S ∧ regular g z}

include C in
theorem closed_regular : IsClosed {z | regular g z} := by
  have he : {z | regular g z} =
      ⋂ u : E3, ⋂ v : E3, {z : State | g z.1 (z.2 u) (z.2 v) = ⟪u,v⟫} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h => frame_pairing h, fun h =>
      ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => h u v⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (((C.smooth.continuous.comp continuous_fst).clm_apply
      (continuous_snd.clm_apply continuous_const)).clm_apply
        (continuous_snd.clm_apply continuous_const)) continuous_const

include C in
theorem compact_frames {S : Set E3} (hs : IsCompact S) : IsCompact (frames g S) := by
  obtain ⟨M,hm,hv⟩ := C.velocity_bound hs
  have he : frames g S = S ×ˢ closedBall (0 : Frame) M ∩ {z | regular g z} := by
    ext z
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ hm
    intro v
    have h' := hv z.1 h.1 (z.2 v)
    rwa [normAt,frame_pairing h.2,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg v)] at h'
  rw [he]
  exact (hs.prod (isCompact_closedBall _ _)).inter_right (closed_regular C)

theorem H_zero (i : Index) (hf : ContDiffAt ℝ ∞ f z) (hz : regular g z)
    (hm : ∀ᶠ y in 𝓝 z, regular g y → f y ≤ f z) :
    H C i f z = 0 := by
  obtain ⟨α,ha,hd⟩ := horizontal_curve C hz i
  have hd₀ := hd.self_of_nhds.1
  have ht := hd₀.continuousAt.tendsto
  rw [ha] at ht hd₀
  have hm' : IsLocalMax (f ∘ α) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f (α t) ≤ f (α 0)
    rw [ha]
    filter_upwards [ht.eventually hm,hd] with t ht' hα using ht' hα.2
  have hp : DifferentiableAt ℝ f (α 0) := by
    rw [ha]
    exact hf.differentiableAt (by simp)
  have hh := hp.hasFDerivAt.comp_hasDerivAt 0 hd₀
  rw [ha] at hh
  exact hm'.hasDerivAt_eq_zero hh

theorem weighted_maximum (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z)
    (hz : regular g z) (hp : 0 < h z)
    (hm : ∀ᶠ y in 𝓝 z, regular g y → (h y)^2 * f y ≤ (h z)^2 * f z) :
    (h z)^2 * L C f z ≤ f z * (6 * (∑ i, (H C i h z)^2) - 2*h z * L C h z) := by
  have hcross (i : Index) :
      H C i (fun y => (h y)^2) z * H C i f z = (-4*f z)*(H C i h z)^2 := by
    have ht := H_zero C i ((hh.pow 2).mul hf) hz hm
    rw [H_mul C i (hh.pow 2) hf,H_square C i hh] at ht
    rw [H_square C i hh]
    apply mul_left_cancel₀ hp.ne'
    linear_combination 2 * H C i h z * ht
  have hl := L_nonpos C ((hh.pow 2).mul hf) hz hm
  rw [L_mul C (hh.pow 2) hf,L_square C hh] at hl
  simp only [hcross,← Finset.mul_sum] at hl
  linarith

def barrier (r : ℝ) (T : E3 → ℝ) (z : State) := r^2 + (-1)*base T z

theorem barrier_maximum (hf : ContDiffAt ℝ ∞ f z) (hz : regular g z)
    (hu : 0 ≤ f z) {r : ℝ} {T : E3 → ℝ} (ht : ContDiffAt ℝ ∞ T z.1)
    (hn : 0 ≤ T z.1) (hp : T z.1 < r^2)
    (hg : C.gradientSq T z.1 ≤ 4*r^2) (hl : C.laplace T z.1 ≤ 6)
    (hm : ∀ᶠ y in 𝓝 z, regular g y →
      (barrier r T y)^2 * f y ≤ (barrier r T z)^2 * f z) :
    (barrier r T z)^2 * L C f z ≤ 36*r^2*f z := by
  have hs := smooth_base (z:=z) ht
  have hb : ContDiffAt ℝ ∞ (barrier r T) z :=
    contDiffAt_const.add (contDiffAt_const.mul hs)
  have hp' : 0 < barrier r T z := by unfold barrier base; linarith
  have hh := weighted_maximum C hf hb hz hp' hm
  have he (i : Index) :
      (H C i (barrier r T) z)^2 = (fderiv ℝ T z.1 (z.2 (axes i)))^2 := by
    unfold barrier
    rw [H_add C i contDiffAt_const (contDiffAt_const.mul hs),
      H_mul C i contDiffAt_const hs,H_const,H_const,H_base C i (ht.differentiableAt (by simp))]
    simp [column]
  have hl' : L C (barrier r T) z = -C.laplace T z.1 := by
    unfold barrier
    rw [L_add C contDiffAt_const (contDiffAt_const.mul hs),L_const,L_scale C _ hs,
      L_base C ht hz,zero_add,neg_one_mul]
  simp only [he,hl',← C.gradientSq_frame _ _ hz] at hh
  refine hh.trans ?_
  rw [mul_comm _ (f z)]
  apply mul_le_mul_of_nonneg_left _ hu
  have hh' : barrier r T z ≤ r^2 := by unfold barrier base; linarith
  linarith [mul_le_mul_of_nonneg_left hl hp'.le]

def calabiBound (c d : ℝ) := max 1 ((36+d)/c)

theorem maximum_algebra {a b r u c d : ℝ} (hr : 0 < r) (hc : 0 < c) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hh : a ≤ r^2) (hu : c*u^2 ≤ r^2*b+d) (hb : a^2*b ≤ 36*r^2*u) :
    a^2*u ≤ r^4*calabiBound c d := by
  by_cases h : a^2*u ≤ r^4
  · exact h.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  have hp : 0 < a^2*u := (show 0 < r^4 by positivity).trans (not_le.mp h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hp
  have hl : a^4 ≤ r^4 * (a^2*u) :=
    (pow_le_pow_left₀ ha hh 4).trans (by
      rw [show (r^2)^4 = r^4*r^4 by ring]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ a^4 by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ a^2*r^2 by positivity),
    mul_le_mul_of_nonneg_left hl hd]

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
