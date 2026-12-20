module

public import StationaryEnds.RiemannianAppendix.BlowdownColumn

/-!
# Recovering a classical Jacobian from a continuous almost everywhere value

A Lipschitz field may be integrated along almost every translate of
a line segment. Passing to the original segment gives the derivative
estimate with the oscillation of the candidate Jacobian as its modulus.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Lipschitz

variable {U : Set E3} {f : E3 → E3} {A : E3 → E3 →L[ℝ] E3} {x h : E3} {K : ℝ≥0}

lemma lines {P : E3 → Prop} (hp : ∀ᵐ y, P y) (h : E3) :
    ∀ᵐ y : E3, ∀ᵐ s : ℝ, P (y + s • h) := by
  obtain ⟨D,hD,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hh : ∀ᵐ y : E3, y ∈ Dᶜ := by simpa [ae_iff] using hz
  have hv := (ae_ae_add_linearMap_mem_iff (ContinuousLinearMap.toSpanSingleton ℝ h).toLinearMap
    volume volume hm.compl).mpr hh
  filter_upwards [hv] with y hy
  filter_upwards [hy] with s hs
  exact Classical.byContradiction fun hn => hs (hD hn)

lemma line_bound (hf : LipschitzOnWith K f U)
    (hy : ∀ s ∈ uIcc (0:ℝ) 1, x + s • h ∈ U) {M : ℝ}
    (hm : 0 ≤ M) (hd : ∀ᵐ s : ℝ, x + s • h ∈ U →
      HasFDerivAt f (A (x+s • h)) (x+s • h) ∧ ‖A (x+s • h)‖ ≤ M) :
    ‖f (x+h) - f x‖ ≤ M * ‖h‖ := by
  let d := f (x+h) - f x
  let L := ContinuousLinearMap.toSpanSingleton ℝ h
  let g := fun s : ℝ => x + s • h
  let u := innerSL ℝ d
  have hg := ((LipschitzWith.const x).add L.lipschitzWith).lipschitzOnWith
    (s := uIcc (0:ℝ) 1)
  have hc : AbsolutelyContinuousOnInterval (u ∘ f ∘ g) 0 1 :=
    (u.lipschitzWith.comp_lipschitzOnWith (hf.comp hg hy)).absolutelyContinuousOnInterval
  have he : ∀ᵐ s : ℝ, s ∈ uIoc (0:ℝ) 1 → ‖deriv (u ∘ f ∘ g) s‖ ≤ ‖d‖ * (M * ‖h‖) := by
    filter_upwards [hd] with s hs ht
    obtain ⟨ha,hb⟩ := hs (hy _ (uIoc_subset_uIcc ht))
    have hl : HasDerivAt g h s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const h).const_add x
    rw [(u.hasFDerivAt.comp_hasDerivAt s (ha.comp_hasDerivAt s hl)).deriv]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((A _).le_of_opNorm_le hb h) (norm_nonneg d))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
  rw [hc.integral_deriv_eq_sub] at hh
  have hu : (u ∘ f ∘ g) 1 - (u ∘ f ∘ g) 0 = ‖d‖^2 := by
    simp only [g,Function.comp_apply,zero_smul,add_zero,one_smul,← map_sub]
    exact real_inner_self_eq_norm_sq d
  rw [hu,sub_zero,abs_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
  by_cases h₀ : d = 0
  · rw [show f (x+h)-f x = 0 from h₀,norm_zero]
    exact mul_nonneg hm (norm_nonneg _)
  exact le_of_mul_le_mul_left (by rw [← sq]; exact hh) (norm_pos_iff.mpr h₀)

lemma local_bound {r M : ℝ} (hm : 0 ≤ M)
    (hf : LipschitzOnWith K f (ball x r)) (hh : ‖h‖ < r)
    (hd : ∀ᵐ y, y ∈ ball x r → HasFDerivAt f (A y) y ∧ ‖A y‖ ≤ M) :
    ‖f (x+h) - f x‖ ≤ M * ‖h‖ := by
  have hr := lt_of_le_of_lt (norm_nonneg h) hh
  have hy : x + h ∈ ball x r := by simpa [mem_ball,dist_eq_norm] using hh
  have hc := hf.continuousOn
  have ht : ContinuousAt (fun y => ‖f (y+h) - f y‖) x :=
    (((hc.continuousAt (isOpen_ball.mem_nhds hy)).comp (f := fun y => y+h) (x := x)
      (by fun_prop)).sub
      (hc.continuousAt (ball_mem_nhds _ hr))).norm
  have ha : ∀ᶠ y in 𝓝 x, y + h ∈ ball x r :=
    ((continuous_id.add continuous_const).tendsto x).eventually (isOpen_ball.mem_nhds hy)
  have he : ∃ᶠ y in 𝓝 x, ∀ᵐ s : ℝ, y + s • h ∈ ball x r →
      HasFDerivAt f (A (y+s • h)) (y+s • h) ∧ ‖A (y+s • h)‖ ≤ M :=
    mem_closure_iff_frequently.mp (Measure.dense_of_ae (lines hd h) x)
  apply le_of_tendsto_of_frequently ht.tendsto
  refine (he.and_eventually (ha.and (eventually_mem_set.mpr (ball_mem_nhds _ hr)))).mono ?_
  intro y hhy
  apply line_bound hf _ hm hhy.1
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hz := (convex_ball x r) hhy.2.2 hhy.2.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  rwa [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul] at hz

theorem hasFDerivAt (hf : LipschitzOnWith K f U) (hx : U ∈ 𝓝 x)
    (hA : ContinuousAt A x) (hd : ∀ᵐ y, y ∈ U → HasFDerivAt f (A y) y) :
    HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hx (hA.preimage_mem_nhds (ball_mem_nhds _ he)))
  have hsub : ball x r ⊆ U := hs.trans inter_subset_left
  have hl := (hf.mono hsub).sub (A x).lipschitzWith.lipschitzOnWith
  have ha : ∀ᵐ y, y ∈ ball x r →
      HasFDerivAt (fun z => f z - A x z) (A y - A x) y ∧ ‖A y - A x‖ ≤ ε := by
    filter_upwards [hd] with y hy hm
    exact ⟨(hy (hsub hm)).sub (A x).hasFDerivAt,by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hs hm).2).le⟩
  filter_upwards [ball_mem_nhds (0:E3) hr] with h hh
  rw [mem_ball,dist_zero_right] at hh
  have h₁ := local_bound (A := fun y => A y - A x) he.le hl hh ha
  rw [map_add,show f (x+h) - (A x x + A x h) - (f x - A x x) =
    f (x+h) - f x - A x h by abel] at h₁
  exact h₁

end Lipschitz

end StationaryEnds.RiemannianAppendix.Blowdown
