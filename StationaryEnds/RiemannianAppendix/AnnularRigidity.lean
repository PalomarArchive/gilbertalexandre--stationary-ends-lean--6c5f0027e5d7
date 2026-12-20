module

public import StationaryEnds.RiemannianAppendix.AnnularTransition

/-!
# Orthogonal approximation of the transition

Select a closest linear isometry at a fixed model point. Integrate the
second derivative along two chords in the shell to control the differential
everywhere. Integrating once more, the radial estimates at antipodal points
eliminate the translation part.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


/-- An orthogonal linear transformation of the model space. -/
abbrev Ortho3 := E3 ≃ₗᵢ[ℝ] E3

def asCLM (Q : Ortho3) : E3 →L[ℝ] E3 := Q.toLinearIsometry.toContinuousLinearMap

theorem asCLM_apply (Q : Ortho3) (v : E3) : asCLM Q v = Q v := rfl

theorem approximate_orthogonal {L : ℕ → E3 →L[ℝ] E3} {σ : ℕ → ℝ}
    (hL : ∀ j, ‖L j‖ ≤ 2)
    (he : ∀ j v, |‖L j v‖ ^ 2 - ‖v‖ ^ 2| ≤ σ j * ‖v‖ ^ 2)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    ∃ O : ℕ → Ortho3, Tendsto (fun j => ‖L j - asCLM (O j)‖) atTop (𝓝 0) := by
  let s := {M : E3 →L[ℝ] E3 | ∀ v, ‖M v‖ = ‖v‖}
  have hsc : IsClosed s := by
    have hs : s = ⋂ v : E3, {M : E3 →L[ℝ] E3 | ‖M v‖ = ‖v‖} := by
      ext
      simp [s]
    rw [hs]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have hne : s.Nonempty := ⟨ContinuousLinearMap.id ℝ E3, fun _ => rfl⟩
  choose M hM hd using fun j => hsc.exists_infDist_eq_dist hne (L j)
  let O := fun j => (⟨(M j).toLinearMap, hM j⟩ : E3 →ₗᵢ[ℝ] E3).toLinearIsometryEquiv rfl
  refine ⟨O, ?_⟩
  rw [Metric.tendsto_atTop]
  by_contra! hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  choose b hb hbad using hbad
  have hb' : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  obtain ⟨N, _, φ, hφ, hN⟩ := (isCompact_closedBall (0 : E3 →L[ℝ] E3) 2).tendsto_subseq
    (x := L ∘ b) (fun i => by simpa [mem_closedBall] using hL (b i))
  let ψ := b ∘ φ
  have hψ : Tendsto ψ atTop atTop := hb'.comp hφ.tendsto_atTop
  have hNs : N ∈ s := by
    intro v
    have hNv : Tendsto (fun j => L (ψ j) v) atTop (𝓝 (N v)) :=
      (((ContinuousLinearMap.apply ℝ E3 v).continuous.tendsto N).comp hN)
    have hv : Tendsto (fun j => |‖L (ψ j) v‖ ^ 2 - ‖v‖ ^ 2|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun j => he (ψ j) v) ?_
      simpa only [Function.comp_apply, zero_mul] using (hσ.comp hψ).mul_const (‖v‖ ^ 2)
    have h0 := tendsto_nhds_unique (((hNv.norm.pow 2).sub_const (‖v‖ ^ 2)).abs) hv
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp (abs_eq_zero.mp h0))
  obtain ⟨j,hj⟩ := (hN.eventually (ball_mem_nhds N hε)).exists
  have hlt : dist (L (ψ j)) N < ε := hj
  have hh := (infDist_le_dist_of_mem (x := L (ψ j)) hNs).trans_lt hlt
  rw [hd, dist_eq_norm] at hh
  have hbad' := hbad (φ j)
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hbad'
  exact hh.not_ge hbad'


/-- A chord subtending at most a right angle stays in a slightly enlarged
shell. -/
theorem acute_chord {u v : E3} {a b : ℝ} (ha : 0 ≤ a) (hb : 2 * b ^ 2 ≤ a ^ 2)
    (hu : a ≤ ‖u‖) (hu' : ‖u‖ ≤ 3) (hv : a ≤ ‖v‖) (hv' : ‖v‖ ≤ 3)
    (hangle : 0 ≤ inner ℝ u v) {z : E3} (hz : z ∈ segment ℝ u v) :
    b ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hsu := mul_le_mul_of_nonneg_left hu hs
  have htv := mul_le_mul_of_nonneg_left hv ht
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
      real_inner_smul_left, real_inner_smul_right]
    have h1 := pow_le_pow_left₀ (mul_nonneg hs ha) hsu 2
    have h2 := pow_le_pow_left₀ (mul_nonneg ht ha) htv 2
    have h3 : (s * a + t * a) ^ 2 = a ^ 2 := by rw [← add_mul, hst, one_mul]
    have h4 : 0 ≤ s * (t * inner ℝ u v) := by positivity
    linarith [sq_nonneg (s * a - t * a)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    linarith [mul_le_mul_of_nonneg_left hu' hs, mul_le_mul_of_nonneg_left hv' ht]

def shellAnchor : E3 := EuclideanSpace.single 0 2

theorem norm_shellAnchor : ‖shellAnchor‖ = 2 := by simp [shellAnchor]

/-- Two chords suffice to compare any point with a fixed point, since we
can choose a sign of a perpendicular intermediate vector. -/
theorem compare_anchor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E3 → V}
    {a b C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 2 * b ^ 2 ≤ a ^ 2) (hC : 0 ≤ C)
    (hf : ∀ u, b ≤ ‖u‖ → ‖u‖ ≤ 3 → DifferentiableAt ℝ f u)
    (hdf : ∀ u, b ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ f u‖ ≤ C)
    {u : E3} (hu : a ≤ ‖u‖) (hu' : ‖u‖ ≤ 3) :
    ‖f u - f shellAnchor‖ ≤ 12 * C := by
  have hchord : ∀ x y : E3, a ≤ ‖x‖ → ‖x‖ ≤ 3 → a ≤ ‖y‖ → ‖y‖ ≤ 3 →
      0 ≤ inner ℝ x y → ‖f x - f y‖ ≤ 6 * C := by
    intro x y hx hx' hy hy' hangle
    have hseg := fun z hz => acute_chord ha hb hx hx' hy hy' hangle (z := z) hz
    have hdiff := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hf z (hseg z hz).1 (hseg z hz).2)
      (fun z hz => hdf z (hseg z hz).1 (hseg z hz).2)
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    have hdist : ‖x-y‖ ≤ 6 := by linarith [norm_sub_le x y]
    exact hdiff.trans (by rw [mul_comm]; gcongr)
  let w : E3 := EuclideanSpace.single 1 2
  have hw : ‖w‖ = 2 := by simp [w]
  have hperp : inner ℝ w shellAnchor = 0 := by
    simp [w, shellAnchor, EuclideanSpace.inner_single_left]
  obtain ⟨v,hv,hv',hvu⟩ : ∃ v : E3, ‖v‖ = 2 ∧ inner ℝ v shellAnchor = 0 ∧ 0 ≤ inner ℝ u v := by
    rcases le_total 0 (inner ℝ u w) with h | h
    · exact ⟨w,hw,hperp,h⟩
    · exact ⟨-w, by simpa using hw, by rw [inner_neg_left, hperp, neg_zero],
        by rw [inner_neg_right]; linarith⟩
  have h1 := hchord u v hu hu' (by linarith) (by linarith) hvu
  have h2 := hchord v shellAnchor (by linarith) (by linarith)
    (by rw [norm_shellAnchor]; exact ha') (by rw [norm_shellAnchor]; norm_num) hv'.ge
  linarith [norm_sub_le_norm_sub_add_norm_sub (f u) (f v) (f shellAnchor)]


namespace ShellChain

/-- A uniform first-derivative estimate on a slightly wider shell than the
zero-order estimate. -/
structure FitsRotations (A : ShellChain) (O : ℕ → Ortho3) (d η : ℕ → ℝ) : Prop where
  d_nonneg : ∀ j, 0 ≤ d j
  η_nonneg : ∀ j, 0 ≤ η j
  d_limit : Tendsto d atTop (𝓝 0)
  η_limit : Tendsto η atTop (𝓝 0)
  deriv : ∀ j u, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ (A.T j) u - asCLM (O j)‖ ≤ d j
  zero : ∀ j u, 29 / 20 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖A.T j u - O j u‖ ≤ η j

namespace Smooth

variable {A : ShellChain} {g : E3 → Bil3} {σ : ℕ → ℝ} (h : A.Smooth g σ)
include h

theorem derivative_approx :
    ∃ (O : ℕ → Ortho3) (d : ℕ → ℝ), (∀ j, 0 ≤ d j) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ j u, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ (A.T j) u - asCLM (O j)‖ ≤ d j := by
  have hl : 7 / 10 ≤ ‖shellAnchor‖ := by rw [norm_shellAnchor]; norm_num
  have hu : ‖shellAnchor‖ ≤ 3 := by rw [norm_shellAnchor]; norm_num
  let L := fun j => fderiv ℝ (A.T j) shellAnchor
  have hL : ∀ j, ‖L j‖ ≤ 2 := by
    intro j
    obtain ⟨h₁,h₂⟩ := h.near_metrics j hl hu
    exact (h.identity j hl hu).opNorm_of_quad h₁.toQuadNear h₂.toQuadNear
  obtain ⟨O,hO⟩ := approximate_orthogonal hL (fun j => h.first j hl hu) h.error_tendsto
  let C := fun j => 6 * (σ j + 4 * σ (j+1))
  have hc : ∀ j, 0 ≤ C j := by
    intro j
    unfold C
    have := h.nonneg j
    have := h.nonneg (j+1)
    positivity
  refine ⟨O, fun j => 12 * C j + ‖L j - asCLM (O j)‖, fun j => by
    have := hc j
    positivity, ?_, ?_⟩
  · convert ((h.error_tendsto.const_mul 6).const_mul 12).add hO using 1
    simp
  intro j u hu1 hu2
  have hbound := compare_anchor (f := fderiv ℝ (A.T j)) (b := 7/10)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num) (by norm_num) (hc j)
    (fun _ hl' hu' => ((h.smooth_T j hl' hu').fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp))
    (fun _ hl' hu' => h.second j hl' hu') hu1 hu2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L j) _).trans (add_le_add_left hbound _)

/-- Compare `T(z) - O z` with its value at `-z`, and use the two radial
bounds. The error is uniform including a neighborhood of each seam. -/
theorem translation_estimate (j : ℕ) (O : Ortho3) {d : ℝ} (hd : 0 ≤ d)
    (hap : ∀ u, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ (A.T j) u - asCLM O‖ ≤ d)
    {u : E3} (hl : 29 / 20 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    let E := A.ε j + 2 * A.ε (j+1) + 24 * d
    ‖A.T j u - O u‖ ≤ √(6 * E + E ^ 2) := by
  intro E
  let f := A.T j - asCLM O
  have hD : ∀ v, 1 ≤ ‖v‖ → ‖v‖ ≤ 3 →
      HasFDerivAt f (fderiv ℝ (A.T j) v - asCLM O) v :=
    fun v hv hv' => ((h.smooth_T j (by linarith : 7 / 10 ≤ ‖v‖) hv').differentiableAt
      (by simp)).hasFDerivAt.sub (asCLM O).hasFDerivAt
  have hf := fun v hv hv' => compare_anchor (f := f) (b := 1) (by norm_num : (0:ℝ) ≤ 29 / 20)
    (by norm_num) (by norm_num) hd
    (fun _ hl' hu' => (hD _ hl' hu').differentiableAt)
    (fun v hl' hu' => by rw [(hD v hl' hu').fderiv]; exact hap _ hl' hu') (u := v) hv hv'
  have hdiff : ‖f u - f (-u)‖ ≤ 24 * d := by
    have ha := hf u hl hu
    have hb := hf (-u) (by simpa using hl) (by simpa using hu)
    rw [norm_sub_rev] at hb
    linarith [norm_sub_le_norm_sub_add_norm_sub (f u) (f shellAnchor) (f (-u))]
  have hrad := (abs_le.mp (A.norm_T j (by linarith : 7/10 ≤ ‖u‖) hu)).2
  have hrad' := (abs_le.mp (A.norm_T j (u := -u) (by rw [norm_neg]; linarith)
    (by simpa using hu))).2
  rw [norm_neg] at hrad'
  have hp : ‖asCLM O u + f u‖ ≤ ‖u‖ + E := by
    change ‖O u + (A.T j u - O u)‖ ≤ _
    rw [add_sub_cancel]
    unfold E
    linarith
  have hm : ‖-(asCLM O u) + f u‖ ≤ ‖u‖ + E := by
    have he : -(asCLM O u) + f u = A.T j (-u) + (f u - f (-u)) := by
      simp only [f, Pi.sub_apply, map_neg]
      abel
    rw [he]
    unfold E
    exact (norm_add_le _ _).trans (by linarith)
  have ht := translation_small_of_antipodal (fun v => O.norm_map v) (O := asCLM O) hp hm
  have hE : 0 ≤ E := by
    have := A.nonneg j
    have := A.nonneg (j+1)
    unfold E
    positivity
  exact le_sqrt_of_sq_le (show ‖f u‖ ^ 2 ≤ 6 * E + E ^ 2 by nlinarith)

/-- Uniform `C¹` approximation by orthogonal linear maps. -/
theorem fits_rotations :
    ∃ (O : ℕ → Ortho3) (d η : ℕ → ℝ), A.FitsRotations O d η := by
  obtain ⟨O,d,hd,hd',hap⟩ := h.derivative_approx
  let E := fun j => A.ε j + 2 * A.ε (j+1) + 24 * d j
  have hE : Tendsto E atTop (𝓝 0) := by
    have hshift := A.limit.comp (tendsto_add_atTop_nat 1)
    convert (A.limit.add (hshift.const_mul 2)).add (hd'.const_mul 24) using 1 <;> first | rfl | simp
  refine ⟨O,d,fun j => √(6 * E j + E j ^ 2),hd,fun _ => sqrt_nonneg _,hd',?_,hap,?_⟩
  · convert ((hE.const_mul 6).add (hE.pow 2)).sqrt using 1
    simp
  · exact fun j _ hl hu => h.translation_estimate j (O j) (hd j) (hap j) hl hu


end Smooth

end ShellChain

end StationaryEnds.RiemannianAppendix
