module

public import StationaryEnds.CompactNormal
public import StationaryEnds.VacuumEnd.KelvinTransition

/-!
# Intrinsic projection and extension at the added point

The normalized time field and the four-dimensional metric recover the
orbit metric by a two-by-two Gram determinant. An isometry between product
ends gives an isometry of punctured orbit metrics. Its two projections and
their conformal multipliers then extend smoothly at the added points.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

variable {A B : Compact} {Φ Ψ : Transform} {l m n : Filter Point}

def project3 (Φ : Transform) (x : Point) := spat (Φ (slice x))

def pointed (Φ : Transform) := Function.update (project3 Φ) (0 : Point) 0

theorem pointed_zero (Φ : Transform) : pointed Φ 0 = 0 := by simp [pointed]

theorem pointed_eq (Φ : Transform) : pointed Φ =ᶠ[puncture] project3 Φ :=
  puncture_nonzero.mono fun _ h => Function.update_of_ne h _ _

theorem project3_tends (h : Tendsto Φ (comap spat l) (comap spat m)) :
    Tendsto (project3 Φ) l m := tendsto_comap.comp (h.comp (slice_tendsto _))

theorem project3_smooth (h : ∀ᶠ p in comap spat l, ContDiffAt ℝ ∞ Φ p) :
    ∀ᶠ x in l, ContDiffAt ℝ ∞ (project3 Φ) x := by
  filter_upwards [(slice_tendsto l).eventually h] with x hx
  have hd : ContDiffAt ℝ ∞ slice x :=
    includeSpace.contDiff.contDiffAt.comp x toLpL.contDiff.contDiffAt
  exact spatL.contDiff.contDiffAt.comp x (hx.comp x hd)

theorem entire_time_lines {p : Event}
    (h : ∀ q, spat q = spat p → DifferentiableAt ℝ Φ q ∧ fderiv ℝ Φ q vector = vector) :
    spat (Φ p) = project3 Φ (spat p) := by
  let x := slice (spat p)
  let f := fun s : ℝ => spatL (Φ (x + s • vector))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have he : spat (x + s • vector) = spat p := by
      rw [← spatL_apply, map_add, map_smul, vector, spatL_single_zero, smul_zero, add_zero]
      exact spat_slice _
    have hv : HasDerivAt (fun r : ℝ => r • vector) vector s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const vector
    have hf := spatL.hasFDerivAt.comp_hasDerivAt s
      ((h _ he).1.hasFDerivAt.comp_hasDerivAt s (hv.const_add x))
    rw [(h _ he).2, vector, spatL_single_zero] at hf
    exact hf
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) (p 0) 0
  change spatL (Φ (x + p 0 • vector)) = spatL (Φ (x + (0 : ℝ) • vector)) at hh
  have he : x + p 0 • vector = p := split_event p
  rw [he, zero_smul, add_zero] at hh
  exact hh

theorem Link.project {g h : Spacetime} (T : Link (comap spat l) (comap spat m) g h Φ Ψ) :
    ∀ᶠ p in comap spat l, spat (Φ p) = project3 Φ (spat p) := by
  rw [eventually_comap]
  filter_upwards [eventually_comap.mp (T.diff.and T.time)] with x hx
  rintro p rfl
  exact entire_time_lines hx

theorem Link.project_comp {g h k : Spacetime} {Υ Χ : Transform}
    (T : Link (comap spat l) (comap spat m) g h Φ Ψ)
    (U : Link (comap spat m) (comap spat n) h k Υ Χ) :
    project3 (Υ ∘ Φ) =ᶠ[l] project3 Υ ∘ project3 Φ :=
  (T.sends.comp (slice_tendsto _)).eventually U.project

theorem Compact.gram (A : Compact) (p v w : Event) :
    ADM.form A.fields.γ (space p) (space v) (space w) =
      (vector ⬝ᵥ (A.metric p *ᵥ v)) * (vector ⬝ᵥ (A.metric p *ᵥ w)) -
        (vector ⬝ᵥ (A.metric p *ᵥ vector)) * (v ⬝ᵥ (A.metric p *ᵥ w)) := by
  have hz : spat vector = 0 := spatL_single_zero
  have ho : vector 0 = 1 := by simp [vector]
  have hv := (A.positive (spat p)).ne'
  simp only [Compact.metric, Fields.metric, stat4, stationary_pairing, ho, hz,
    dotProduct_zero, space_zero, map_zero, _root_.zero_apply, add_zero, mul_zero, mul_one]
  change matBil (A.fields.γ (spat p)) (space v) (space w) = _
  field_simp
  ring

theorem slice_include (x : Point) : includeSpace (toLpL x) = slice x := rfl

theorem project3_eq (Φ : Transform) : project3 Φ = ADM.inCoords (Marked.project Φ) := by
  funext x
  rw [ADM.inCoords, Marked.project, slice_include]
  rfl

set_option maxHeartbeats 500000 in
theorem projected_metric {x : Point} (hd : DifferentiableAt ℝ Φ (slice x))
    (ht : fderiv ℝ Φ (slice x) vector = vector)
    (he : pullMetric Φ B.metric (slice x) = A.metric (slice x)) :
    pullMetric (project3 Φ) B.fields.γ x = A.fields.γ x := by
  rw [project3_eq]
  have hd' : DifferentiableAt ℝ Φ (includeSpace (toLpL x)) := by rw [slice_include]; exact hd
  have hp : DifferentiableAt ℝ (Marked.project Φ) (toLpL x) :=
    space.differentiableAt.comp _ (hd'.comp _ includeSpace.differentiableAt)
  refine ADM.pullMetric_coords hp (q := A.fields.γ) (q' := B.fields.γ) ?_
  intro v w
  have ha := A.gram (slice x) (includeSpace v) (includeSpace w)
  simp only [space_include, pairing_pull hd he, ht, ← B.gram] at ha
  rw [project_fderiv hd', project_fderiv hd']
  rw [← slice_include, space_include] at ha
  exact ha

variable {g h : Spacetime}

theorem Link.pointed_tends (T : Link innerEnd innerEnd g h Φ Ψ) :
    Tendsto (pointed Φ) puncture puncture :=
  (project3_tends T.sends).congr' (pointed_eq Φ).symm

theorem Link.pointed_inverse (T : Link innerEnd innerEnd g h Φ Ψ) :
    pointed Ψ ∘ pointed Φ =ᶠ[puncture] id := by
  have U := T.reverse inner_stable inner_stable
  filter_upwards [pointed_eq Φ, (project3_tends T.sends).eventually (pointed_eq Ψ),
    (slice_tendsto puncture).eventually T.left, T.project_comp U] with x hf hi hl hc
  change Ψ (Φ (slice x)) = slice x at hl
  change spat (Ψ (Φ (slice x))) = project3 Ψ (project3 Φ x) at hc
  rw [Function.comp_apply, hf, hi, ← hc, hl, spat_slice]
  rfl

theorem Link.pointed_smooth (T : Link innerEnd innerEnd g h Φ Ψ) :
    ∀ᶠ x in puncture, ContDiffAt ℝ 4 (pointed Φ) x := by
  filter_upwards [project3_smooth T.smooth, puncture_stable (pointed_eq Φ)] with x hs he
  exact (hs.of_le (by norm_num)).congr_of_eventuallyEq he

theorem Link.orbit (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    Comparison.OrbitIsometry (Comparison.physical A.g A.Ω) (Comparison.physical B.g B.Ω)
      (pointed Φ) (pointed Ψ) := by
  have U := T.reverse inner_stable inner_stable
  refine ⟨pointed_zero _, pointed_zero _, T.pointed_tends, U.pointed_tends,
    T.pointed_inverse, U.pointed_inverse, T.pointed_smooth, U.pointed_smooth, ?_⟩
  have ht := slice_tendsto puncture
  filter_upwards [ht.eventually T.diff, ht.eventually T.time, ht.eventually T.metric,
    puncture_stable (pointed_eq Φ), project3_smooth T.smooth] with x hd he hm hi hs
  have h' : pointed Φ =ᶠ[𝓝 x] project3 Φ := hi
  have hj : jacMat (pointed Φ) x = jacMat (project3 Φ) x := by
    ext i j
    rw [jacMat_apply_eq ((hs.congr_of_eventuallyEq h').differentiableAt (by simp)),
      jacMat_apply_eq (hs.differentiableAt (by simp)), h'.fderiv_eq]
  change pullMetric (pointed Φ) B.fields.γ x = A.fields.γ x
  rw [← projected_metric hd he hm, pullMetric, pullMetric, hj, h'.eq_of_nhds]

theorem Link.extension (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) :
    ∃ κ κ', Comparison.Extension A.g A.Ω B.g B.Ω (pointed Φ) κ ∧
      Comparison.Extension B.g B.Ω A.g A.Ω (pointed Ψ) κ' ∧
      pointed Ψ ∘ pointed Φ =ᶠ[𝓝 0] id ∧ pointed Φ ∘ pointed Ψ =ᶠ[𝓝 0] id :=
  Comparison.smooth_comparison A.chart.completed B.chart.completed T.orbit

structure Preserves (A B : Compact) (Φ : Transform) : Prop where
  frame : HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) 0
  origin : ∃ k : Point → ℝ, k 0 = 0 ∧ HasFDerivAt k (0 : Point →L[ℝ] ℝ) 0 ∧
    ∀ᶠ x in puncture, B.Ω (pointed Φ x) = Real.exp (k x) * A.Ω x

def Compact.Isometric (A B : Compact) : Prop :=
  ∃ Φ Ψ, Link innerEnd innerEnd A.metric B.metric Φ Ψ ∧ Preserves A B Φ

theorem preserves_iff {κ : Point → ℝ}
    (h : Comparison.Extension A.g A.Ω B.g B.Ω (pointed Φ) κ) :
    Preserves A B Φ ↔ fderiv ℝ (pointed Φ) 0 = ContinuousLinearMap.id ℝ Point ∧
      fderiv ℝ κ 0 = 0 := by
  constructor
  · rintro ⟨hf, k, hk, hd, he⟩
    refine ⟨hf.fderiv, ?_⟩
    have h' : κ =ᶠ[𝓝 (0 : Point)] k := by
      refine Comparison.fill_eq ?_ (h.value.trans hk.symm)
      filter_upwards [A.chart.pos, h.factors.filter_mono nhdsWithin_le_nhds, he] with x hx h₁ h₂
      exact Real.exp_injective (mul_right_cancel₀ hx.ne' (h₁.symm.trans h₂))
    rw [h'.fderiv_eq, hd.fderiv]
  · rintro ⟨hf, hk⟩
    exact ⟨hf ▸ (h.regular.differentiableAt (by simp)).hasFDerivAt,
      κ, h.value, hk ▸ (h.scale.differentiableAt (by simp)).hasFDerivAt,
      h.factors.filter_mono nhdsWithin_le_nhds⟩

end

end StationaryEnds.Punctured
