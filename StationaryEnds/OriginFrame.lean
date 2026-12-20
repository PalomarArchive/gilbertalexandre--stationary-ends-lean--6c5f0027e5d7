module

public import StationaryEnds.CompactProjection

/-!
# Origin and frame under change of physical end coordinates

A zero first derivative of the logarithmic defining-factor ratio is
stable under composition. The normalization chosen with zero initial
covector preserves these marks in both directions.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

open XSpace

variable {A B : Compact} {Φ Ψ : Transform} {Ω Ω' Ω'' : Point → ℝ} {F L : Maps}

/-- Equality of the origin and frame of a spatial germ. -/
structure Aligned (Ω Ω' : Point → ℝ) (F : Maps) : Prop where
  tends : Tendsto F puncture puncture
  vertex : F 0 = 0
  frame : HasFDerivAt F (ContinuousLinearMap.id ℝ Point) 0
  origin : ∃ k : Point → ℝ, k 0 = 0 ∧ HasFDerivAt k (0 : Point →L[ℝ] ℝ) 0 ∧
    ∀ᶠ x in puncture, Ω' (F x) = Real.exp (k x) * Ω x

theorem Aligned.comp (T : Aligned Ω Ω' F) (U : Aligned Ω' Ω'' L) :
    Aligned Ω Ω'' (L ∘ F) := by
  have hu : HasFDerivAt L (ContinuousLinearMap.id ℝ Point) (F 0) := by
    rw [T.vertex]
    exact U.frame
  refine ⟨U.tends.comp T.tends, by simp [T.vertex, U.vertex], hu.comp 0 T.frame, ?_⟩
  obtain ⟨k, hk, hdk, he⟩ := T.origin
  obtain ⟨m, hm, hdm, he'⟩ := U.origin
  refine ⟨fun x => m (F x) + k x, by simp [T.vertex, hk, hm], ?_, ?_⟩
  · have hm' : HasFDerivAt m (0 : Point →L[ℝ] ℝ) (F 0) := by rw [T.vertex]; exact hdm
    have h := (hm'.comp 0 T.frame).add hdk
    rw [ContinuousLinearMap.zero_comp, zero_add] at h
    exact h
  · filter_upwards [he, T.tends.eventually he'] with x hx hy
    rw [Function.comp_apply, hy, hx, Real.exp_add, mul_assoc]

theorem Aligned.congr (T : Aligned Ω Ω' F) (he : L =ᶠ[puncture] F) (h0 : L 0 = 0) :
    Aligned Ω Ω' L := by
  have h : L =ᶠ[𝓝 0] F := Comparison.fill_eq he (h0.trans T.vertex.symm)
  obtain ⟨k, hk, hd, hv⟩ := T.origin
  refine ⟨T.tends.congr' he.symm, h0, T.frame.congr_of_eventuallyEq h, k, hk, hd, ?_⟩
  filter_upwards [he, hv] with x hx h'
  rw [hx, h']

theorem Aligned.of_product (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ)
    (U : Preserves A B Φ) : Aligned A.Ω B.Ω (pointed Φ) :=
  ⟨T.pointed_tends, pointed_zero _, U.frame, U.origin⟩

theorem Radialization.derivative (D : Radialization A 0) :
    HasFDerivAt D.κ (0 : Point →L[ℝ] ℝ) 0 := by
  have hd := D.normal.radius.1.differentiableAt.hasFDerivAt
  have h : fderiv ℝ D.κ 0 = 0 := by
    ext v
    simp [D.normal.radius.2.2.1]
  rw [h] at hd
  exact hd

theorem Radialization.align_in (D : Radialization A 0) : Aligned radS A.Ω D.F := by
  have h := D.normal.change
  refine ⟨h.punctured, h.vertex, h.frame, fun x => -(D.κ (D.F x)), ?_, ?_, ?_⟩
  · simp only [h.vertex, D.normal.radius.2.1, neg_zero]
  · have hm : HasFDerivAt D.κ (0 : Point →L[ℝ] ℝ) (D.F 0) := by rw [h.vertex]; exact D.derivative
    have hd := (hm.comp 0 h.frame).neg
    rw [ContinuousLinearMap.zero_comp, neg_zero] at hd
    exact hd
  · filter_upwards [D.normal.defining_eq.filter_mono nhdsWithin_le_nhds] with x hx
    rw [← hx, defining, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

theorem Radialization.align_out (D : Radialization A 0) : Aligned A.Ω radS D.L := by
  have h := D.normal.change
  refine ⟨h.symm.punctured, h.inverse_vertex, h.inverse_frame, D.κ,
    D.normal.radius.2.1, D.derivative, ?_⟩
  filter_upwards [h.symm.punctured.eventually
    (D.normal.defining_eq.filter_mono nhdsWithin_le_nhds),
    h.right.filter_mono nhdsWithin_le_nhds] with x hx hy
  change D.F (D.L x) = x at hy
  rw [← hx, hy, defining]

theorem rise_slice (F : Maps) (x : Point) : rise F (slice x) = slice (F x) := by
  rw [rise, spat_slice]
  simp [slice]

theorem strip_spatial {F G H K : Maps} (Φ : Transform) (x : Point) :
    project3 ((rise G ∘ rise H) ∘ Φ ∘ rise F ∘ rise K) x =
      G (H (project3 Φ (F (K x)))) := by
  simp only [project3, Function.comp_apply, rise_slice, spat_rise]

theorem coord_invert (x : Point) : toLpL (kelvin x) = Marked.invert (toLpL x) :=
  ADM.coord_inversion x

theorem toLp_beyond : Tendsto toLpL beyond ADM.infinity := by
  rw [ADM.infinity, tendsto_comap_iff]
  simp only [Function.comp_def, toLpL_apply, norm_toLp_eq_eucR]
  exact tendsto_comap

theorem ofLp_beyond : Tendsto ofLpL ADM.infinity beyond := by
  rw [beyond, tendsto_comap_iff]
  simp only [Function.comp_def, ofLpL_apply, ← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
  exact tendsto_comap

theorem ofLp_puncture : Tendsto ofLpL (𝓝[≠] 0) puncture := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [map_zero] using (ofLpL.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set E3)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    intro h
    exact hx (by simpa [toLpL_apply, ofLpL_apply] using congrArg toLpL h)

theorem project_coordinates (Φ : Transform) (x : E3) :
    Marked.project Φ x = toLpL (project3 Φ (ofLpL x)) := rfl

theorem inverse_square (x : E3) : (‖x‖ ^ 2)⁻¹ = radS (kelvin (ofLpL x)) := by
  rw [radS_kelvin, ← eucR_sq, ofLpL_apply, ← norm_toLp_eq_eucR, WithLp.toLp_ofLp]

theorem compact_project (Φ : Transform) {x : E3} (hx : x ≠ 0) :
    compactMap (Marked.project Φ) x =
      toLpL (kelvin (project3 Φ (kelvin (ofLpL x)))) := by
  rw [compactMap, ite_eq_right hx, project_coordinates, ← coord_invert]
  have he : ofLpL (Marked.invert x) = kelvin (ofLpL x) := by
    have hi := congrArg ofLpL (coord_invert (ofLpL x))
    simpa [ofLpL_apply, toLpL_apply] using hi.symm
  rw [he]

theorem Aligned.marked (h : Aligned radS radS F)
    (he : ∀ᶠ x in puncture, kelvin (project3 Φ (kelvin x)) = F x) :
    PreservesMarking (Marked.project Φ) := by
  constructor
  · obtain ⟨k, hk, hd, hf⟩ := h.origin
    refine ⟨k, hk, hd, ?_⟩
    have ht := kelvin_into.comp ofLp_beyond
    filter_upwards [ht.eventually he, ht.eventually hf, ofLp_beyond.eventually beyond_nonzero]
      with x hx h1 hn
    simp only [Function.comp_apply, kelvin_twice hn] at hx h1
    rw [inverse_square, inverse_square, project_coordinates, show ofLpL (toLpL _) = _ from rfl]
    exact (congrArg radS hx).trans h1
  · have hf : HasFDerivAt F (ContinuousLinearMap.id ℝ Point) (ofLpL 0) := by
      rw [map_zero]
      exact h.frame
    have hu := toLpL.hasFDerivAt.comp 0 (hf.comp 0 ofLpL.hasFDerivAt)
    have hd : HasFDerivAt (toLpL ∘ F ∘ ofLpL) (ContinuousLinearMap.id ℝ E3) 0 := hu
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_iff.mp (ofLp_puncture.eventually he)] with x he'
    by_cases hx : x = 0
    · simp [hx, compactMap, h.vertex]
    · rw [compact_project Φ hx, he' hx]
      rfl

theorem conjugate_marked (D : Radialization A 0) (E : Radialization B 0)
    (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ) (U : Preserves A B Φ) :
    PreservesMarking
      (Marked.project ((rise kelvin ∘ rise E.L) ∘ Φ ∘ rise D.F ∘ rise kelvin)) := by
  apply ((D.align_in.comp (Aligned.of_product T U)).comp E.align_out).marked
  have hh := (E.align_out.tends.comp (T.pointed_tends.comp D.align_in.tends)).eventually puncture_nonzero
  filter_upwards [puncture_nonzero, D.align_in.tends.eventually (pointed_eq Φ), hh] with x hx h1 h2
  rw [strip_spatial, kelvin_twice hx, ← h1]
  exact kelvin_twice h2

theorem conjugate_preserves (D : Radialization A 0) (E : Radialization B 0)
    (he : Marked.project Φ =ᶠ[ADM.infinity] id) :
    Preserves A B ((rise E.F ∘ rise kelvin) ∘ Φ ∘ rise kelvin ∘ rise D.L) := by
  let Υ := (rise E.F ∘ rise kelvin) ∘ Φ ∘ rise kelvin ∘ rise D.L
  have hp : project3 Φ =ᶠ[beyond] id := by
    filter_upwards [toLp_beyond.eventually he] with x hx
    exact congrArg ofLpL hx
  have hh : pointed Υ =ᶠ[puncture] E.F ∘ D.L := by
    filter_upwards [pointed_eq Υ, D.align_out.tends.eventually
      (kelvin_out.eventually hp), D.align_out.tends.eventually puncture_nonzero] with x hx h1 h2
    rw [hx, strip_spatial, h1, id_eq, kelvin_twice h2]
    rfl
  have hc := (D.align_out.comp E.align_in).congr hh (pointed_zero Υ)
  exact ⟨hc.frame, hc.origin⟩

end

end StationaryEnds.Punctured
