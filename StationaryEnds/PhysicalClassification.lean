module

public import StationaryEnds.PhysicalMoments
public import StationaryEnds.UnmarkedQuotient

/-!
# Marked spacetime classification with independently specified physical fields

The marking is an oriented orthonormal frame for the given compact metric
and an origin class of defining functions. Isometries act on the original
spacetime metric. The invariant uses the iterated metric trace-free
projection, computed before changing coordinates.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- Two markings agree when the derivative of the projected spacetime
isometry identifies their frames and the logarithmic defining-factor
ratio has zero first jet. -/
structure Matches (Ω Ω' : Point → ℝ) (e f : Eikonal.Mat) (Φ : Transform) : Prop where
  diff : DifferentiableAt ℝ (pointed Φ) 0
  axes : frame Φ * e = f
  origin : ∃ k : Point → ℝ, k 0 = 0 ∧ HasFDerivAt k (0 : Point →L[ℝ] ℝ) 0 ∧
    ∀ᶠ x in puncture, Ω' (pointed Φ x) = Real.exp (k x) * Ω x

section Composition

variable {g h k : Spacetime} {Φ Ψ Υ Χ : Transform} {Ω Ω' Ω'' : Point → ℝ} {e f r : Eikonal.Mat}

theorem Link.pointed_comp (T : Link innerEnd innerEnd g h Φ Ψ)
    (U : Link innerEnd innerEnd h k Υ Χ) :
    pointed (Υ ∘ Φ) =ᶠ[𝓝 0] pointed Υ ∘ pointed Φ := by
  refine Comparison.fill_eq ?_ (by simp [pointed_zero])
  filter_upwards [pointed_eq (Υ ∘ Φ), T.project_comp U, pointed_eq Φ,
    T.pointed_tends.eventually (pointed_eq Υ)] with x hu ht hφ hυ
  rw [Function.comp_apply, hυ, hφ, hu, ht]
  rfl

theorem Matches.compose (a : Matches Ω Ω' e f Φ) (b : Matches Ω' Ω'' f r Υ)
    (T : Link innerEnd innerEnd g h Φ Ψ) (U : Link innerEnd innerEnd h k Υ Χ) :
    Matches Ω Ω'' e r (Υ ∘ Φ) := by
  have he := T.pointed_comp U
  have hu : DifferentiableAt ℝ (pointed Υ) (pointed Φ 0) := by rw [pointed_zero]; exact b.diff
  refine ⟨(hu.comp 0 a.diff).congr_of_eventuallyEq he, ?_, ?_⟩
  · have h : frame (Υ ∘ Φ) = frame Υ * frame Φ := by
      unfold frame
      have hj := compose_jac (A := pointed Υ) (B := pointed Φ)
        (by rw [pointed_zero]; exact b.diff) a.diff
      rw [pointed_zero] at hj
      rw [← hj]
      ext i j
      change pd j (fun z => pointed (Υ ∘ Φ) z i) 0 = _
      exact pd_congr (he.mono fun _ hv => congrFun hv i) _
    rw [h, Matrix.mul_assoc, a.axes, b.axes]
  · obtain ⟨σ, hσ, dσ, hf⟩ := a.origin
    obtain ⟨τ, hτ, dτ, hg⟩ := b.origin
    refine ⟨fun x => τ (pointed Φ x) + σ x, by simp [pointed_zero, hσ, hτ], ?_, ?_⟩
    · have ht : HasFDerivAt τ (0 : Point →L[ℝ] ℝ) (pointed Φ 0) := by
        rw [pointed_zero]
        exact dτ
      have hd := (ht.comp 0 a.diff.hasFDerivAt).add dσ
      rw [ContinuousLinearMap.zero_comp, zero_add] at hd
      exact hd
    · filter_upwards [hf, T.pointed_tends.eventually hg, he.filter_mono nhdsWithin_le_nhds]
        with x hx hy hz
      rw [hz, Function.comp_apply, hy, hx, Real.exp_add, mul_assoc]

theorem Matches.ofPreserves {A B : Compact} (p : Preserves A B Φ) :
    Matches A.Ω B.Ω 1 1 Φ :=
  ⟨p.frame.differentiableAt, by rw [frame_identity p.frame, Matrix.one_mul], p.origin⟩

theorem Matches.preserves {A B : Compact} (p : Matches A.Ω B.Ω 1 1 Φ) :
    Preserves A B Φ :=
  ⟨frame_derivative p.diff (by simpa only [Matrix.mul_one] using p.axes), p.origin⟩

end Composition

namespace PhysicalEnd

variable (A : PhysicalEnd) (e : Frame (A.h 0))

theorem frame_match : Matches (A.framed e).Ω A.Ω 1 e.basis (rise (orientSpace e.basis)) := by
  refine ⟨?_, ?_, fun _ => 0, rfl, hasFDerivAt_const _ _, ?_⟩
  · rw [pointed_rise (orient_zero _)]
    exact (orient_smooth _ _).differentiableAt
  · rw [frame, pointed_rise (orient_zero _), orient_jac, Matrix.mul_one]
  · refine Eventually.of_forall fun x => ?_
    rw [Real.exp_zero, one_mul, pointed_rise (orient_zero _)]
    rfl

theorem inverse_match : Matches A.Ω (A.framed e).Ω e.basis 1 (rise (orientSpace e.basis⁻¹)) := by
  refine ⟨?_, ?_, fun _ => 0, rfl, hasFDerivAt_const _ _, ?_⟩
  · rw [pointed_rise (orient_zero _)]
    exact (orient_smooth _ _).differentiableAt
  · rw [frame, pointed_rise (orient_zero _), orient_jac, nonsing_inv_mul _ e.unit]
  · refine Eventually.of_forall fun x => ?_
    rw [Real.exp_zero, one_mul, pointed_rise (orient_zero _)]
    exact congrArg A.Ω (e.right x)

theorem frame_oriented : Oriented innerEnd (rise (orientSpace e.basis)) := by
  refine Eventually.of_forall fun p => ?_
  rw [rise_jac (orient_smooth _ _).differentiableAt, det_affA, orient_jac, one_mul]
  exact e.positive

end PhysicalEnd

/-- A physical spacetime representative with a specified frame.
The defining function in its completion determines its origin. -/
structure FramedEnd where
  spacetime : PhysicalEnd
  axes : Frame (spacetime.h 0)

namespace FramedEnd

def moments (A : FramedEnd) := A.spacetime.moments A.axes

def compact (A : FramedEnd) := A.spacetime.framed A.axes

def Isometric (A B : FramedEnd) : Prop :=
  ∃ Φ Ψ, Link innerEnd innerEnd A.spacetime.metric B.spacetime.metric Φ Ψ ∧
    Matches A.spacetime.Ω B.spacetime.Ω A.axes.basis B.axes.basis Φ

variable {A B : FramedEnd}

theorem compact_iff : A.Isometric B ↔ A.compact.Isometric B.compact := by
  have U := A.spacetime.frame_link A.axes
  have W := B.spacetime.frame_link B.axes
  have X := U.reverse inner_stable inner_stable
  have Y := W.reverse inner_stable inner_stable
  constructor
  · rintro ⟨Φ, Ψ, T, R⟩
    have h := (A.spacetime.frame_match A.axes).compose
      (R.compose (B.spacetime.inverse_match B.axes) T Y) U (T.compose Y)
    exact ⟨_, _, U.compose (T.compose Y), h.preserves⟩
  · rintro ⟨Φ, Ψ, T, R⟩
    have h := (A.spacetime.inverse_match A.axes).compose
      ((Matches.ofPreserves R).compose (B.spacetime.frame_match B.axes) T W) X (T.compose W)
    exact ⟨_, _, X.compose (T.compose W), h⟩

theorem moments_compact (A : FramedEnd) : A.moments = A.compact.moments :=
  A.spacetime.moments_framed A.axes

theorem isometric_iff : A.Isometric B ↔ A.moments = B.moments := by
  rw [compact_iff, Compact.isometric_iff, A.moments_compact, B.moments_compact]

theorem admissible (A : FramedEnd) : Admissible A.moments := A.spacetime.admissible A.axes

theorem realize {m : Moments × Moments} (hm : Admissible m) :
    ∃ A : FramedEnd, A.moments = m := by
  obtain ⟨B, e, h⟩ := PhysicalEnd.realize hm
  exact ⟨⟨B, e⟩, h⟩

def equivalent : Setoid FramedEnd where
  r := Isometric
  iseqv := ⟨fun _ => isometric_iff.mpr rfl, fun h => isometric_iff.mpr (isometric_iff.mp h).symm,
    fun h k => isometric_iff.mpr ((isometric_iff.mp h).trans (isometric_iff.mp k))⟩

abbrev Germ := Quotient equivalent

def invariant : Germ → {m // Admissible m} :=
  Quotient.lift (fun A : FramedEnd => ⟨A.moments, A.admissible⟩)
    (fun _ _ h => Subtype.ext (isometric_iff.mp h))

/-- The marked bijection for the actual spacetime metric and the original
iterative-STF moment tensors, with arbitrary oriented orthonormal frames. -/
theorem classification : Function.Bijective invariant := by
  constructor
  · intro X Y
    refine Quotient.inductionOn₂ X Y ?_
    intro A B h
    exact Quotient.sound (isometric_iff.mpr (congrArg Subtype.val h))
  · intro m
    obtain ⟨A, hA⟩ := realize m.property
    exact ⟨Quotient.mk equivalent A, Subtype.ext hA⟩

end FramedEnd

namespace PhysicalEnd

def Unmarked (A B : PhysicalEnd) : Prop :=
  ∃ Φ Ψ, Bare innerEnd innerEnd A.metric B.metric Φ Ψ ∧ Oriented innerEnd Φ ∧
    Future innerEnd B.metric Φ

def Unoriented (A B : PhysicalEnd) : Prop :=
  ∃ Φ Ψ, Bare innerEnd innerEnd A.metric B.metric Φ Ψ

variable {A B : PhysicalEnd} (e : Frame (A.h 0)) (f : Frame (B.h 0))

theorem unmarked_iff : A.Unmarked B ↔ (A.framed e).Unmarked (B.framed f) := by
  have U := A.frame_link e
  have W := B.frame_link f
  have X := U.reverse inner_stable inner_stable
  have Y := W.reverse inner_stable inner_stable
  have hu := A.frame_oriented e
  have hw := B.frame_oriented f
  have hx := U.bare.reverse_oriented inner_stable hu
  have hy := W.bare.reverse_oriented inner_stable hw
  constructor
  · rintro ⟨Φ, Ψ, T, ho, ht⟩
    have S := T.compose Y.bare
    exact ⟨_, _, U.bare.compose S, U.bare.compose_oriented S hu (T.compose_oriented Y.bare ho hy),
      U.compose_future S (T.compose_future Y ht)⟩
  · rintro ⟨Φ, Ψ, T, ho, ht⟩
    have S := T.compose W.bare
    exact ⟨_, _, X.bare.compose S, X.bare.compose_oriented S hx (T.compose_oriented W.bare ho hw),
      X.compose_future S (T.compose_future W ht)⟩

theorem unoriented_iff : A.Unoriented B ↔ (A.framed e).Unoriented (B.framed f) := by
  have U := (A.frame_link e).bare
  have W := (B.frame_link f).bare
  constructor
  · rintro ⟨Φ, Ψ, T⟩
    exact ⟨_, _, U.compose (T.compose (W.reverse inner_stable))⟩
  · rintro ⟨Φ, Ψ, T⟩
    exact ⟨_, _, (U.reverse inner_stable).compose (T.compose W)⟩

theorem centered_iff (ha : Centered (A.moments e)) (hb : Centered (B.moments f)) :
    (A.Unmarked B ↔ Related (A.moments e) (B.moments f)) ∧
      (A.Unoriented B ↔ RelatedSigned (A.moments e) (B.moments f)) := by
  simp only [A.moments_framed, B.moments_framed] at ha hb ⊢
  rw [unmarked_iff e f, unoriented_iff e f]
  exact ⟨Compact.centered_iff ha hb, Compact.unoriented_iff ha hb⟩

theorem centered_chart (A : PhysicalEnd) :
    ∃ (B : PhysicalEnd) (f : Frame (B.h 0)), A.Unmarked B ∧ Centered (B.moments f) := by
  let e := Frame.ofPositive A.chart.positive
  obtain ⟨C, hU, hC⟩ := (A.framed e).centered_chart
  let f : Frame ((ofCompact C).h 0) := Frame.standard C.chart.base
  have h : (ofCompact C).moments f = C.moments := moments_ofCompact C
  refine ⟨ofCompact C, f, (unmarked_iff e f).mpr ?_, ?_⟩
  · refine hU.trans (Compact.Isometric.unmarked (Compact.isometric_iff.mpr ?_))
    exact h.symm.trans ((ofCompact C).moments_framed f)
  · rwa [h]

def canonical (A : PhysicalEnd) : Compact := A.framed (Frame.ofPositive A.chart.positive)

theorem canonical_iff : A.Unmarked B ↔ A.canonical.Unmarked B.canonical :=
  unmarked_iff _ _

theorem canonical_signed_iff : A.Unoriented B ↔ A.canonical.Unoriented B.canonical :=
  unoriented_iff _ _

theorem canonical_ofCompact (C : Compact) : (ofCompact C).canonical.Unmarked C := by
  have T := (ofCompact C).frame_link (Frame.ofPositive (ofCompact C).chart.positive)
  exact Compact.unmarked_iff_link.mpr ⟨_, _, T, (ofCompact C).frame_oriented _⟩

def orientedGerms : Setoid PhysicalEnd where
  r := Unmarked
  iseqv := ⟨fun _ => canonical_iff.mpr (Compact.Unmarked.refl _),
    fun h => canonical_iff.mpr (canonical_iff.mp h).symm,
    fun h k => canonical_iff.mpr ((canonical_iff.mp h).trans (canonical_iff.mp k))⟩

def allGerms : Setoid PhysicalEnd where
  r := Unoriented
  iseqv := ⟨fun _ => canonical_signed_iff.mpr (Compact.Unmarked.refl _).forget,
    fun h => canonical_signed_iff.mpr (canonical_signed_iff.mp h).symm,
    fun h k => canonical_signed_iff.mpr
      ((canonical_signed_iff.mp h).trans (canonical_signed_iff.mp k))⟩

def orientedChart : Quotient orientedGerms ≃ Quotient Compact.orientedGerms where
  toFun := Quotient.lift (fun A => Quotient.mk _ (canonical A))
    (fun _ _ h => Quotient.sound (canonical_iff.mp h))
  invFun := Quotient.lift (fun C => Quotient.mk _ (ofCompact C))
    (fun _ _ h => Quotient.sound (show Unmarked _ _ from h))
  left_inv x := Quotient.inductionOn x fun A =>
    Quotient.sound (canonical_iff.mpr (canonical_ofCompact A.canonical))
  right_inv y := Quotient.inductionOn y fun C => Quotient.sound (canonical_ofCompact C)

def allChart : Quotient allGerms ≃ Quotient Compact.allGerms where
  toFun := Quotient.lift (fun A => Quotient.mk _ (canonical A))
    (fun _ _ h => Quotient.sound (canonical_signed_iff.mp h))
  invFun := Quotient.lift (fun C => Quotient.mk _ (ofCompact C))
    (fun _ _ h => Quotient.sound (show Unoriented _ _ from h))
  left_inv x := Quotient.inductionOn x fun A =>
    Quotient.sound (canonical_signed_iff.mpr (canonical_ofCompact A.canonical).forget)
  right_inv y := Quotient.inductionOn y fun C => Quotient.sound (canonical_ofCompact C).forget

def unmarkedClassification : Quotient orientedGerms ≃ Quotient CenteredData.rotations :=
  orientedChart.trans Compact.unmarkedClassification

def signedClassification : Quotient allGerms ≃ Quotient CenteredData.signed :=
  allChart.trans Compact.signedClassification

end PhysicalEnd

namespace PhysicalEnd

variable {A B : PhysicalEnd} (e : Frame (A.h 0)) (f : Frame (B.h 0)) {Φ Ψ : Transform}

theorem flat_iff : (∀ᶠ p in innerEnd, FlatAt A.metric p) ↔ A.moments e = 0 := by
  rw [← (A.frame_link e).bare.flat_iff inner_stable inner_stable
    (A.framed e).metricC3 A.metricC3, Compact.flat_iff, A.moments_framed]

theorem first_iff (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) (n : ℕ) :
    First (A.moments e) n ↔ First (B.moments f) n := by
  rw [A.moments_framed, B.moments_framed]
  exact ((A.frame_link e).bare.compose
    (T.compose ((B.frame_link f).bare.reverse inner_stable))).first_iff n

theorem unmarked_spec (h : A.Unmarked B) (hc : Centered (B.moments f)) :
    unmarkedClassification (Quotient.mk _ A) =
      Quotient.mk _ ⟨B.moments f, B.admissible f, hc⟩ := by
  have h' := (unmarked_iff (Frame.ofPositive A.chart.positive) f).mp h
  have hh : Centered (B.framed f).moments := B.moments_framed f ▸ hc
  exact (Compact.unmarked_spec h' hh).trans
    (congrArg (Quotient.mk _) (Subtype.ext (B.moments_framed f).symm))

theorem signed_spec (h : A.Unoriented B) (hc : Centered (B.moments f)) :
    signedClassification (Quotient.mk _ A) =
      Quotient.mk _ ⟨B.moments f, B.admissible f, hc⟩ := by
  have h' := (unoriented_iff (Frame.ofPositive A.chart.positive) f).mp h
  have hh : Centered (B.framed f).moments := B.moments_framed f ▸ hc
  exact (Compact.signed_spec h' hh).trans
    (congrArg (Quotient.mk _) (Subtype.ext (B.moments_framed f).symm))

/-- The centering covector in the original compact coordinates.
Neither a frame nor a time orientation is fixed for the isometry. -/
def IsCenter (A : PhysicalEnd) (v : Point) : Prop :=
  ∃ (B : PhysicalEnd) (f : Frame (B.h 0)) (Φ Ψ : Transform),
    Bare innerEnd innerEnd A.metric B.metric Φ Ψ ∧ Centered (B.moments f) ∧
    ∃ σ : Point → ℝ, σ 0 = 0 ∧ DifferentiableAt ℝ σ 0 ∧
      (∀ i, pd i σ 0 = v i) ∧ ∀ᶠ x in puncture, B.Ω (pointed Φ x) = Real.exp (σ x) * A.Ω x

theorem center_iff (v : Point) : A.IsCenter v ↔ (A.framed e).IsCenter (e.basisᵀ *ᵥ v) := by
  have U := A.frame_link e
  constructor
  · rintro ⟨B, f, Φ, Ψ, T, hc, σ, hs, hd, hv, he⟩
    have W := (B.frame_link f).bare.reverse inner_stable
    refine ⟨B.framed f, _, _, U.bare.compose (T.compose W), B.moments_framed f ▸ hc,
      σ ∘ orientSpace e.basis, by simp [orient_zero, hs], ?_, ?_, ?_⟩
    · exact (show DifferentiableAt ℝ σ (orientSpace e.basis 0) by rw [orient_zero]; exact hd).comp
        0 (orient_smooth _ _).differentiableAt
    · intro i
      rw [frame_pd hd]
      simp only [hv, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    · filter_upwards [e.tends.eventually he, e.tends.eventually (pointed_eq Φ),
        pointed_eq ((rise (orientSpace f.basis⁻¹) ∘ Φ) ∘ rise (orientSpace e.basis))]
        with x hσ hΦ hy
      rw [hΦ] at hσ
      rw [hy]
      simp only [framed, project3, Function.comp_apply, rise_slice, spat_rise, f.right]
      exact hσ
  · rintro ⟨C, Φ, Ψ, T, hc, σ, hs, hd, hv, he⟩
    let f : Frame ((ofCompact C).h 0) := Frame.standard C.chart.base
    have h : (ofCompact C).moments f = C.moments := moments_ofCompact C
    refine ⟨ofCompact C, f, _, _, (U.bare.reverse inner_stable).compose T,
      h.symm ▸ hc, σ ∘ orientSpace e.basis⁻¹, by simp [orient_zero, hs], ?_, ?_, ?_⟩
    · exact (show DifferentiableAt ℝ σ (orientSpace e.basis⁻¹ 0) by rw [orient_zero]; exact hd).comp
        0 (orient_smooth _ _).differentiableAt
    · intro i
      rw [frame_pd hd]
      simp only [hv]
      change (e.basis⁻¹ᵀ *ᵥ (e.basisᵀ *ᵥ v)) i = _
      rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ e.unit, transpose_one, one_mulVec]
    · filter_upwards [e.returns.eventually he, e.returns.eventually (pointed_eq Φ),
        pointed_eq (Φ ∘ rise (orientSpace e.basis⁻¹))] with x hσ hΦ hy
      rw [hΦ] at hσ
      rw [hy]
      simp only [framed, Function.comp_apply, e.right] at hσ
      simp only [ofCompact, project3, Function.comp_apply, rise_slice]
      exact hσ

theorem unique_center (h : A.moments e ≠ 0) : ∃! v, A.IsCenter v := by
  rw [A.moments_framed] at h
  obtain ⟨v, hv, hu⟩ := (A.framed e).unique_center h
  have hl (w : Point) : e.basis⁻¹ᵀ *ᵥ (e.basisᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ e.unit, transpose_one, one_mulVec]
  refine ⟨e.basis⁻¹ᵀ *ᵥ v, (center_iff e _).mpr ?_, fun w hw => ?_⟩
  · rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ e.unit, transpose_one, one_mulVec]
    exact hv
  · rw [← hu _ ((center_iff e w).mp hw), hl]

end PhysicalEnd

namespace FramedEnd

variable (A : FramedEnd)

theorem radial : ∃ B : Representative, B.moments = A.moments ∧
    ∃ Φ Ψ, Link innerEnd atEnd A.spacetime.metric B.metric Φ Ψ := by
  obtain ⟨D⟩ := A.compact.radialize 0
  have T := (A.spacetime.frame_link A.axes).reverse inner_stable inner_stable
  exact ⟨D.rep, D.fixed.trans A.moments_compact.symm, _, _,
    T.compose (D.link.reverse outer_stable inner_stable)⟩

theorem flat_iff : (∀ᶠ p in innerEnd, FlatAt A.spacetime.metric p) ↔ A.moments = 0 :=
  PhysicalEnd.flat_iff A.axes

theorem unique_center (hn : A.moments ≠ 0) : ∃! v, A.spacetime.IsCenter v :=
  PhysicalEnd.unique_center A.axes hn

theorem centered_chart : ∃ B : FramedEnd,
    A.spacetime.Unmarked B.spacetime ∧ Centered B.moments := by
  obtain ⟨B, f, h, hc⟩ := A.spacetime.centered_chart
  exact ⟨⟨B,f⟩, h, hc⟩

end FramedEnd

end

end StationaryEnds.Punctured
