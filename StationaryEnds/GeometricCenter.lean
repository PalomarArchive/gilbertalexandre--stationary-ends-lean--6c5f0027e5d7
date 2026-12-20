module

public import StationaryEnds.UnmarkedClassification

/-!
# Origins and the first occupied rank extracted from spacetime isometries

The derivative of the smooth defining-factor multiplier records the
origin of the target. After matching that derivative by the analytic
normalization, all the target moments are recovered up to the two
orientation signs. This identifies the first occupied rank on arbitrary
representatives, before centering.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Full4D XSpace

variable {A B : Compact} {Φ Ψ : Transform} {ε : ℝ} {v : Point} {n : ℕ}

/-- The first jet of the change of defining functions. -/
def Origin (A B : Compact) (Φ : Transform) (v : Point) : Prop :=
  ∃ σ : Point → ℝ, σ 0 = 0 ∧ DifferentiableAt ℝ σ 0 ∧
    (∀ i, pd i σ 0 = v i) ∧ ∀ᶠ x in puncture, B.Ω (pointed Φ x) = Real.exp (σ x) * A.Ω x

theorem Origin.unique {w : Point} (hv : Origin A B Φ v) (hw : Origin A B Φ w) : v = w := by
  obtain ⟨σ, hs, _, hd, he⟩ := hv
  obtain ⟨τ, ht, _, hd', he'⟩ := hw
  have hu : σ =ᶠ[𝓝 0] τ := by
    refine Comparison.fill_eq ?_ (hs.trans ht.symm)
    filter_upwards [A.chart.pos, he, he'] with x hp hx hx'
    exact Real.exp_injective (mul_right_cancel₀ hp.ne' (hx.symm.trans hx'))
  funext i
  rw [← hd, ← hd', pd_congr hu]

theorem Bare.match_origin (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hε : ε = 1 ∨ ε = -1) (ht : Time innerEnd Φ ε) :
    ∃ v : Point, Origin A B Φ v ∧
      ∃ (κ : Point → ℝ) (F L : Maps) (N : Normalization A.g A.Ω v κ F L),
        (normalEnd A N).moments = action (frame Φ) ε B.moments := by
  obtain ⟨hd, hO⟩ := T.frame_data hε ht
  have U := T.remove_time hO hε ht
  have hf := (orient_smooth (frame Φ)ᵀ (pointed Φ 0)).differentiableAt
  have hf' : HasFDerivAt (pointed (orientProduct (frame Φ)ᵀ ε ∘ Φ))
      (ContinuousLinearMap.id ℝ Point) 0 := by
    refine frame_derivative ?_ ?_
    · rw [pointed_rotate]
      exact hf.comp 0 hd
    · rw [frame, pointed_rotate, compose_jac hf hd, orient_jac]
      exact hO
  obtain ⟨σ, _, he, _⟩ := U.extension
  obtain ⟨κ, F, L, N, _⟩ := A.full.normal_solution (fun i => pd i σ 0)
  refine ⟨_, ⟨σ, he.value, he.scale.differentiableAt (by simp), fun _ => rfl, ?_⟩,
    κ, F, L, N, ?_⟩
  · filter_upwards [he.factors.filter_mono nhdsWithin_le_nhds] with x hx
    change B.Ω (orientSpace (frame Φ) (pointed (orientProduct (frame Φ)ᵀ ε ∘ Φ) x)) = _ at hx
    rw [pointed_rotate, Function.comp_apply, orientSpace, orientSpace,
      Matrix.mulVec_mulVec, mul_eq_one_comm.mp hO, Matrix.one_mulVec] at hx
    exact hx
  · have hm : (normalEnd A N).Isometric (B.rotate hO hε) :=
      ⟨_, _, (normal_link_end N).compose U, normal_cancels N he hf'⟩
    exact (Compact.isometric_iff.mp hm).trans (B.rotate_moments hO hε)

theorem First.nonzero {m : ListPair} (h : First m n) : m ≠ 0 := by
  rintro rfl
  exact h.1.elim (fun f => f rfl) (fun f => f rfl)

theorem Bare.first (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) (hf : First A.moments n) :
    First B.moments n := by
  obtain ⟨ε, hε, ht⟩ := T.stationary (mt T.zero_iff.mpr hf.nonzero)
  obtain ⟨_, _, _, _, _, N, he⟩ := T.match_origin hε ht
  have h := normal_first N hf
  rw [he, action_first (T.frame_data hε ht).2 hε] at h
  exact h

theorem Bare.first_iff (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) (n : ℕ) :
    First A.moments n ↔ First B.moments n :=
  ⟨T.first, (T.reverse inner_stable).first⟩

theorem Bare.centered_origin (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hn : B.moments ≠ 0) (ha : Centered A.moments) (hb : Centered B.moments) :
    Origin A B Φ 0 := by
  obtain ⟨ε, hε, ht⟩ := T.stationary hn
  obtain ⟨v, hv, _, _, _, N, he⟩ := T.match_origin hε ht
  have hc : Centered (normalEnd A N).moments := by
    rw [he, action_centered B.admissible (T.frame_data hε ht).2 hε]
    exact hb
  rwa [normal_displacement N (mt T.zero_iff.mp hn) ha hc] at hv

namespace Compact

/-- An origin at which a genuine spacetime chart is centered.
No frame or orientation is prescribed for the target. -/
def IsCenter (A : Compact) (v : Point) : Prop :=
  ∃ (B : Compact) (Φ Ψ : Transform), Bare innerEnd innerEnd A.metric B.metric Φ Ψ ∧
    Centered B.moments ∧ Origin A B Φ v

theorem realize_center (hf : First A.moments n)
    (hc : IsCentered A.moments.1 A.moments.2 n (WithLp.toLp 2 v)) :
    ∃ (B : Compact) (Φ Ψ : Transform), Link innerEnd innerEnd A.metric B.metric Φ Ψ ∧
      frame Φ = 1 ∧ Centered B.moments ∧ Origin A B Φ v := by
  obtain ⟨κ, F, L, N, _⟩ := A.full.normal_solution v
  have h := N.change
  have T := (normal_link_end N).reverse inner_stable inner_stable
  refine ⟨normalEnd A N, _, _, T, frame_identity ?_, (normal_centered N hf).mpr hc, κ,
    N.radius.2.1, N.radius.1.differentiableAt, N.radius.pd_origin, ?_⟩
  · rw [pointed_rise h.inverse_vertex]
    exact h.inverse_frame
  · rw [pointed_rise h.inverse_vertex]
    filter_upwards [h.symm.punctured.eventually
      (N.defining_eq.filter_mono nhdsWithin_le_nhds), h.right.filter_mono nhdsWithin_le_nhds]
      with x hx hy
    change F (L x) = x at hy
    change radS (L x) = _
    rw [← hx, hy, defining]

theorem center_iff (hf : First A.moments n) :
    A.IsCenter v ↔ IsCentered A.moments.1 A.moments.2 n (WithLp.toLp 2 v) := by
  constructor
  · rintro ⟨B, Φ, Ψ, T, hb, hv⟩
    obtain ⟨ε, hε, ht⟩ := T.stationary (mt T.zero_iff.mpr hf.nonzero)
    obtain ⟨w, hw, _, _, _, N, he⟩ := T.match_origin hε ht
    rw [hv.unique hw, ← normal_centered N hf, he,
      action_centered B.admissible (T.frame_data hε ht).2 hε]
    exact hb
  · intro h
    obtain ⟨B, Φ, Ψ, T, _, hc, hv⟩ := realize_center hf h
    exact ⟨B, Φ, Ψ, T.bare, hc, hv⟩

theorem unique_center (h : A.moments ≠ 0) : ∃! v, A.IsCenter v := by
  obtain ⟨n, hf⟩ := first_exists h A.admissible
  obtain ⟨v, hv, hu⟩ := center_unique A.admissible hf
  refine ⟨WithLp.ofLp v, (center_iff hf).mpr hv, fun w hw => ?_⟩
  exact congrArg WithLp.ofLp (hu _ ((center_iff hf).mp hw))

theorem centered_at_zero (h : A.moments ≠ 0) : A.IsCenter 0 ↔ Centered A.moments := by
  obtain ⟨n, hf⟩ := first_exists h A.admissible
  rw [center_iff hf]
  constructor
  · intro hc k hk
    rw [first_unique hk hf]
    exact hc
  · exact fun hc => hc n hf

end Compact

end

end StationaryEnds.Punctured
