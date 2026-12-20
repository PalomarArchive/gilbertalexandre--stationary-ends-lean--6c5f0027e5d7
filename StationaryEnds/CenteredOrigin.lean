module

public import StationaryEnds.CenteredAction
public import StationaryEnds.StationaryReduction

/-!
# Centering a spacetime germ by an analytic chart change

The center is realized by an actual pullback of the vacuum metric and
its section. Normalization keeps the marked frame and leaves the least
occupied rank unchanged.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open CoordinateHansen Full4D XSpace

variable {A B : Compact} {F L : Maps} {κ : Point → ℝ} {v : Point} {n : ℕ}

theorem normal_vacuum (N : Normalization A.g A.Ω v κ F L) :
    let H := (normalized A κ F).metric (pullForm F A.α)
    ∀ᶠ x in puncture, ∀ i j, ricci H (fun p => (H p)⁻¹) i j (slice x) = 0 := by
  have H := normal_link N
  have hsrc := compact_metricC3 N.chart (N.analytic A.mass) (N.analytic A.current)
    ((normal_primitive N).mono fun _ h => h.1)
  have h := slice_tendsto puncture
  filter_upwards [hsrc, h.eventually H.smooth, h.eventually (inner_stable H.metric),
    h.eventually (H.sends.eventually A.metricC3), N.change.punctured.eventually A.vacuum]
    with x hg hd he ht hv
  refine vacuum_pullback hg ht (hd.of_le (by simp)) he ?_
  rw [rise_slice]
  exact hv

def normalEnd (A : Compact) (N : Normalization A.g A.Ω v κ F L) : Compact where
  Ω := radS
  g := normalMetric A.g κ F
  M := normalPotential A.M κ F
  J := normalPotential A.J κ F
  α := pullForm F A.α
  chart := N.chart
  mass := N.analytic A.mass
  current := N.analytic A.current
  primitive := normal_primitive N
  vacuum := normal_vacuum N

theorem normal_link_end (N : Normalization A.g A.Ω v κ F L) :
    Link innerEnd innerEnd (normalEnd A N).metric A.metric (rise F) (rise L) :=
  normal_link N

theorem normal_fixed (N : Normalization A.g A.Ω 0 κ F L) :
    (normalEnd A N).moments = A.moments :=
  Prod.ext (N.fixed A.chart A.mass) (N.fixed A.chart A.current)

theorem normal_leading (N : Normalization A.g A.Ω v κ F L)
    (hl : ∀ k < n, A.moments.1 k = 0 ∧ A.moments.2 k = 0) :
    (normalEnd A N).moments.1 n = A.moments.1 n ∧
    (normalEnd A N).moments.2 n = A.moments.2 n :=
  ⟨N.least A.chart A.mass (fun k hk => (hl k hk).1),
    N.least A.chart A.current (fun k hk => (hl k hk).2)⟩

theorem normal_first (N : Normalization A.g A.Ω v κ F L) (hf : First A.moments n) :
    First (normalEnd A N).moments n := by
  constructor
  · rw [(normal_leading N hf.2).1, (normal_leading N hf.2).2]
    exact hf.1
  · intro k hk
    obtain ⟨hm, hj⟩ := normal_leading (n := k) N (fun j hj => hf.2 j (hj.trans hk))
    rw [hm, hj]
    exact hf.2 k hk

theorem normal_centered (N : Normalization A.g A.Ω v κ F L) (hf : First A.moments n) :
    Centered (normalEnd A N).moments ↔
    IsCentered A.moments.1 A.moments.2 n (WithLp.toLp 2 v) := by
  have he := N.centered_iff (n := n) A.full.toCompletion hf.2
  constructor
  · intro h
    exact he.mp (h n (normal_first N hf))
  · intro h k hk
    rw [first_unique hk (normal_first N hf)]
    exact he.mpr h

theorem normal_displacement (N : Normalization A.g A.Ω v κ F L)
    (hne : A.moments ≠ 0) (ha : Centered A.moments)
    (hn : Centered (normalEnd A N).moments) : v = 0 := by
  obtain ⟨k, hk⟩ := first_exists hne A.admissible
  have hv := (normal_centered N hk).mp hn
  have he := (center_unique A.admissible hk).unique hv (ha k hk)
  exact congrArg WithLp.ofLp he

theorem normal_preserves_center (N : Normalization A.g A.Ω v κ F L)
    (ha : Centered A.moments) (hn : Centered (normalEnd A N).moments) :
    (normalEnd A N).moments = A.moments := by
  by_cases he : A.moments = 0
  · rw [he]
    exact (normal_link_end N).bare.zero_iff.mpr he
  · have hv := normal_displacement N he ha hn
    subst v
    exact normal_fixed N

theorem Compact.centered_normalization (A : Compact) :
    ∃ (v : Point) (κ : Point → ℝ) (F L : Maps) (N : Normalization A.g A.Ω v κ F L),
      Centered (normalEnd A N).moments := by
  by_cases he : A.moments = 0
  · obtain ⟨κ, F, L, N, _⟩ := A.full.normal_solution 0
    exact ⟨_, _, _, _, N, by rw [normal_fixed N, he]; exact centered_zero⟩
  · obtain ⟨n, h⟩ := first_exists he A.admissible
    obtain ⟨v, hv, _⟩ := center_unique A.admissible h
    obtain ⟨κ, F, L, N, _⟩ := A.full.normal_solution (WithLp.ofLp v)
    exact ⟨_, _, _, _, N, (normal_centered N h).mpr hv⟩

variable {Φ Ψ : Transform} {σ : Point → ℝ}

theorem pointed_rise (h : F 0 = 0) : pointed (rise F) = F := by
  ext x i
  by_cases hx : x = 0
  · simp [hx, pointed_zero, h]
  · simp [pointed, Function.update_of_ne hx, project3, rise_slice, spat_slice]

theorem pointed_comp_rise (T : Change F L) (Φ : Transform) :
    pointed (Φ ∘ rise F) =ᶠ[𝓝 (0 : Point)] pointed Φ ∘ F := by
  refine Comparison.fill_eq ?_ (by simp [pointed_zero, T.vertex])
  filter_upwards [pointed_eq (Φ ∘ rise F), T.punctured.eventually (pointed_eq Φ)]
    with x h₁ h₂
  rw [h₁, Function.comp_apply, h₂, project3, Function.comp_apply, rise_slice]
  rfl

theorem normal_cancels (N : Normalization A.g A.Ω (fun i => pd i σ 0) κ F L)
    (he : Comparison.Extension A.g A.Ω B.g B.Ω (pointed Φ) σ)
    (hf : HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) 0) :
    Preserves (normalEnd A N) B (Φ ∘ rise F) := by
  have hF := N.change
  have heq := pointed_comp_rise hF Φ
  have hσ : HasFDerivAt σ (fderiv ℝ σ 0) 0 := (he.scale.differentiableAt (by simp)).hasFDerivAt
  have hκ : HasFDerivAt κ (fderiv ℝ σ 0) 0 := by
    have hh : fderiv ℝ κ 0 = fderiv ℝ σ 0 := by
      ext y
      rw [N.radius.2.2.1, fderiv_apply_eq_sum_pd]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hh]
    exact N.radius.1.differentiableAt.hasFDerivAt
  refine ⟨?_, (σ - κ) ∘ F, by simp [hF.vertex, he.value, N.radius.2.1], ?_, ?_⟩
  · have hi : HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) (F 0) := by
      rwa [hF.vertex]
    exact (hi.comp 0 hF.frame).congr_of_eventuallyEq heq
  · have hd : HasFDerivAt (σ - κ) (0 : Point →L[ℝ] ℝ) (F 0) := by
      rw [hF.vertex]
      simpa only [sub_self] using hσ.sub hκ
    simpa only [ContinuousLinearMap.zero_comp] using hd.comp 0 hF.frame
  · filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hF.punctured.eventually
      (he.factors.filter_mono nhdsWithin_le_nhds),
      N.defining_eq.filter_mono nhdsWithin_le_nhds] with x hx hu hv
    change B.Ω (pointed (Φ ∘ rise F) x) = _ * radS x
    rw [hx, Function.comp_apply, hu, ← hv, defining, Function.comp_apply, Pi.sub_apply,
      Real.exp_sub, ← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem Link.common_frame (T : Link innerEnd innerEnd A.metric B.metric Φ Ψ)
    (ha : Centered A.moments) (hb : Centered B.moments)
    (hf : HasFDerivAt (pointed Φ) (ContinuousLinearMap.id ℝ Point) 0) :
    A.moments = B.moments := by
  obtain ⟨σ, _, he, _⟩ := T.extension
  obtain ⟨κ, F, L, N, _⟩ := A.full.normal_solution (fun i => pd i σ 0)
  have hm : (normalEnd A N).Isometric B :=
    ⟨_, _, (normal_link_end N).compose T, normal_cancels N he hf⟩
  have heq := Compact.isometric_iff.mp hm
  exact (normal_preserves_center N ha (heq.symm ▸ hb)).symm.trans heq

end

end StationaryEnds.Punctured
