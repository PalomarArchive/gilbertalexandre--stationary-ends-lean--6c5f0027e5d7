module

public import StationaryEnds.Completion.SurfaceCommuting

/-!
# Invariant compact sets for local fields

A cutoff supported where a local field is C¹ gives a global Lipschitz
extension. The invariant-set condition implies that motions from the
compact set stay there for all time. Commutation then only uses the
bracket on the original compact set.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f g : E → E}

/-- A first-order invariant set condition tested on local trajectories. -/
def Stable (S : Set E) (f : E → E) : Prop :=
  ∀ (u : ℝ → E) (t : ℝ), u t ∈ S →
    (∀ᶠ s in 𝓝 t, HasDerivAt u (f (u s)) s) → ∀ᶠ s in 𝓝 t, u s ∈ S

structure Field (S : Set E) (f : E → E) : Prop where
  compact : IsCompact S
  smooth : ∀ p ∈ S, ContDiffAt ℝ 1 f p
  stable : Stable S f

structure Extension (S : Set E) (f : E → E) where
  F : E → E
  smooth : ContDiff ℝ 1 F
  compact : HasCompactSupport F
  agree : ∀ p ∈ S, F =ᶠ[𝓝 p] f
  motion : Motion F
  stays : ∀ p ∈ S, ∀ t, motion.run p t ∈ S

theorem Field.extension [FiniteDimensional ℝ E] (H : Field S f) :
    Nonempty (Extension S f) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hU⟩ := H.compact.exists_cthickening_subset_open
    (isOpen_interior (s := {x | ContDiffAt ℝ 1 f x}))
    (fun x hx => mem_interior_iff_mem_nhds.mpr ((H.smooth x hx).eventually (by simp)))
  obtain ⟨χ,hs,_,hc,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := r) (E := S)) isClosed_cthickening
    (cthickening_subset_thickening' hr (half_lt_self hr) S)
  have hp : tsupport χ ⊆ cthickening r S := by
    rw [tsupport,hc]
    exact closure_thickening_subset_cthickening _ _
  have hk : HasCompactSupport χ :=
    H.compact.cthickening.of_isClosed_subset (isClosed_tsupport _) hp
  let F := χ • f
  have hf : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hs.contDiffAt.smul (show ContDiffAt ℝ 1 f x from interior_subset (hU (hp hx)))
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [F,hy]
  have hd : HasCompactSupport F := hk.smul_right
  have ha (x) (hx : x ∈ S) : F =ᶠ[𝓝 x] f := by
    have hm := mem_nhdsSet_iff_forall.mp
      (cthickening_mem_nhdsSet S (half_pos hr)) x hx
    filter_upwards [hm] with y hy
    simp [F,(he y).mp hy]
  obtain ⟨_,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hd hf one_ne_zero
  obtain ⟨m⟩ := exists_motion hl
  refine ⟨F,hf,hd,ha,m,fun p hp t => ?_⟩
  have hc : IsClosed (m.run p ⁻¹' S) := H.compact.isClosed.preimage (m.along p)
  have ho : IsOpen (m.run p ⁻¹' S) := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    apply H.stable (m.run p) s hs
    filter_upwards [(m.along p).continuousAt.eventually (ha _ hs)] with r hr
    rw [← hr]
    exact m.solve _ _
  have hu := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,by simpa [m.zero] using hp⟩
  exact hu.ge (mem_univ t)

def ZeroBracket (S : Set E) (f g : E → E) : Prop :=
  ∀ p ∈ S, fderiv ℝ g p (f p) = fderiv ℝ f p (g p)

namespace Extension

variable (A : Extension S f) (B : Extension S g) {p : E}

theorem solve (hp : p ∈ S) (t : ℝ) :
    HasDerivAt (A.motion.run p) (f (A.motion.run p t)) t := by
  rw [← (A.agree _ (A.stays p hp t)).self_of_nhds]
  exact A.motion.solve _ _

theorem lip : ∃ K, ∀ p, LipschitzWith K (A.motion.run p) := by
  obtain ⟨M,hM⟩ := A.smooth.continuous.bounded_above_of_compact_support A.compact
  refine ⟨⟨max 0 M,le_max_left _ _⟩,fun p => ?_⟩
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (A.motion.solve p t).differentiableAt)
  intro t
  rw [(A.motion.solve p t).deriv]
  exact (hM _).trans (le_max_right _ _)

variable [CompleteSpace E]

theorem commute (h : ZeroBracket S f g) (hp : p ∈ S) (s t : ℝ) :
    A.motion.run (B.motion.run p s) t = B.motion.run (A.motion.run p t) s := by
  apply A.motion.commute B.motion A.smooth B.smooth _ s t
  intro r u
  have hq := A.stays _ (B.stays _ hp r) u
  dsimp only
  rw [(A.agree _ hq).fderiv_eq,(B.agree _ hq).fderiv_eq,(A.agree _ hq).self_of_nhds,
    (B.agree _ hq).self_of_nhds]
  exact h _ hq

end Extension

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
