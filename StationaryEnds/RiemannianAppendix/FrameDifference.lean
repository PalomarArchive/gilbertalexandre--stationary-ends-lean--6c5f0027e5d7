module

public import StationaryEnds.RiemannianAppendix.FrameOneForm
public import StationaryEnds.RiemannianAppendix.SurfacePolar

/-!
# The global difference of tangent connection forms

A fixed ambient direction gives local frames in both metrics.
On every overlap their changes of frame are the same rotation.
Consequently the difference is independent of the direction and
defines one smooth ambient form along the regular level.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection Blowdown

namespace Cut.Surface

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {x : E3} {N : E3 → E3} {Q P : Frame}

def lift (g : E3 → Bil3) (Q : Frame) : Frame := fun y => polar (g y) (Q y)

def difference (Q : Frame) : Stokes.Form E3 :=
  connection C (lift g Q) - connection Round.flatConn Q

def transgression (N : E3 → E3) : Stokes.Form E3 := fun y =>
  difference C (reference N (seed (N y))) y

theorem difference_smooth (hQ : ContDiffAt ℝ ∞ Q x) (hr : Reference (N x) (Q x)) :
    ContDiffAt ℝ ∞ (difference C Q) x :=
  (form_smooth C (polar_smooth C hr hQ)).sub (form_smooth Round.flatConn hQ)

theorem independent (hQ : ContDiffAt ℝ ∞ Q x) (hP : ContDiffAt ℝ ∞ P x)
    (hq : ∀ᶠ y in 𝓝 x, Reference (N y) (Q y)) (hp : ∀ᶠ y in 𝓝 x, Reference (N y) (P y)) :
    difference C P x = difference C Q x := by
  let c := fun y => ⟪first Q y,first P y⟫
  let s := fun y => ⟪second Q y,first P y⟫
  have hc : DifferentiableAt ℝ c x :=
    (hQ.fst.inner ℝ hP.fst).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ s x :=
    (hQ.snd.inner ℝ hP.fst).differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 x, c y^2+s y^2 = 1 ∧ P y = turn (Q y) (c y) (s y) :=
    (hq.and hp).mono fun _ h => h.1.switch h.2
  have hl : ∀ᶠ y in 𝓝 x, lift g P y = turn (lift g Q y) (c y) (s y) := by
    filter_upwards [he] with y hy
    unfold lift
    rw [hy.2,polar_turn C y _ hy.1]
  have hg : DifferentiableAt ℝ (lift g Q) x :=
    (polar_smooth C hq.self_of_nhds hQ).differentiableAt (by simp)
  ext v
  have h₁ := connection_turn C hg (hq.mono fun y h => h.polar_ortho C y)
    hc hs he.self_of_nhds.1 hl v
  have h₂ := connection_turn Round.flatConn (hQ.differentiableAt (by simp))
    (hq.mono fun _ h => h.toOrtho) hc hs he.self_of_nhds.1 (he.mono fun _ h => h.2) v
  simp only [difference,Pi.sub_apply,sub_apply,h₁,h₂]
  ring


variable (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y ∧ ‖N y‖ = 1) {c : E3}

include hn

theorem project_continuous (c : E3) : ContinuousAt (fun y => project N y c) x :=
    continuousAt_const.sub ((((continuousAt_const (y := c)).inner (𝕜 := ℝ)
      hn.self_of_nhds.1.continuousAt)).smul hn.self_of_nhds.1.continuousAt)

theorem reference_near (hc : project N x c ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (reference N c) y ∧ Reference (N y) (reference N c y) := by
  filter_upwards [hn,(project_continuous hn c).eventually_ne hc] with y hy hy'
  exact ⟨reference_smooth hy.1 hy',reference_basis hy.2 hy'⟩

theorem transgression_eq (hx : project N x c ≠ 0) :
    transgression C N x = difference C (reference N c) x := by
  have h := reference_near hn hx
  have h' := reference_near hn (seed_ne N x)
  exact independent C h.self_of_nhds.1 h'.self_of_nhds.1
    (h.mono fun _ h => h.2) (h'.mono fun _ h => h.2)

theorem transgression_local (hx : project N x c ≠ 0) :
    transgression C N =ᶠ[𝓝 x] difference C (reference N c) := by
  filter_upwards [hn.eventually_nhds,(project_continuous hn c).eventually_ne hx] with y hy hy'
  exact transgression_eq C hy hy'


theorem transgression_smooth :
    ContDiffAt ℝ ∞ (transgression C N) x := by
  have h := (reference_near hn (seed_ne N x)).self_of_nhds
  exact (difference_smooth C h.1 h.2).congr_of_eventuallyEq
    (transgression_local C hn (seed_ne N x))

end Cut.Surface

end StationaryEnds.RiemannianAppendix
