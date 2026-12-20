module

public import StationaryEnds.Completion.SurfaceMotion
public import StationaryEnds.Completion.SurfaceVariation

/-!
# Commutation from a vanishing bracket

Along any orbit on which the bracket vanishes the second field
solves the variational equation of the first. Uniqueness identifies
the two orders of flow. No bracket hypothesis away from the chosen
orbits is used.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open scoped NNReal
open Evolutions

namespace Lift.Motion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : E → E} {z : ℝ → E} {s T : ℝ}

theorem forward_deriv (m : Motion f) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hz : HasDerivAt z (g (z s)) s)
    (hbr : ∀ t, fderiv ℝ g (m.run (z s) t) (f (m.run (z s) t)) =
      fderiv ℝ f (m.run (z s) t) (g (m.run (z s) t))) (hT : 0 ≤ T) :
    HasDerivAt (fun r => m.run (z r) T) (g (m.run (z s) T)) s := by
  let F : C(E,E) := ⟨f,hf.continuous⟩
  let y : ℝ → C(Icc 0 T,E) := fun r => ⟨fun t => m.run (z r) t,
    (m.along _).comp continuous_subtype_val⟩
  let v := g ∘ m.run (z s)
  have hv : Continuous v := hg.continuous.comp (m.along _)
  let d : C(Icc 0 T,E) := ⟨fun t => v t.val,hv.comp continuous_subtype_val⟩
  have he (r) : y r - primitive hT (F.comp (y r)) = constantPath (Icc 0 T) E (z r) := by
    have hl := trajectory hT (m.along (z r)) (f := F.comp (y r))
      (fun t => m.solve _ _)
    rw [m.zero] at hl
    exact hl
  have hd : d - primitive hT (differential F hf (y s) d) =
      constantPath (Icc 0 T) E (g (z s)) := by
    have hw (t : Icc 0 T) :
        HasDerivAt v (differential F hf (y s) d t) t.val := by
      have hh := (hg.differentiable one_ne_zero (m.run (z s) t.val)).hasFDerivAt.comp_hasDerivAt
        t.val (m.solve _ _)
      rw [hbr] at hh
      exact hh
    have hl := trajectory hT hv hw
    have h₀ : v 0 = g (z s) := by simp [v,m.zero]
    rw [h₀] at hl
    exact hl
  obtain ⟨_,hl⟩ := m.lip
  have hu := derive_solution hT (f := F) hf hl he hd hz
  exact (ContinuousMap.evalCLM ℝ (M := E) (⟨T,right_mem_Icc.mpr hT⟩ :
    Icc 0 T)).hasFDerivAt.comp_hasDerivAt s hu

theorem push (m : Motion f) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hz : HasDerivAt z (g (z s)) s)
    (hbr : ∀ t, fderiv ℝ g (m.run (z s) t) (f (m.run (z s) t)) =
      fderiv ℝ f (m.run (z s) t) (g (m.run (z s) t))) (T : ℝ) :
    HasDerivAt (fun r => m.run (z r) T) (g (m.run (z s) T)) s := by
  rcases le_total 0 T with hT|hT
  · exact m.forward_deriv hf hg hz hbr hT
  have hb (t) : fderiv ℝ g (m.reverse.run (z s) t) ((-f) (m.reverse.run (z s) t)) =
      fderiv ℝ (-f) (m.reverse.run (z s) t) (g (m.reverse.run (z s) t)) := by
    simp only [reverse,Pi.neg_apply,map_neg,fderiv_neg,neg_apply,hbr]
  simpa only [reverse,neg_neg] using
    m.reverse.forward_deriv hf.neg hg hz hb (neg_nonneg.mpr hT)

theorem commute (m : Motion f) (n : Motion g) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p : E}
    (hbr : ∀ s t, let q := m.run (n.run p s) t
                  fderiv ℝ g q (f q) = fderiv ℝ f q (g q)) (s t : ℝ) :
    m.run (n.run p s) t = n.run (m.run p t) s := by
  obtain ⟨_,hl⟩ := n.lip
  exact congrFun (unique (u := fun s => m.run (n.run p s) t) hl
    (fun s => m.push hf hg (n.solve p s) (hbr s) t) (n.solve _) (by simp [n.zero])) s

end Lift.Motion

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
