module

public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# Complete Lipschitz motions

Solutions on compact time intervals agree by uniqueness. Forward and
backward extensions combine to give a global action of the real line
even when the field is only once continuously differentiable.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open scoped NNReal
open Evolutions

namespace Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {K : ℝ≥0}

theorem unique (h : LipschitzWith K f) {u v : ℝ → E}
    (hu : ∀ t, HasDerivAt u (f (u t)) t) (hv : ∀ t, HasDerivAt v (f (v t)) t)
    (he : u 0 = v 0) : u = v :=
  ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => f)
    (fun _ => h.lipschitzOnWith) (fun t => ⟨hu t,trivial⟩) (fun t => ⟨hv t,trivial⟩) he

theorem unique_forward (h : LipschitzWith K f) {u v : ℝ → E} {T : ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (f (v t)) t)
    (he : u 0 = v 0) : EqOn u v (Icc 0 T) :=
  ODE_solution_unique (v := fun _ => f) (fun _ => h)
    (fun _ ht => (hu _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hu _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => (hv _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hv _ (Ico_subset_Icc_self ht)).hasDerivWithinAt) he

variable [CompleteSpace E]

theorem forward (h : LipschitzWith K f) (p : E) :
    ∃ y : ℝ → E, y 0 = p ∧ ∀ t, 0 ≤ t → HasDerivWithinAt y (f (y t)) (Ici 0) t := by
  have he (T : ℝ) : ∃ y : ℝ → E, y 0 = p ∧
      ∀ t ∈ Icc 0 (max 1 T), HasDerivAt y (f (y t)) t := by
    refine exists_solution (zero_le_one.trans (le_max_left _ T)) K p
      (fun _ => f) (h.continuous.comp continuous_snd) K.coe_nonneg ?_
    intro _ _ x y
    simpa only [dist_eq_norm] using h.dist_le_mul x y
  choose z hz hd using he
  refine ⟨fun t => z t t,hz 0,fun t ht => ?_⟩
  have heq : (fun s => z s s) =ᶠ[𝓝[Ici 0] t] z (t+1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show t < t+1 by linarith))] with s hs hs'
    exact unique_forward (T := s) h
      (fun u hu => hd s u ⟨hu.1,hu.2.trans (le_max_right _ _)⟩)
      (fun u hu => hd (t+1) u ⟨hu.1,(hu.2.trans (le_of_lt hs')).trans (le_max_right _ _)⟩)
      ((hz s).trans (hz (t+1)).symm) (right_mem_Icc.mpr hs)
  have hm := hd (t+1) t ⟨ht,le_max_of_le_right (by linarith)⟩
  have ht' := heq.eq_of_nhdsWithin (show t ∈ Ici 0 from ht)
  exact (hm.hasDerivWithinAt.congr_of_eventuallyEq heq ht').congr_deriv (congrArg f ht'.symm)

theorem solution (h : LipschitzWith K f) (p : E) :
    ∃ y : ℝ → E, y 0 = p ∧ ∀ t, HasDerivAt y (f (y t)) t := by
  obtain ⟨u,hu,du⟩ := forward h p
  obtain ⟨v,hv,dv⟩ := forward h.neg p
  let y := fun t : ℝ => if 0 ≤ t then u t else v (-t)
  have hy : y 0 = p := by simp [y,hu]
  have ru (t) (ht : 0 ≤ t) : y t = u t := ite_eq_left ht
  have rv (t) (ht : t ≤ 0) : y t = v (-t) := by
    rcases ht.eq_or_lt with e|e
    · simp [e,hy,hv]
    exact ite_eq_right (not_le.mpr e)
  have dr (t) (ht : 0 ≤ t) : HasDerivWithinAt y (f (y t)) (Ici 0) t :=
    ((du t ht).congr_of_mem ru ht).congr_deriv (congrArg f (ru t ht).symm)
  have dl (t) (ht : t ≤ 0) : HasDerivWithinAt y (f (y t)) (Iic 0) t := by
    have hd := (dv (-t) (neg_nonneg.mpr ht)).scomp t
      (hasDerivAt_id' t).neg.hasDerivWithinAt
      (show MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) from fun _ hs => neg_nonneg.mpr hs)
    apply (hd.congr_of_mem rv ht).congr_deriv
    simp [rv t ht]
  refine ⟨y,hy,fun t => ?_⟩
  rcases lt_trichotomy t 0 with e|rfl|e
  · exact (dl _ e.le).hasDerivAt (ge_mem_nhds e)
  · simpa using (dl 0 le_rfl).union (dr 0 le_rfl)
  · exact (dr _ e.le).hasDerivAt (le_mem_nhds e)

/-- Complete evolution of a globally Lipschitz autonomous field. -/
structure Motion (f : E → E) where
  run : E → ℝ → E
  zero : ∀ p, run p 0 = p
  solve : ∀ p t, HasDerivAt (run p) (f (run p t)) t
  lip : ∃ K, LipschitzWith K f

theorem exists_motion (h : LipschitzWith K f) : Nonempty (Motion f) := by
  choose y hy dy using solution h
  exact ⟨y,hy,dy,K,h⟩

omit [CompleteSpace E]

namespace Motion

variable (m : Motion f)

theorem along (p : E) : Continuous (m.run p) :=
  continuous_iff_continuousAt.mpr fun t => (m.solve p t).continuousAt

theorem add (p : E) (s t : ℝ) : m.run (m.run p s) t = m.run p (s+t) := by
  obtain ⟨_,h⟩ := m.lip
  refine congrFun (unique (u := m.run (m.run p s)) (v := fun r => m.run p (s+r))
    h (m.solve _) ?_ (by simp [m.zero])) t
  intro r
  simpa [Function.comp_def] using (m.solve p (s+r)).scomp r ((hasDerivAt_id' r).const_add s)

def reverse : Motion (-f) where
  run p t := m.run p (-t)
  zero p := by simp [m.zero]
  solve p t := by
    simpa [Function.comp_def] using (m.solve p (-t)).scomp t (hasDerivAt_id' t).neg
  lip := m.lip.imp fun _ h => h.neg

end Motion

end Lift

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
