module

public import StationaryEnds.RiemannianAppendix.TorusCharacters

/-!
# Matching circle maps along a physical torus

When the windings agree, a real phase correction from the common
torus extends by Tietze. The adjusted maps glue on the two closed
pieces. No smoothness of the given maps is needed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

variable {X : Type*} [MetricSpace X] {S T U : Set X} {A B : Torus}

/-- Circle-valued map continuous on the specified region. -/
structure PhaseField (S : Set X) where
  f : X → Circle
  cont : ContinuousOn f S

def PhaseField.scale (F : PhaseField S) (a : ℤ) : PhaseField S :=
  ⟨fun x => a • F.f x, F.cont.const_smul a⟩

def PhaseField.restrict (F : PhaseField S) (h : T ⊆ S) : PhaseField T :=
  ⟨F.f,F.cont.mono h⟩

theorem PhaseField.paste (F : PhaseField S) (G : PhaseField T)
    (hS : IsClosed S) (hT : IsClosed T) (he : EqOn F.f G.f (S ∩ T)) :
    ∃ H : PhaseField (S ∪ T), EqOn H.f F.f S ∧ EqOn H.f G.f T := by
  classical
  have hl := S.piecewise_eqOn F.f G.f
  have hr : EqOn (S.piecewise F.f G.f) G.f T := by
    intro x hx
    by_cases h : x ∈ S
    · exact (hl h).trans (he ⟨h,hx⟩)
    exact S.piecewise_eqOn_compl _ _ h
  exact ⟨⟨_,(F.cont.congr hl).union_of_isClosed (G.cont.congr hr) hS hT⟩,hl,hr⟩

/-- An intrinsic torus realized as a subset of the original end. -/
structure Boundary (X : Type*) [MetricSpace X] (A : Torus) where
  e : A.T → X
  continuous : Continuous e
  inj : Function.Injective e
  frame : A.Frame

namespace Boundary

variable (b : Boundary X A)

def pull (F : PhaseField S) (h : range b.e ⊆ S) : C(A.T,Circle) :=
  ⟨_,F.cont.comp_continuous b.continuous (fun x => h (mem_range_self x))⟩

def period (F : PhaseField S) (h : range b.e ⊆ S) (γ : RectLoop A.T) := winding (b.pull F h) γ

theorem period_congr {F : PhaseField S} {G : PhaseField T}
    {hf : range b.e ⊆ S} {hg : range b.e ⊆ T}
    (he : EqOn F.f G.f (range b.e)) (γ : RectLoop A.T) :
    b.period F hf γ = b.period G hg γ := by
  have h : b.pull F hf = b.pull G hg := ContinuousMap.ext (fun x => he (mem_range_self x))
  rw [period,period,h]

theorem period_scale (F : PhaseField S) (h : range b.e ⊆ S) (γ : RectLoop A.T) (a : ℤ) :
    b.period (F.scale a) h γ = a * b.period F h γ := by
  have he : b.pull (F.scale a) h = a • b.pull F h := by ext; rfl
  rw [period,he,winding_mul]
  rfl

theorem character (F : PhaseField S) (h : range b.e ⊆ S) :
    ∃ m : Slope →ₗ[ℚ] ℚ, ∀ γ, (b.period F h γ : ℚ) = m (A.cls γ) :=
  b.frame.character (b.pull F h)

/-- Gluing changes no winding on either side and leaves the old map
pointwise fixed. -/
theorem glue (F : PhaseField S) (G : PhaseField T)
    (hS : IsClosed S) (hT : IsClosed T) (he : range b.e = S ∩ T)
    (hf : range b.e ⊆ S) (hg : range b.e ⊆ T)
    (h : ∀ γ, b.period F hf γ = b.period G hg γ) :
    ∃ H : PhaseField (S ∪ T), EqOn H.f F.f S ∧
      ∃ u : C(X,ℝ), ∀ x ∈ T, H.f x = G.f x + (u x : Circle) := by
  have h₀ : ∀ γ, winding (b.pull F hf - b.pull G hg) γ = 0 := fun γ => by
    rw [winding_sub]
    exact sub_eq_zero.mpr (h γ)
  obtain ⟨v,hv⟩ := b.frame.lift _ h₀
  obtain ⟨u,hu⟩ := v.exists_extension' (b.continuous.isClosedEmbedding b.inj)
  let G' : PhaseField T := ⟨fun x => G.f x + (u x : Circle),
    G.cont.add (phase u).continuous.continuousOn⟩
  have h' : EqOn F.f G'.f (S ∩ T) := by
    rw [← he]
    rintro _ ⟨p,rfl⟩
    have h₁ : F.f (b.e p) - G.f (b.e p) = (v p : Circle) := DFunLike.congr_fun hv p
    have h₂ : u (b.e p) = v p := congrFun hu p
    change F.f (b.e p) = G.f (b.e p) + (u (b.e p) : Circle)
    rw [h₂,← h₁,add_sub_cancel]
  obtain ⟨H,hl,hr⟩ := F.paste G' hS hT h'
  exact ⟨H,hl,u,fun _ h => hr h⟩

/-- Comparison of the intrinsic metrics of a cut used in two
consecutive pieces, in the common units of the cut itself. -/
structure Match (c : Boundary X B) where
  ι : A.T ≃ᵢ B.T
  same : ∀ x, c.e (ι x) = b.e x

namespace Match

variable {b} {c : Boundary X B} (m : b.Match c)

def post (γ : RectLoop A.T) := γ.post m.ι.isometry.lipschitzWith.lipschitzOnWith (subset_univ _)

theorem short (γ : RectLoop A.T) : (m.post γ).length ≤ γ.length := by
  simpa [post] using γ.post_length m.ι.isometry.lipschitzWith.lipschitzOnWith (subset_univ _)

theorem nonzero (γ : RectLoop A.T) (h : A.cls γ ≠ 0) : B.cls (m.post γ) ≠ 0 := by
  obtain ⟨f,hf⟩ := b.frame.detect γ h
  let g := f.comp ⟨_,m.ι.symm.continuous⟩
  obtain ⟨k,hk⟩ := c.frame.character g
  have hp : winding g (m.post γ) = winding f γ := by
    refine winding_post γ _ _ g f (fun t _ => ?_)
    exact congrArg f (m.ι.symm_apply_apply _)
  intro hn
  have he := hk (m.post γ)
  rw [hn,map_zero,hp] at he
  exact hf (by exact_mod_cast he)

theorem period_eq (F : PhaseField S) (hf : range b.e ⊆ S) (hg : range c.e ⊆ S)
    (γ : RectLoop A.T) : c.period F hg (m.post γ) = b.period F hf γ := by
  refine winding_post γ _ _ (c.pull F hg) (b.pull F hf) (fun t _ => ?_)
  exact congrArg F.f (m.same _)

end Match
end Boundary
end Cut

end StationaryEnds.RiemannianAppendix
