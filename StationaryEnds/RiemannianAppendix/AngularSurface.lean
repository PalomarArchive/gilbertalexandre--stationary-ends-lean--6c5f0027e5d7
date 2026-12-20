module

public import StationaryEnds.RiemannianAppendix.ContinuousIntersection
public import StationaryEnds.RiemannianAppendix.BoundaryPeriods
public import StationaryEnds.RiemannianAppendix.TorusCharacters
public import StationaryEnds.RiemannianAppendix.BoundaryCarry

/-!
# Metric tori with canonical homology and area parameters

An angular chart fixes both period coordinates, the actual two
generating loops and the fundamental square for area integration.
Pushing them into a collar computes the inclusion on every loop.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

structure AngularSurface where
  T : Type
  [metric : MetricSpace T]
  e : T ≃ₜ Circle × Circle
  meridian : BoundedVariationOn (fun t : ℝ => e.symm ((t:Circle),0)) (Icc 0 1)
  longitude : BoundedVariationOn (fun t : ℝ => e.symm (0,(t:Circle))) (Icc 0 1)
  density : Plane → ℝ
  regular : Continuous density
  positive : ∀ z, 0 < density z

attribute [instance] AngularSurface.metric

namespace AngularSurface

variable (A : AngularSurface)

instance compact : CompactSpace A.T := A.e.symm.compactSpace

def torus : Torus where
  T := A.T
  cls := windingSlope A.e
  intersection := winding_intersection A.e

def frame : A.torus.Frame where
  e := A.e
  cls _ := rfl
  horizontal := A.meridian
  vertical := A.longitude

variable {P : Type} [MetricSpace P] {K : ℝ} (B : Collar P A.torus K)

def parameter : TorusParameter P where
  φ z := B.ι (A.e.symm (flatTorus.φ z))
  cont := B.lip.continuous.comp (A.e.symm.continuous.comp flatTorus.cont)
  first z := by rw [flatTorus.first]
  second z := by rw [flatTorus.second]
  fibers x y h := flatTorus.fibers x y (A.e.symm.injective ((Function.LeftInverse.injective B.retract) h))
  horizontal := (B.includeLoop A.frame.α).finite
  vertical := (B.includeLoop A.frame.β).finite
  density := A.density
  positive := A.positive
  regular := A.regular

theorem image : range B.ι = range (A.parameter B).φ := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (A.e q).1
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (A.e q).2
    refine ⟨(x,y),congrArg B.ι ?_⟩
    change A.e.symm ((x:Circle),(y:Circle)) = q
    exact (A.e.symm_apply_eq.mpr (Prod.ext hx hy))
  rintro ⟨z,rfl⟩
  exact ⟨A.e.symm (flatTorus.φ z),rfl⟩

theorem inclusion (f : C(P,Circle)) (γ : RectLoop A.torus.T) :
    (winding f (B.includeLoop γ):ℚ) =
      (A.torus.cls γ).1 * winding f (A.parameter B).meridian +
      (A.torus.cls γ).2 * winding f (A.parameter B).longitude := by
  let F : C(A.torus.T,Circle) := f.comp ⟨_,B.lip.continuous⟩
  obtain ⟨m,hm⟩ := A.frame.character F
  have he (α : RectLoop A.torus.T) : (winding f (B.includeLoop α):ℚ) = m (A.torus.cls α) := by
    rw [← hm]
    exact congrArg (fun k : ℤ => (k:ℚ))
      (winding_post α B.lip.lipschitzOnWith (subset_univ _) f F (fun _ _ => rfl))
  change _ = (A.torus.cls γ).1 * (winding f (B.includeLoop A.frame.α):ℚ) +
    (A.torus.cls γ).2 * (winding f (B.includeLoop A.frame.β):ℚ)
  rw [he γ,he A.frame.α,he A.frame.β,A.frame.cls_α,A.frame.cls_β,
    ← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

end AngularSurface

end Cut

end StationaryEnds.RiemannianAppendix
