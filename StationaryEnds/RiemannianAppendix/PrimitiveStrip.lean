module

public import StationaryEnds.RiemannianAppendix.PrimitiveTransport

/-!
# Local coordinates from an immersed curve in the zero level

The horizontal coordinate is the level itself. Projection along
the transverse trajectories recovers the original curve. These
two identities imply full rank everywhere on the parameter plane.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive

variable {F : Plane → ℝ} {γ : ℝ → Plane}

/-- A twice differentiable immersion in the zero level. -/
structure RegularLine (F : Plane → ℝ) (γ : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ 2 γ
  immersion : ∀ t, deriv γ t ≠ 0
  level : ∀ t, F (γ t) = 0

namespace Transport

variable (T : Transport F)

def strip (γ : ℝ → Plane) (z : Plane) := T.G (γ z.2) z.1

theorem first (γ : ℝ → Plane) (z : Plane) : F (T.strip γ z) = z.1 := T.arrive _ _

theorem trace (hγ : RegularLine F γ) (t : ℝ) : T.strip γ (0,t) = γ t := by
  change T.G (γ t) 0 = γ t
  rw [← hγ.level t,T.identity]

theorem second (hγ : RegularLine F γ) (z : Plane) : T.G (T.strip γ z) 0 = γ z.2 := by
  rw [strip,T.compose]
  exact T.trace hγ _

theorem strip_smooth (hγ : RegularLine F γ) : ContDiff ℝ 2 (T.strip γ) :=
  T.smooth.comp ((hγ.smooth.comp contDiff_snd).prodMk contDiff_fst)

theorem strip_regular (hF : ContDiff ℝ 2 F) (hγ : RegularLine F γ) (z : Plane) :
    Function.Injective (fderiv ℝ (T.strip γ) z) := by
  have hd := ((T.strip_smooth hγ).differentiable (by simp) z).hasFDerivAt
  have ha := ((hF.differentiable (by simp)) _).hasFDerivAt.comp z hd
  have he : F ∘ T.strip γ = Prod.fst := funext (T.first γ)
  rw [he] at ha
  have hb := ((T.retract_smooth.differentiable (by simp)) _).hasFDerivAt.comp z hd
  have he' : (fun x => T.G x 0) ∘ T.strip γ = γ ∘ Prod.snd := funext (T.second hγ)
  rw [he'] at hb
  have hk := ((hγ.smooth.differentiable (by simp)) z.2).hasDerivAt.hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv₁ := DFunLike.congr_fun (ha.unique (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt) v
  have hv₂ := DFunLike.congr_fun (hb.unique hk) v
  rw [ContinuousLinearMap.comp_apply,hv,map_zero] at hv₁ hv₂
  change (0:Plane) = v.2 • deriv γ z.2 at hv₂
  exact Prod.ext hv₁.symm ((smul_eq_zero.mp hv₂.symm).resolve_right (hγ.immersion _))


include T in
theorem orbit_open (hF : ContDiff ℝ 2 F) (hγ : RegularLine F γ)
    {x : Plane} (hx : x ∈ range γ) :
    range γ ∈ 𝓝[{p | F p = 0}] x := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨G,_,_,he⟩ := local_inverse (T.strip_smooth hγ) (T.strip_regular hF hγ (0,t))
  rw [T.trace hγ] at he
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,self_mem_nhdsWithin] with y hy hy'
  have hz : (G y).1 = 0 := (T.first γ _).symm.trans ((congrArg F hy).trans hy')
  refine ⟨(G y).2,?_⟩
  exact (T.trace hγ _).symm.trans (by rw [← hz]; exact hy)

theorem strip_bijective (hγ : RegularLine F γ) (hi : Function.Injective γ)
    (hs : ∀ x, F x = 0 → x ∈ range γ) : Function.Bijective (T.strip γ) := by
  constructor
  · intro z w he
    exact Prod.ext ((T.first γ z).symm.trans ((congrArg F he).trans (T.first γ w)))
      (hi ((T.second hγ z).symm.trans ((congrArg (fun x => T.G x 0) he).trans (T.second hγ w))))
  intro x
  obtain ⟨t,ht⟩ := hs _ (T.arrive x 0)
  exact ⟨(F x,t),by change T.G (γ t) (F x) = x; rw [ht,T.compose,T.identity]⟩

end Transport
end Cut.Primitive

end StationaryEnds.RiemannianAppendix
