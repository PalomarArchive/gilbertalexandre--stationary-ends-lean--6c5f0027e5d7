module

public import StationaryEnds.RiemannianAppendix.PrimitiveTangent

/-!
# A primitive period on the zero level

No trajectory can close in the plane. Otherwise its compact range
would be invariant under translation by a nonzero vector. Rescale
the time on this trajectory so that the kernel generator acts by
translation by one.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Primitive

variable {F : Plane → ℝ} {a b : ℤ} {γ : ℝ → Plane}

theorem Frame.noncompact (B : Frame F) (hn : {x | F x = 0}.Nonempty) :
    ¬ IsCompact {x | F x = 0} := by
  intro hc
  let f (x : Plane) := x.1 * B.k.1 + x.2 * B.k.2
  have hp : 0 < B.k.1 ^ 2 + B.k.2 ^ 2 := by
    by_cases h : B.k.1 = 0
    · have hh : B.k.2 ≠ 0 := fun h' => B.nonzero (Prod.ext h h')
      positivity
    positivity
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn (show Continuous f by unfold f; fun_prop).continuousOn
  have hh : f (x + B.k) ≤ f x := hm (show x + B.k ∈ {x | F x = 0} from (B.stay _).trans hx)
  simp only [f,Prod.fst_add,Prod.snd_add] at hh
  linarith

namespace Follows

variable (hF : PeriodicLift F a b) (hd : ∀ z, fderiv ℝ F z ≠ 0)
variable (hγ : Follows F γ) (hz : F (γ 0) = 0)

include hF hd hγ hz

theorem injective (T : Transport F) (B : Frame F) : Function.Injective γ := by
  intro t s he
  by_contra hn
  have hp : Function.Periodic γ (t-s) := by
    intro u
    rw [show u + (t - s) = u - s + t by ring,hγ.cross hF hγ he,sub_add_cancel]
  have hc := hp.compact_of_continuous (sub_ne_zero.mpr hn) (hγ.line hF hd hz).smooth.continuous
  have hh : range γ = {x | F x = 0} := by
    ext x
    refine ⟨?_,hγ.covers hF hd T hz x⟩
    rintro ⟨u,rfl⟩
    exact (hγ.line hF hd hz).level u
  exact B.noncompact T.connected.nonempty (hh ▸ hc)

theorem step (T : Transport F) (B : Frame F) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ t, γ (t+r) = γ t + B.k := by
  obtain ⟨r,hr⟩ := hγ.covers hF hd T hz _ ((B.stay _).trans hz)
  have h : Follows F (fun t => γ t + B.k) := by
    intro t
    rw [tangent_invariant hF _ _ (B.second _)]
    exact (hγ t).add_const _
  refine ⟨r,?_,fun t => ?_⟩
  · rintro rfl
    exact B.nonzero (add_left_cancel (hr.symm.trans (add_zero _).symm))
  simpa only [add_zero] using hγ.cross hF h (s := r) (t := 0) hr t

end Follows


structure Parameter (F : Plane → ℝ) (B : Frame F) where
  γ : ℝ → Plane
  regular : RegularLine F γ
  injective : Function.Injective γ
  onto : ∀ x, F x = 0 → x ∈ range γ
  shift : ∀ t, γ (t+1) = γ t + B.k

theorem parameter (hF : PeriodicLift F a b) (hd : ∀ z, fderiv ℝ F z ≠ 0)
    (T : Transport F) (B : Frame F) : Nonempty (Parameter F B) := by
  obtain ⟨γ,hγ₀,hγ⟩ := (tangent_invariant hF).orbit (tangent_smooth hF.smooth) (T.G 0 0)
  have h : Follows F γ := hγ
  have hz := (congrArg F hγ₀).trans (T.arrive _ _)
  obtain ⟨r,hr,he⟩ := h.step hF hd hz T B
  have hs := h.line hF hd hz
  refine ⟨⟨fun t => γ (t*r),⟨hs.smooth.comp (contDiff_id.mul contDiff_const),?_,
    fun _ => hs.level _⟩,?_,?_,?_⟩⟩
  · intro t
    have hh := (hs.smooth.differentiable (by simp) (t*r)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).mul_const r)
    have hh' : HasDerivAt (fun u => γ (u*r)) (r • deriv γ (t*r)) t := by
      simpa only [Function.comp_def,one_mul] using hh
    rw [hh'.deriv]
    exact smul_ne_zero hr (hs.immersion _)
  · exact fun _ _ hh => mul_right_cancel₀ hr (h.injective hF hd hz T B hh)
  · intro x hx
    obtain ⟨t,rfl⟩ := h.covers hF hd T hz x hx
    exact ⟨t/r,by simp only [div_mul_cancel₀ _ hr]⟩
  intro t
  rw [add_mul,one_mul,he]

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
