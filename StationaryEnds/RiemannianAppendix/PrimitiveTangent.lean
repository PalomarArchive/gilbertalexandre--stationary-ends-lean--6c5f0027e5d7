module

public import StationaryEnds.RiemannianAppendix.PrimitiveOrbit
public import StationaryEnds.RiemannianAppendix.PrimitiveStrip

/-!
# The zero level is one complete tangent trajectory

Rotation of the differential by a right angle gives a periodic
tangent field. Every trajectory in the zero level is relatively
open by transverse transport. Uniqueness separates distinct
trajectories, so connectedness forces just one.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped NNReal

namespace Cut.Primitive

variable {F : Plane → ℝ} {a b : ℤ} {γ η : ℝ → Plane}

def tangent (F : Plane → ℝ) (x : Plane) : Plane :=
  (-fderiv ℝ F x (0,1),fderiv ℝ F x (1,0))

theorem decompose (l : Plane →L[ℝ] ℝ) (z : Plane) :
    l z = z.1 * l (1,0) + z.2 * l (0,1) := by
  conv_lhs => rw [show z = z.1 • ((1,0):Plane) + z.2 • ((0,1):Plane) by ext <;> simp]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem tangent_zero (F : Plane → ℝ) (x : Plane) : fderiv ℝ F x (tangent F x) = 0 := by
  rw [decompose]
  simp [tangent,mul_comm]

theorem tangent_nonzero {x : Plane} (h : fderiv ℝ F x ≠ 0) : tangent F x ≠ 0 := by
  intro he
  have h₁ : fderiv ℝ F x (1,0) = 0 := congrArg Prod.snd he
  have h₂ : -fderiv ℝ F x (0,1) = 0 := congrArg Prod.fst he
  exact h (ContinuousLinearMap.ext fun v => by rw [decompose,h₁,neg_eq_zero.mp h₂]; simp)

theorem tangent_smooth (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (tangent F) := by
  have h := hF.fderiv_right (m := 1) (by norm_num)
  exact (h.clm_apply contDiff_const).neg.prodMk (h.clm_apply contDiff_const)

theorem tangent_invariant (hF : PeriodicLift F a b) : Invariant (tangent F) := by
  intro x y he
  rw [tangent,tangent,slope_invariant hF _ _ he]

def Follows (F : Plane → ℝ) (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt γ (tangent F (γ t)) t

namespace Follows

variable (hF : PeriodicLift F a b) (hd : ∀ z, fderiv ℝ F z ≠ 0)
variable (hγ : Follows F γ) (hη : Follows F η)

include hγ hF hd in
theorem line (hz : F (γ 0) = 0) : RegularLine F γ := by
  refine ⟨orbit_smooth (tangent_smooth hF.smooth) hγ,?_,?_⟩
  · intro t
    rw [(hγ t).deriv]
    exact tangent_nonzero (hd _)
  have hh (s) : HasDerivAt (F ∘ γ) 0 s := by
    rw [← tangent_zero F (γ s)]
    exact ((hF.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hγ s)
  intro t
  exact (is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0).trans hz


include hγ hη hF in
theorem cross {s t : ℝ} (he : γ s = η t) (r : ℝ) : γ (r+s) = η (r+t) := by
  obtain ⟨_,hK⟩ := (tangent_invariant hF).lipschitz (tangent_smooth hF.smooth)
  exact congrFun (same_orbit hK (shifted_solution hγ s) (shifted_solution hη t)
    (t := 0) (by simpa using he)) r

include hγ hF hd in
theorem covers (T : Transport F) (hz : F (γ 0) = 0) :
    ∀ x, F x = 0 → x ∈ range γ := by
  let S := {x | F x = 0}
  let U := {x : S | x.val ∈ range γ}
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp T.connected.isPreconnected
  have hv (x : S) : Tendsto (Subtype.val : S → Plane) (𝓝 x) (𝓝[S] x.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun y => y.property⟩
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact hv x (T.orbit_open hF.smooth (hγ.line hF hd hz) hx)
  have hc : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨η,he,hη⟩ := (tangent_invariant hF).orbit (tangent_smooth hF.smooth) x.val
    have h₀ : RegularLine F η := Follows.line hF hd hη (he.symm ▸ x.property)
    have h₁ : ∀ᶠ y : S in 𝓝 x, y.val ∈ range η :=
      hv x (T.orbit_open hF.smooth h₀ ⟨0,he⟩)
    filter_upwards [h₁] with y hy
    intro hy'
    obtain ⟨s,hs⟩ := hy
    obtain ⟨t,ht⟩ := (show y.val ∈ range γ from hy')
    have hh := hγ.cross hF hη (ht.trans hs.symm) (-s)
    rw [neg_add_cancel,he] at hh
    exact hx ⟨_,hh⟩
  have hall := (show IsClopen U from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ
    ⟨⟨γ 0,hz⟩,mem_range_self 0⟩
  exact fun x hx => show (⟨x,hx⟩ : S) ∈ U from hall.symm.subset (mem_univ _)

end Follows
end Cut.Primitive

end StationaryEnds.RiemannianAppendix
