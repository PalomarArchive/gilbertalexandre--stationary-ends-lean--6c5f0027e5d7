module

public import StationaryEnds.RiemannianAppendix.PrimitiveTransverse
public import StationaryEnds.RiemannianAppendix.PrimitiveInverse

/-!
# Transport between all levels of a primitive lift

The uniformly positive transverse derivative makes the level value
a global smooth time coordinate. Returning to level zero is then a
continuous retraction, so the zero fiber in the plane is connected.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut.Primitive

variable {F : Plane → ℝ} {a b : ℤ}

structure Transport (F : Plane → ℝ) where
  G : Plane → ℝ → Plane
  smooth : ContDiff ℝ 2 (Function.uncurry G)
  arrive : ∀ z t, F (G z t) = t
  identity : ∀ z, G z (F z) = z
  compose : ∀ z s t, G (G z s) t = G z t
  translate : ∀ v : Plane, ∀ d : ℝ, (∀ z, flatTorus.φ (z+v) = flatTorus.φ z) →
    (∀ z, F (z+v) = F z + d) → ∀ z t, G (z+v) (t+d) = G z t + v


namespace Transverse

variable (T : Transverse F)

theorem translated {v : Plane} (hv : ∀ z, flatTorus.φ (z+v) = flatTorus.φ z)
    (z : Plane) (t : ℝ) : T.flow.map (z+v,t) = T.flow.map (z,t) + v := by
  have h (s : ℝ) : HasDerivAt (fun r => T.flow.map (z,r) + v)
      (T.X (T.flow.map (z,s) + v)) s := by
    rw [T.periodic _ _ (hv _)]
    exact (T.flow.solve z s).add_const _
  have he : (fun s => T.flow.map (z+v,s)) = fun s => T.flow.map (z,s) + v :=
    Evolutions.global_unique T.smooth (T.flow.solve _) h (by simp only [T.flow.zero])
  exact congrFun he t

include T in
theorem transfer (h : PeriodicLift F a b) : Nonempty (Transport F) := by
  let A := T.flow
  let H := F ∘ A.map
  have hs : ContDiff ℝ 2 H := h.smooth.comp (A.smooth.of_le (by simp))
  have hd (x : Plane) (t : ℝ) : T.ε ≤ deriv (fun s => H (x,s)) t := by
    let z := A.map (x,t)
    have h₁ := ((h.smooth.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt t
      (A.solve x t)
    exact (T.lower z).trans_eq h₁.deriv.symm
  obtain ⟨b,hb,h₁,h₂⟩ := vertical_inverse hs T.pos hd
  let G (x : Plane) (s : ℝ) := A.map (x,b (x,s))
  have hG (x s) : F (G x s) = s := h₁ _ _
  have hu (x s t) (he : F (A.map (x,t)) = s) : G x s = A.map (x,t) := by
    rw [show s = H (x,t) from he.symm]
    unfold G
    rw [h₂]
  refine ⟨⟨G,(A.smooth.of_le (by simp)).comp (contDiff_fst.prodMk hb),hG,?_,?_,?_⟩⟩
  · intro x
    exact (hu x (F x) 0 (congrArg F (A.zero _))).trans (A.zero _)
  · intro x s t
    have he : A.map (G x s,b (x,t) - b (x,s)) = G x t := by
      unfold G
      rw [A.compose T.smooth,add_sub_cancel]
    exact (hu _ _ _ ((congrArg F he).trans (hG _ _))).trans he
  intro v d hv hd' x t
  have he : A.map (x+v,b (x,t)) = G x t + v := T.translated hv _ _
  exact (hu _ _ _ ((congrArg F he).trans ((hd' _).trans
    (congrArg (· + d) (hG x t))))).trans he

end Transverse


namespace Transport

variable (T : Transport F)

theorem retract_smooth : ContDiff ℝ 2 (fun x => T.G x 0) :=
  T.smooth.comp (contDiff_id.prodMk contDiff_const)

include T in
theorem connected : IsConnected {x | F x = 0} := by
  have he : range (fun x => T.G x 0) = {x | F x = 0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact T.arrive y 0
    intro hx
    exact ⟨x,by change T.G x 0 = x; rw [← (show F x = 0 from hx),T.identity]⟩
  rw [← he]
  exact isConnected_range T.retract_smooth.continuous

end Transport

end Cut.Primitive

end StationaryEnds.RiemannianAppendix
