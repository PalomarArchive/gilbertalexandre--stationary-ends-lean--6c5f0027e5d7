module

public import StationaryEnds.Completion.SurfacePeriods
public import StationaryEnds.RiemannianAppendix.FaceAngles
public import StationaryEnds.RiemannianAppendix.MetricBalance

/-!
# Conformal torus angles on zero-curvature faces

An integral basis of the periods identifies the developing plane with
the standard two-circle cover. The returned shape map records its
linear part and the solved potential gives the conformal scale
in the physical first fundamental form.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Lift

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {p : Flag} {A : ChristoffelField}

theorem standard_periods (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ L : Plane ≃L[ℝ] Plane, ∀ v : Plane, L v ∈ Λ ↔ ∃ i j : ℤ, v = ((i:ℝ),(j:ℝ)) := by
  let := ZLattice.module_finite ℝ Λ
  let := ZLattice.module_free ℝ Λ
  have hr : Module.finrank ℤ Λ = 2 := by
    rw [ZLattice.rank ℝ Λ]
    simp [Plane,Module.finrank_prod]
  let b := Module.finBasisOfFinrankEq ℤ Λ hr
  let B := b.ofZLatticeBasis ℝ Λ
  let L := ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans B.equivFun.symm).toContinuousLinearEquiv
  have hL (v : Plane) : L v = v.1 • (b 0).val + v.2 • (b 1).val := by
    change B.equivFun.symm ((LinearEquiv.finTwoArrow ℝ ℝ).symm v) = _
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two]
    rw [show B 0 = (b 0).val from b.ofZLatticeBasis_apply ℝ Λ _,
      show B 1 = (b 1).val from b.ofZLatticeBasis_apply ℝ Λ _]
    rfl
  refine ⟨L,fun v => ⟨fun hv => ?_,?_⟩⟩
  · let q : Λ := ⟨L v,hv⟩
    refine ⟨b.repr q 0,b.repr q 1,L.injective ?_⟩
    have he := congrArg (Subtype.val : Λ → Plane) (b.sum_repr q)
    rw [Fin.sum_univ_two] at he
    rw [hL ((b.repr q 0 : ℝ),(b.repr q 1 : ℝ)),Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul]
    exact he.symm
  rintro ⟨i,j,rfl⟩
  rw [hL,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
  exact Λ.add_mem (Λ.smul_mem i (b 0).property) (Λ.smul_mem j (b 1).property)

theorem standard_fibers (z w : Plane) :
    (∃ i j : ℤ, z-w = ((i:ℝ),(j:ℝ))) ↔ flatTorus.φ z = flatTorus.φ w := by
  constructor
  · rintro ⟨i,j,h⟩
    have he : z = ((i:ℝ),(j:ℝ)) + w := sub_eq_iff_eq_add.mp h
    rw [he]
    simp [flatTorus]
  intro h
  obtain ⟨i,j,hi⟩ := flatTorus.fibers w z h.symm
  exact ⟨i,j,by rw [hi]; ext <;> simp⟩

theorem torus (H : FlatPotential C f S u) :
    ∃ (P : Plane → E3) (L : Plane ≃L[ℝ] Plane), ContDiff ℝ 2 P ∧
      (∀ z, Function.Injective (fderiv ℝ P z)) ∧
      (∀ z w, P z = P w ↔ flatTorus.φ z = flatTorus.φ w) ∧ range P = S ∧
      ∀ z a b, g (P z) (fderiv ℝ P z a) (fderiv ℝ P z b) =
        Real.exp (-2 * u (P z)) * ((L a).1 * (L b).1 + (L a).2 * (L b).2) := by
  obtain ⟨D⟩ := development H
  obtain ⟨x,hx⟩ := H.connected.nonempty
  obtain ⟨q,hq,ho⟩ := H.axes hx
  let p := (x,q)
  have hp : p ∈ flags S g f := ⟨hx,hq⟩
  let := D.discrete H hp
  let := D.lattice H hp ho
  obtain ⟨L,hL⟩ := standard_periods (D.periods hp)
  let P := D.chart p ∘ L
  have hd (z : Plane) : fderiv ℝ P z = (fderiv ℝ (D.chart p) (L z)).comp L.toContinuousLinearMap :=
    (((D.chart_smooth hp).differentiable (by norm_num) (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  refine ⟨P,L,(D.chart_smooth hp).comp L.contDiff,fun z => ?_,fun z w => ?_,?_,fun z a b => ?_⟩
  · rw [hd]
    exact (D.immersion hp _).comp L.injective
  · change D.chart p (L z) = D.chart p (L w) ↔ _
    rw [D.fibers H hp ho,← map_sub,hL,standard_fibers]
  · rw [show P = D.chart p ∘ L from rfl,range_comp,L.surjective.range_eq,image_univ,D.onto H hp ho]
  · rw [hd]
    exact D.conformal hp _ _ _

end Lift

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] [PreconnectedSpace X]

/-- The zero curvature alternative in Gauss–Bonnet gives genuine torus
angles for the physical face and the potential controlling its scale. -/
theorem _root_.StationaryEnds.RiemannianAppendix.Cut.FaceAtlas.conformal_angles
    (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
    (hz : (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g) = 0) :
    ∃ (D : Angles Φ P) (u : E3 → ℝ) (L : Plane ≃L[ℝ] Plane),
      FlatPotential C (T.pull Φ) (FaceAtlas.face Φ P) u ∧
      ∀ z a b, g (D.u z) (fderiv ℝ D.u z a) (fderiv ℝ D.u z b) =
        Real.exp (-2 * u (D.u z)) * ((L a).1 * (L b).1 + (L a).2 * (L b).2) := by
  obtain ⟨u,hu⟩ := (FaceAtlas.metricLevel B).curvature_potential
    (A.metricBalance B) (A.metricGauss_zero B hz)
  obtain ⟨Y,L,hs,hi,hf,hr,hg⟩ := Lift.torus hu
  have hy : range (Φ ∘ Y) = frontier P.U := by
    rw [range_comp,hr,FaceAtlas.face,Φ.surjective.image_preimage]
  exact ⟨⟨Y,hs,hi,hf,hy⟩,u,L,hu,hg⟩

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
