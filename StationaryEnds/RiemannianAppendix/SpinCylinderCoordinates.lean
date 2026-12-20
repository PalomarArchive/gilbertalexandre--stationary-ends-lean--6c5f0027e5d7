module

public import StationaryEnds.RiemannianAppendix.SpinLink
public import StationaryEnds.RiemannianAppendix.AngularTube

/-!
# Integration in the normalized cylinder coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open FacePatch Surface

def cube := splitL ⁻¹' (Icc (0:ℝ) 1 ×ˢ square)

theorem cube_compact : IsCompact cube :=
  splitL.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem cube_frontier : volume (frontier cube) = 0 := by
  have hconv : Convex ℝ (Icc (0:ℝ) 1 ×ˢ square) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  exact (hconv.linear_preimage splitL.toLinearEquiv.toLinearMap).addHaar_frontier volume

theorem join_mem_cube {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : Plane} (hz : z ∈ square) :
    Stokes.join t z ∈ cube := by
  rw [cube,mem_preimage,Stokes.split_join]
  exact ⟨ht,hz⟩

theorem ev_split₀ : splitL (ev 0) = (1,0) := by simp [ev,split_apply]

theorem ev_split₁ : splitL (ev 1) = (0,1,0) := by simp [ev,split_apply]

theorem ev_split₂ : splitL (ev 2) = (0,0,1) := by simp [ev,split_apply]

theorem cube_integral {f : ℝ × Plane → ℝ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1 ×ˢ square)) :
    (∫ x in cube, f (splitL x)) = ∫ t in (0:ℝ)..1, ∫ z in square, f (t,z) := by
  rw [cube,split_volume.setIntegral_preimage_emb splitM.measurableEmbedding f,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod _ (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

private theorem join_cont {f : E3 → ℝ} (hf : ContinuousOn f cube) :
    ContinuousOn (fun q : ℝ × Plane => f (Stokes.join q.1 q.2)) (Icc (0:ℝ) 1 ×ˢ square) :=
  hf.comp splitL.symm.continuous.continuousOn (fun _ hx => join_mem_cube hx.1 hx.2)

theorem cube_join_integral {f : E3 → ℝ} (hf : ContinuousOn f cube) :
    (∫ x in cube, f x) = ∫ t in (0:ℝ)..1, ∫ z in square, f (Stokes.join t z) := by
  simpa only [Stokes.join_split] using cube_integral (join_cont hf)


theorem cube_join_integral_rev {f : E3 → ℝ} (hf : ContinuousOn f cube) :
    (∫ x in cube, f x) = ∫ z in square, ∫ t in (0:ℝ)..1, f (Stokes.join t z) := by
  rw [cube_join_integral hf]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (join_cont hf).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem ev_join₀ : Stokes.join 1 0 = ev 0 :=
  splitL.injective ((Stokes.split_join _ _).trans ev_split₀.symm)

theorem ev_join₁ : Stokes.join 0 (1,0) = ev 1 :=
  splitL.injective ((Stokes.split_join _ _).trans ev_split₁.symm)

theorem ev_join₂ : Stokes.join 0 (0,1) = ev 2 :=
  splitL.injective ((Stokes.split_join _ _).trans ev_split₂.symm)

theorem join_normal (z : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => Stokes.join r z) (ev 0) t := by
  rw [← ev_join₀]
  exact splitL.symm.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

end StationaryEnds.RiemannianAppendix.Cut.Spin
