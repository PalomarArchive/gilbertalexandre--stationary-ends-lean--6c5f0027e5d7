module

public import StationaryEnds.RiemannianAppendix.SpinLink
public import StationaryEnds.RiemannianAppendix.NormalPlane

/-!
# Signed spherical area on a doubly periodic plane
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {U : Plane → E3}

/-- Cartesian integral on the period square, with the first coordinate outermost. -/
theorem square_integral {F : Plane → ℝ} (h : Continuous F) :
    (∫ z in square, F z) = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F (s,t) := by
  have hi : IntegrableOn F square := h.integrableOn_Icc
  change (∫ z in Icc ((0:ℝ),0) (1,1), F z) = _
  change IntegrableOn F (Icc ((0:ℝ),0) (1,1)) volume at hi
  rw [Measure.volume_eq_prod,← Set.Icc_prod_Icc] at hi ⊢
  rw [setIntegral_prod _ hi]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]

private theorem plane_stokes {A B : Plane → ℝ}
    (ha : ContDiff ℝ 1 A) (hb : ContDiff ℝ 1 B)
    (ha' : Function.Periodic A (0,1)) (hb' : Function.Periodic B (1,0)) :
    (∫ z in square, fderiv ℝ B z (1,0) - fderiv ℝ A z (0,1)) = 0 := by
  have hA := ha.differentiable one_ne_zero
  have hB := hb.differentiable one_ne_zero
  have hi : IntegrableOn
      (fun z => fderiv ℝ B z (1,0) + fderiv ℝ (-A) z (0,1)) square := by
    have h₁ := hb.continuous_fderiv one_ne_zero
    have h₂ := ha.neg.continuous_fderiv one_ne_zero
    exact (show Continuous _ by fun_prop).integrableOn_Icc
  have he := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (-A)
    (fderiv ℝ B) (fderiv ℝ (-A)) (0,0) (1,1) ⟨zero_le_one,zero_le_one⟩
    hB.continuous.continuousOn hA.neg.continuous.continuousOn
    (fun z _ => (hB z).hasFDerivAt) (fun z _ => (hA.neg z).hasFDerivAt) hi
  have h₁ (s : ℝ) : A (s,1) = A (s,0) := by simpa using ha' (s,0)
  have h₂ (t : ℝ) : B (1,t) = B (0,t) := by simpa using hb' (0,t)
  simpa [square,fderiv_neg,h₁,h₂,sub_eq_add_neg] using! he

private theorem form2_periodic (d : E3) (b : ℝ → ℝ) (hU : ContDiff ℝ 2 U)
    {v : Plane} (h : Function.Periodic U v) (w : Plane) :
    Function.Periodic (fun z => Degree.form2 d b U z w) v := by
  intro z
  simp only [Degree.form2,h z,periodic_derivative h (hU.differentiable (by simp) _)]

private theorem torus_stokes (hU : ContDiff ℝ 2 U) (hn : ∀ z, ‖U z‖ = 1)
    (h₁ : Function.Periodic U (1,0)) (h₂ : Function.Periodic U (0,1))
    (d : E3) (hd : ‖d‖ = 1) (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) :
    (∫ z in square, Degree.multiplier 2 b (Degree.height2 d (U z)) *
      omega U z (1,0) (0,1)) = 0 := by
  have hc (w : Plane) : ContDiff ℝ 1 (fun z => Degree.form2 d b U z w) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      (Degree.oneForm_smooth d hb hU.contDiffAt).clm_apply contDiffAt_const
  refine Eq.trans ?_ (plane_stokes (hc (1,0)) (hc (0,1))
    (form2_periodic d b hU h₂ _) (form2_periodic d b hU h₁ _))
  exact integral_congr_ae (ae_of_all _ fun _ =>
    (Degree.form2_derivative hd hb hU.contDiffAt (Eventually.of_forall hn) _ _).symm)

theorem torus_degree (hU : ContDiff ℝ 2 U) (hn : ∀ z, ‖U z‖ = 1)
    (h₁ : Function.Periodic U (1,0)) (h₂ : Function.Periodic U (0,1)) :
    ∃ l : ℤ, (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, omega U (s,t) (1,0) (0,1)) =
      4 * π * (l:ℝ) := by
  let V := U ∘ Surface.planar
  let T := Surface.planar ⁻¹' square
  have hT : IsCompact T := Surface.planar.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hconv : Convex ℝ T := (convex_Icc (0:Plane) (1,1)).linear_preimage
    Surface.planar.toLinearEquiv.toLinearMap
  have hV (x : Degree.E2) (_ : x ∈ T) : ContDiffAt ℝ 1 V x ∧ ‖V x‖ = 1 :=
    ⟨(hU.of_le (by simp : (1:ℕ∞ω) ≤ 2)).contDiffAt.comp x
      Surface.planar.contDiff.contDiffAt,hn _⟩
  have hj (x : Degree.E2) :
      Degree.chartJac2 V x = omega U (Surface.planar x) (1,0) (0,1) := by
    rw [Degree.chartJac2,show V = U ∘ Surface.planar from rfl,
      fderiv_comp x (hU.differentiable (by simp) _) Surface.planar.differentiableAt,
      Surface.planar.hasFDerivAt.fderiv]
    simp [Surface.planar_zero,Surface.planar_one,omega,Function.comp_apply]
  have hchange (f : Plane → ℝ) :
      (∫ x in T, f (Surface.planar x)) = ∫ z in square, f z :=
    Surface.planar_volume.setIntegral_preimage_emb
      Surface.planar.toHomeomorph.measurableEmbedding _ _
  obtain ⟨l,hl⟩ := Degree.degree2 hT (hconv.addHaar_frontier volume) hV
    (fun d hd b hb => by
      simp_rw [hj]
      exact (hchange (fun z => Degree.multiplier 2 b (Degree.height2 d (U z)) *
        omega U z (1,0) (0,1))).trans (torus_stokes hU hn h₁ h₂ d hd b hb))
  have hω : Continuous (fun z => omega U z (1,0) (0,1)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuous_omega ((hU.of_le (by simp : (1:ℕ∞ω) ≤ 2)).contDiffAt) _ _
  refine ⟨l,?_⟩
  simp_rw [hj] at hl
  rw [← square_integral hω,← hchange,hl,mul_comm]

variable {p γ : ℝ → E3}

theorem link_degree (hp : ContDiff ℝ 2 p) (hγ : ContDiff ℝ 2 γ)
    (hpp : Function.Periodic p 1) (hpγ : Function.Periodic γ 1)
    (h : ∀ s t, γ t ≠ p s) : ∃ l : ℤ, Link p γ = 4 * π * (l:ℝ) := by
  let U := fun z : Plane => normal (γ z.2 - p z.1)
  have hU : ContDiff ℝ 2 U := contDiff_iff_contDiffAt.mpr fun z =>
    ((smooth_normal (sub_ne_zero.mpr (h z.1 z.2))).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp
      z (f := fun w : Plane => γ w.2 - p w.1) (by fun_prop)
  refine torus_degree hU (fun z => normal_unit (sub_ne_zero.mpr (h z.1 z.2))) ?_ ?_
  · intro z
    simp [hpp z.1]
  · intro z
    simp [hpγ z.2]

end StationaryEnds.RiemannianAppendix.Cut.Spin
