module

public import StationaryEnds.RiemannianAppendix.SpinLinkShear

/-!
# Invariance of the torus integral under deformation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

/-- A continuous family of area densities has a continuous integral.
Its image lies in a countable set of periods, hence is a singleton. -/
theorem torus_homotopy {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {U : T → Plane → E3} (hU : ∀ t, ContDiff ℝ 2 (U t))
    (hn : ∀ t z, ‖U t z‖ = 1)
    (h₁ : ∀ t, Function.Periodic (U t) (1,0)) (h₂ : ∀ t, Function.Periodic (U t) (0,1))
    (hc : Continuous (fun z : T × Plane => omega (U z.1) z.2 (1,0) (0,1))) (a b : T) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, omega (U a) (s,t) (1,0) (0,1)) =
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, omega (U b) (s,t) (1,0) (0,1) := by
  let F := fun x : T => ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
    omega (U x) (s,t) (1,0) (0,1)
  have hF : Continuous F := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s => ∫ t in (0:ℝ)..1, omega (U x) (s,t) (1,0) (0,1)) ?_ _ _
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z : T × ℝ => fun t => omega (U z.1) (z.2,t) (1,0) (0,1)) ?_ _ _
    exact hc.comp (f := fun p : (T × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) (by fun_prop)
  have hs : range F ⊆ range (fun l : ℤ => 4 * π * (l:ℝ)) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,hl⟩ := torus_degree (hU x) (hn x) (h₁ x) (h₂ x)
    exact ⟨l,hl.symm⟩
  exact (countable_range _).isTotallyDisconnected _ hs (isPreconnected_range hF)
    (mem_range_self a) (mem_range_self b)

private theorem omega_slice {n : ℝ × Plane → E3} {t : ℝ} {z : Plane}
    (h : DifferentiableAt ℝ n (t,z)) (u v : Plane) :
    omega (fun y => n (t,y)) z u v = omega n (t,z) (0,u) (0,v) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have he (w : Plane) : fderiv ℝ (fun y => n (t,y)) z w = fderiv ℝ n (t,z) (0,w) :=
    DFunLike.congr_fun (h.hasFDerivAt.comp z hd).fderiv w
  rw [omega,omega,he,he]

theorem torus_homotopy_segment {n : ℝ × Plane → E3}
    (hU : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ 2 n (t,z))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ‖n (t,z)‖ = 1)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, Function.Periodic (fun z => n (t,z)) (1,0))
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, Function.Periodic (fun z => n (t,z)) (0,1)) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      omega (fun z => n (0,z)) (s,t) (1,0) (0,1)) =
    ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      omega (fun z => n (1,z)) (s,t) (1,0) (0,1) := by
  let T := Icc (0:ℝ) 1
  let U : T → Plane → E3 := fun t z => n (t.val,z)
  have h (t : T) : ContDiff ℝ 2 (U t) :=
    contDiff_iff_contDiffAt.mpr fun z => (hU _ t.property z).comp z
      (f := fun y => (t.val,y)) (by fun_prop)
  have hc : Continuous (fun z : T × Plane => omega (U z.1) z.2 (1,0) (0,1)) := by
    have he (z : T × Plane) : omega (U z.1) z.2 (1,0) (0,1) =
        omega n (z.1.val,z.2) (0,(1,0)) (0,(0,1)) :=
      omega_slice ((hU _ z.1.property z.2).differentiableAt (by simp)) _ _
    simp_rw [he]
    apply continuous_iff_continuousAt.mpr
    intro z
    have ht : ContDiffAt ℝ 1 n (z.1.val,z.2) :=
      (hU _ z.1.property z.2).of_le (by simp)
    exact (continuous_omega ht _ _).comp (f := fun w : T × Plane => (w.1.val,w.2))
      (by fun_prop)
  exact torus_homotopy h (fun t => hn _ t.property) (fun t => h₁ _ t.property)
    (fun t => h₂ _ t.property) hc ⟨0,left_mem_Icc.mpr zero_le_one⟩
      ⟨1,right_mem_Icc.mpr zero_le_one⟩

end StationaryEnds.RiemannianAppendix.Cut.Spin
