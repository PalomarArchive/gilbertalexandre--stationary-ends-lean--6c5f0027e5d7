module

public import StationaryEnds.RiemannianAppendix.EndpointJacobi

/-!
# The logarithm near a point of the diagonal

Apply the inverse function theorem in both variables. The derivative
of the two-endpoint map on the zero section is a shear, so the same
smooth inverse works for every nearby starting point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace NNReal

variable {g : E3 → Bil3} {C : MetricConnection g} (A : Endpoint C)

theorem point_zero (x : E3) : A.point (x,0) = x := A.exp_zero x (.id ℝ E3)

theorem tangent_zero (x u v : E3) : fderiv ℝ A.point (x,0) (u,v) = v+u := by
  have h₁ : fderiv ℝ A.point (x,0) (0,v) = v := by
    rw [← A.point_derivative,A.derivative_exp]
    rfl
  have h₂ : fderiv ℝ A.point (x,0) (u,0) = u := by
    have hd := ((A.smooth.differentiable (by simp) (x,0)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0:E3) x)))
    have he : (fun y : E3 => A.point (y,0)) = id := funext A.point_zero
    change HasFDerivAt (fun y : E3 => A.point (y,0)) _ x at hd
    rw [he] at hd
    exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id (𝕜 := ℝ) x)) u
  rw [show (u,v) = ((0,v) : E3 × E3) + (u,0) by simp, map_add,h₁,h₂]

theorem exists_local_log (x : E3) :
    ∃ L : E3 × E3 → E3,
      (∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ A.point (p.1,L p) = p.2) ∧
        ∀ᶠ p in 𝓝 (x,(0:E3)), L (p.1,A.point p) = p.2 := by
  let F := fun p : E3 × E3 => (p.1,A.point p)
  let B := (ContinuousLinearEquiv.refl ℝ E3).skewProd (.refl ℝ E3) (.id ℝ E3)
  have hs : ContDiff ℝ ∞ F := contDiff_fst.prodMk A.smooth
  have he : F (x,0) = (x,x) := Prod.ext rfl (A.point_zero x)
  have hd : HasFDerivAt F (B : Initial →L[ℝ] Initial) (x,0) := by
    have hB : (B : Initial →L[ℝ] Initial) = (ContinuousLinearMap.fst ℝ E3 E3).prod
        (fderiv ℝ A.point (x,0)) := ContinuousLinearMap.ext fun p =>
      Prod.ext rfl (A.tangent_zero x p.1 p.2).symm
    rw [hB]
    exact (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.prodMk
      (A.smooth.differentiable (by simp) (x,0)).hasFDerivAt
  have hd' := hs.contDiffAt.hasStrictFDerivAt hd (by simp)
  let e := hd'.toOpenPartialHomeomorph F
  have hu : (x,(0:E3)) ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  have hv : (x,x) ∈ e.target := he ▸ e.map_source hu
  have ht : Tendsto e.symm (𝓝 (x,x)) (𝓝 (x,(0:E3))) := by
    have h' := (e.symm.continuousAt hv).tendsto
    rwa [show e.symm (x,x) = (x,(0:E3)) by rw [← he]; exact e.left_inv hu] at h'
  have h₀ : (fderiv ℝ F (x,0)).IsInvertible := ⟨B,hd.fderiv.symm⟩
  have h₁ := (hs.continuous_fderiv (by simp)).continuousAt (x := (x,(0:E3)))
  refine ⟨fun p => (e.symm p).2,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds hv,
      ht.eventually (h₁.tendsto.eventually h₀.eventually_nhds)] with p hp hi
    obtain ⟨D,hD⟩ := hi
    have hd₀ : HasFDerivAt F (D : Initial →L[ℝ] Initial) (e.symm p) := by
      rw [hD]
      exact (hs.differentiable (by simp) _).hasFDerivAt
    have hh : F (e.symm p) = p := e.right_inv hp
    have hh' : (p.1,(e.symm p).2) = e.symm p :=
      Prod.ext (congrArg Prod.fst hh).symm rfl
    exact ⟨(e.contDiffAt_symm hp hd₀ hs.contDiffAt).snd,
      (congrArg A.point hh').trans (congrArg Prod.snd hh)⟩
  · filter_upwards [e.open_source.mem_nhds hu] with p hp
    exact congrArg Prod.snd (e.left_inv hp)

end StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint
