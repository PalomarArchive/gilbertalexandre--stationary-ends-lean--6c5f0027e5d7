module

public import StationaryEnds.RiemannianAppendix.GramVariation

/-!
# Pointwise rigidity from the volume of gradient geodesics

The Euclidean cubic Jacobian law on one side of the identity, and
nonnegative Ricci curvature in the gradient direction at the initial
point, force the covariant Hessian to be the metric at that point.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint

open Set Filter Topology Blowdown

variable {g : E3 → Bil3} {C : MetricConnection g}

private theorem gram_volume (C : MetricConnection g) {x y : E3} {W : Frame}
    (hw : OrthonormalAt (g x) W) (L : Frame) {t : ℝ}
    (h : density (g y) * |L.det| = (1+t)^3 * density (g x)) :
    (gram ((g y).bilinearComp (L.comp W) (L.comp W))).det = (1+t)^6 := by
  have hpos : 0 ≤ (gram ((g y).bilinearComp (L.comp W) (L.comp W))).det := by
    have hd := det_pull (g y) 1 (L.comp W)
    rw [one_smul,one_pow,one_mul] at hd
    rw [hd]
    exact mul_nonneg (sq_nonneg _) (C.gram_positive y).det_pos.le
  have hv := density_pull (g y) zero_lt_one (L.comp W)
  rw [one_pow,one_mul,one_pow,inv_one,one_smul,abs_det_comp] at hv
  rw [← Real.sq_sqrt hpos]
  change density ((g y).bilinearComp (L.comp W) (L.comp W)) ^ 2 = _
  rw [hv,show |L.det| * |W.det| * density (g y) = |W.det| * (density (g y) * |L.det|) by ring,
    h,← mul_assoc,mul_comm |W.det|,mul_assoc,hw.density_eq,mul_one]
  ring

theorem hessian_rigidity (A : C.Endpoint) {x : E3} {f : E3 → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hV : DifferentiableAt ℝ (C.gradient f) x)
    (hR : 0 ≤ C.ricci x (C.gradient f x))
    (hjac : ∀ᶠ t in 𝓝[<] (0:ℝ),
      density (g (A.point (x,t • C.gradient f x))) *
        |(fderiv ℝ (fun z => A.point (z,t • C.gradient f z)) x).det| =
          (1+t)^3 * density (g x)) (u : E3) :
    fderiv ℝ (C.gradient f) x u + C.Γ x u (C.gradient f x) = u := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  let V := C.gradient f
  let L (t : ℝ) := fderiv ℝ (fun z => A.point (z,t • V z)) x
  let M (t : ℝ) := gram ((g (A.path (x,V x) t)).bilinearComp ((L t).comp W) ((L t).comp W))
  have hsymm := gradient_symmetry hf hV
  rw [← C.covD_apply]
  refine gram_rigidity C hw hsymm hR (M := M) ?_ ?_ u
  · intro i j
    obtain ⟨Z,hZ,hY⟩ := A.field_of_differentiable hV (W (axes i))
    obtain ⟨Q,hQ,hP⟩ := A.field_of_differentiable hV (W (axes j))
    have he := hY.pairing hP (A.path_deriv (x,V x))
    simp only [A.path_zero,A.speed_zero,A.differential_zero,ContinuousLinearMap.id_apply,
      hZ,hQ,frame_pairing hw,axes_inner] at he
    rw [Matrix.one_apply,two_mul]
    rw [C.symm x (W (axes i)), hsymm (W (axes j))] at he
    exact he
  · filter_upwards [hjac] with t ht
    exact gram_volume C hw (L t) ht

end StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint
