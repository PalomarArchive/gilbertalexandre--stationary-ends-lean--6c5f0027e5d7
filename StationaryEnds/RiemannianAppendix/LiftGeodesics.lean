module

public import StationaryEnds.RiemannianAppendix.LeviCivita
public import StationaryEnds.RiemannianAppendix.BlowdownLength
public import StationaryEnds.RiemannianAppendix.SmoothExponential

/-!
# Geodesics in a lifted metric

At any point where a chart differential is invertible, Koszul's
formula for the scaled pullback gives the physical acceleration after
composition with the chart. The conclusion for curves only needs
invertibility along that curve.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff

variable {g : E3 → Bil3} (C : MetricConnection g) {ψ : E3 → E3} {S : ℝ}

def acceleration (ψ : E3 → E3) (x u v : E3) :=
  fderiv ℝ (fderiv ℝ ψ) x u v + C.Γ (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v)

theorem acceleration_symm (hs : ContDiff ℝ ∞ ψ) (x u v : E3) :
    C.acceleration ψ x u v = C.acceleration ψ x v u := by
  rw [acceleration,acceleration,C.torsion,
    hs.contDiffAt.isSymmSndFDerivAt (by simp) u v]

theorem metric_differential (S : ℝ) (hs : ContDiff ℝ ∞ ψ) (x a b c : E3) :
    fderiv ℝ (scaledPullback g S ψ) x a b c =
      (S^2)⁻¹ * (g (ψ x) (C.acceleration ψ x a b) (fderiv ℝ ψ x c) +
        g (ψ x) (fderiv ℝ ψ x b) (C.acceleration ψ x a c)) := by
  have hg : ContDiff ℝ ∞ (scaledPullback g S ψ) := contDiff_iff_contDiffAt.mpr
    fun _ => smooth_pullback C.smooth hs.contDiffAt
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hs.fderiv_right (by simp)
  have hl := ((along (hg.differentiable (by simp)) x a).clm_apply
    (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) c)
  have hh (v : E3) := (along (hd.differentiable (by simp)) x a).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  have hr := (C.product_rule (along (hs.differentiable (by simp)) x a) (hh b) (hh c)).const_mul
    ((S^2)⁻¹)
  simp only [map_zero,add_zero,zero_smul,scaledPullback_apply] at hl hr
  exact hl.unique hr

theorem pairing_at {H : E3 → Bil3} {x : E3} (hp : ∀ v, v ≠ 0 → 0 < H x v v)
    (a b c : E3) :
    H x (christoffel H x a b) c = (1/2:ℝ) *
      (fderiv ℝ H x a b c + fderiv ℝ H x b a c - fderiv ℝ H x c a b) := by
  rw [christoffel_apply,map_smul,map_sub,map_add]
  simp only [(nondegenerate hp).self_apply_inverse, smul_apply, sub_apply, add_apply,
    smul_eq_mul,ContinuousLinearMap.flip_apply]

theorem map_christoffel (hS : 0 < S) (hs : ContDiff ℝ ∞ ψ) {x : E3}
    (hp : ∀ v, v ≠ 0 → 0 < scaledPullback g S ψ x v v) (a b : E3) :
    fderiv ℝ ψ x (christoffel (scaledPullback g S ψ) x a b) =
      C.acceleration ψ x a b := by
  have hi : Function.Injective (fderiv ℝ ψ x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have he := hp v h
    simp [scaledPullback_apply,hv] at he
  have hu : Function.Surjective (fderiv ℝ ψ x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ x).toLinearMap)).mp hi
  apply C.ext_vec (ψ x)
  intro w
  obtain ⟨c,rfl⟩ := hu w
  have he := pairing_at hp a b c
  rw [scaledPullback_apply,C.metric_differential S hs,C.metric_differential S hs,
    C.metric_differential S hs,C.acceleration_symm hs x b a,
    C.acceleration_symm hs x c a,C.acceleration_symm hs x c b,
    C.symm (ψ x) (fderiv ℝ ψ x b) (C.acceleration ψ x a c)] at he
  apply mul_left_cancel₀ (by positivity : (S^2)⁻¹ ≠ 0)
  linarith

theorem lifted_geodesic (hS : 0 < S) (hs : ContDiff ℝ ∞ ψ) {q v : ℝ → E3}
    (hq : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v
      (-(christoffel (scaledPullback g S ψ) (q t) (v t) (v t))) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, w ≠ 0 → 0 < scaledPullback g S ψ (q t) w w) :
    C.Geodesic 0 1 (ψ ∘ q) (fun t => fderiv ℝ ψ (q t) (v t)) := by
  constructor
  · exact fun t ht => (hs.differentiable (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t (hq t ht)
  intro t ht
  have hd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hs.fderiv_right (by simp)
  have he := ((hd.differentiable (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t
    (hq t ht)).clm_apply (hv t ht)
  refine he.congr_deriv ?_
  simp only [Function.comp_apply,map_neg,C.map_christoffel hS hs (hp t ht),acceleration]
  abel

theorem Endpoint.lifted_point {C : MetricConnection g} (P : Endpoint C)
    (hS : 0 < S) (hs : ContDiff ℝ ∞ ψ) {q v : ℝ → E3}
    (hq : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v
      (-(christoffel (scaledPullback g S ψ) (q t) (v t) (v t))) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, w ≠ 0 → 0 < scaledPullback g S ψ (q t) w w) :
    P.point (ψ (q 0),fderiv ℝ ψ (q 0) (v 0)) = ψ (q 1) := by
  simpa using P.radial (C.lifted_geodesic hS hs hq hv hp) rfl rfl (right_mem_Icc.mpr zero_le_one)

end StationaryEnds.RiemannianAppendix.MetricConnection
