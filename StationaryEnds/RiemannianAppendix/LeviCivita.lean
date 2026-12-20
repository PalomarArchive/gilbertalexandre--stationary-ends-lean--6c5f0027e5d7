module

public import StationaryEnds.RiemannianAppendix.MinimizingReach
public import StationaryEnds.RiemannianAppendix.MetricGradient

/-!
## Constructing the connection from the metric

The Koszul formula in affine coordinates gives a smooth connection. This
lets the curvature and distance assumptions refer to one metric field.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3}

open ContinuousLinearMap

theorem nondegenerate {b : Bil3} (hp : ∀ v, v ≠ 0 → 0 < b v v) : b.IsInvertible := by
  have hi : Function.Injective b.toLinearMap := by
    intro u v he
    by_contra hn
    have h := hp (u-v) (sub_ne_zero.mpr hn)
    rw [map_sub b u v,show b u = b v from he,sub_self,zero_apply] at h
    exact lt_irrefl _ h
  have hf := (InnerProductSpace.toDual ℝ E3).toLinearEquiv.finrank_eq
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := b.toLinearMap) hf).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective b (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hj),rfl⟩

/-- Raise the last index and then use Koszul's formula. -/
def christoffel (g : E3 → Bil3) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  let D := fderiv ℝ g x
  let T : E3 →L[ℝ] Bil3 := (flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearMap.comp D.flip
  let R := compL ℝ E3 (E3 →L[ℝ] ℝ) E3 (g x).inverse
  (1/2 : ℝ) • (R.comp D + R.comp D.flip - R.comp T)

theorem christoffel_apply (x u v : E3) :
    christoffel g x u v = (1/2 : ℝ) •
      ((g x).inverse (fderiv ℝ g x u v) + (g x).inverse (fderiv ℝ g x v u) -
        (g x).inverse (((fderiv ℝ g x).flip u).flip v)) := rfl

variable (hs : ContDiff ℝ ∞ g) (hy : ∀ x u v, g x u v = g x v u)
  (hp : ∀ x v, v ≠ 0 → 0 < g x v v)

include hs hp in
theorem smooth_christoffel : ContDiff ℝ ∞ (christoffel g) := by
  have hi : ContDiff ℝ ∞ (fun x => (g x).inverse) := contDiff_iff_contDiffAt.mpr
    (fun x => (nondegenerate (hp x)).contDiffAt_map_inverse.comp x hs.contDiffAt)
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have ht (u v : E3) : ContDiff ℝ ∞ (fun x => fderiv ℝ g x u v) :=
    (hd.clm_apply contDiff_const).clm_apply contDiff_const
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp only [christoffel_apply]
  have hh : ContDiff ℝ ∞ (fun _ : E3 => (1/2 : ℝ)) := contDiff_const
  refine hh.smul (((hi.clm_apply (ht u v)).add (hi.clm_apply (ht v u))).sub
    (hi.clm_apply ?_))
  rw [contDiff_clm_apply_iff]
  intro w
  exact (ht w u).clm_apply contDiff_const

include hs hy in
theorem derivative_symm (x a b c : E3) :
    fderiv ℝ g x a b c = fderiv ℝ g x a c b := by
  have h (b c : E3) : HasDerivAt (fun t : ℝ => g (x + t • a) b c)
      (fderiv ℝ g x a b c) 0 := by
    simpa using (((along (hs.differentiable (by simp)) x a).clm_apply
      (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) c))
  exact (h b c).unique ((h c b).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => hy _ _ _))

include hp in
theorem koszul_pairing (x a b c : E3) :
    g x (christoffel g x a b) c = (1/2:ℝ) *
      (fderiv ℝ g x a b c + fderiv ℝ g x b a c - fderiv ℝ g x c a b) := by
  rw [christoffel_apply,map_smul,map_sub,map_add]
  simp only [(nondegenerate (hp x)).self_apply_inverse, smul_apply, sub_apply, add_apply,
    smul_eq_mul,flip_apply]

/-- The unique torsion-free metric connection, with no auxiliary connection data. -/
def leviCivita (hs : ContDiff ℝ ∞ g) (hy : ∀ x u v, g x u v = g x v u)
    (hp : ∀ x v, v ≠ 0 → 0 < g x v v) : MetricConnection g where
  Γ := christoffel g
  smooth := hs
  smoothΓ := smooth_christoffel hs hp
  symm := hy
  pos := hp
  torsion x a b := by
    apply (nondegenerate (hp x)).injective
    ext c
    rw [koszul_pairing hp,koszul_pairing hp,derivative_symm hs hy x c a b]
    ring
  metric x a b c := by
    rw [hy x b, koszul_pairing hp, koszul_pairing hp, derivative_symm hs hy x a c b]
    ring

end MetricConnection
end StationaryEnds.RiemannianAppendix
