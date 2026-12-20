module

public import StationaryEnds.RiemannianAppendix.BlowdownColumn

/-!
# The transverse determinant in normal angular coordinates

Orthogonal change of basis preserves the volume determinant. The Gauss
lemma splits off the radial direction, so the determinant of the two
angular directions is precisely the fourth power of the radius.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst.Components

namespace Chart

lemma basis_gram (H : Bil3) :
    gram (H.bilinearComp (assemble base) (assemble base)) =
      Matrix.of fun i j => H (base i) (base j) := by
  ext i j
  simp only [gram,Matrix.of_apply,ContinuousLinearMap.bilinearComp_apply,
    axes_eq,assemble_eval]

lemma basis_det : (assemble base).det^2 = 1 := by
  have h := det_pull flatMetric 1 (assemble base)
  have he : (Matrix.of fun i j => flatMetric (base i) (base j)) = 1 := by
    ext i j
    simp [flat_dual,Matrix.one_apply]
  rw [one_smul,basis_gram,he,gram_flat,Matrix.det_one,one_pow,one_mul,mul_one] at h
  exact h.symm

lemma det_basis (H : Bil3) :
    (Matrix.of fun i j => H (base i) (base j)).det = (gram H).det := by
  have h := det_pull H 1 (assemble base)
  rwa [one_smul,basis_gram,basis_det,one_pow,one_mul,one_mul] at h

def minor (H : Bil3) :=
  H (base 1) (base 1) * H (base 2) (base 2) - H (base 1) (base 2)^2

lemma radial_pairing {H : Bil3} {t : ℝ} (hs : ∀ v w, H v w = H w v)
    (hg : ∀ v, H v v = (t * (split v).1)^2 + H (transverse v) (transverse v)) (v : E3) :
    H (base 0) v = t^2 * dual 0 v := by
  have h₁ := hg (base 0)
  have h₂ := hg (base 0 + v)
  have he : transverse (base 0 + v) = transverse v := by simp [transverse]
  have ht : transverse (base 0) = 0 := by simp [transverse]
  rw [split_base₀,ht,map_zero] at h₁
  rw [he,map_add split,split_base₀,Prod.fst_add,map_add H,add_apply,map_add,map_add,
    hs v (base 0),hg v] at h₂
  rw [dual_zero]
  linarith

lemma det_minor {H : Bil3} {t : ℝ} (hs : ∀ v w, H v w = H w v)
    (hr : ∀ v, H (base 0) v = t^2 * dual 0 v) :
    (gram H).det = t^2 * minor H := by
  rw [← det_basis,Matrix.det_fin_three,minor]
  simp only [Matrix.of_apply,hr,dual_eval,hs (base 2) (base 1)]
  norm_num
  ring

lemma minor_eq {H : Bil3} {t : ℝ} (ht : 0 < t) (hs : ∀ v w, H v w = H w v)
    (hr : ∀ v, H (base 0) v = t^2 * dual 0 v) (ha : density H = t^3) :
    minor H = t^4 := by
  rw [density,det_minor hs hr] at ha
  have hh := (Real.sqrt_eq_iff_mul_self_eq_of_pos (pow_pos ht 3)).mp ha
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  linarith

end Chart

open Chart

variable {X Y : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {e : Plane → Y}
  {t : ℝ} {H : E3 → Bil3}

namespace Slice

variable (A : Slice Φ o g S U e t H)

include A in
lemma pairing (C : MetricConnection g) :
    ∀ᶠ x in 𝓝 (0:E3), ∀ v, H x (base 0) v = t^2 * dual 0 v := by
  filter_upwards [A.symmetric C,A.param.center] with x hx hm
  exact radial_pairing hx (A.gauss _ hm)

include A in
lemma angular_det (C : MetricConnection g) (ht : 0 < t) (ha : density (H 0) = t^3) :
    minor (H 0) = t^4 :=
  minor_eq ht (A.symmetric C).self_of_nhds (A.pairing C).self_of_nhds ha

end Slice

end StationaryEnds.RiemannianAppendix.Blowdown
