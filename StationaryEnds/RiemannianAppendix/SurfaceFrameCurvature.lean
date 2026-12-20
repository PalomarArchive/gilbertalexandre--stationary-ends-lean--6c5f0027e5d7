module

public import StationaryEnds.RiemannianAppendix.FrameOneForm

/-!
# Curvature two-form of an adapted tangent frame

In a mixed product of derivatives of distinct orthonormal frame
fields the two tangential components are orthogonal. This leaves
exactly the normal products in the Gauss equation.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection Blowdown

namespace Cut.Surface

theorem Ortho.product {G : Bil3} {q : Basis2} (h : Ortho G q)
    {n : E3} (hn : 0 < G n n) (hb : G q.2 n = 0)
    (hz : ∀ z, G n z = 0 → ∃ a b : ℝ, z = a • q.1 + b • q.2)
    {u v : E3} (hu : G q.1 u = 0) (hv : G q.2 v = 0) :
    G v u = G n v * G n u / G n n := by
  let z := v - (G n v / G n n) • n
  have ht : G n z = 0 := by
    unfold z
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne',sub_self]
  have hh : G q.2 z = 0 := by simp [z,hb,hv]
  have he : G z u = 0 := by
    rw [h.expand (hz _ ht),hh,zero_smul,add_zero,map_smul,smul_apply,hu,smul_zero]
  rw [show z = v - (G n v / G n n) • n from rfl,map_sub,sub_apply,map_smul,
    smul_apply,smul_eq_mul] at he
  rw [sub_eq_zero.mp he]
  ring

variable {g : E3 → Bil3} (C : MetricConnection g) {x n : E3} {Q : Frame}
variable (hq : ContDiffAt ℝ ∞ Q x) (ho : ∀ᶠ y in 𝓝 x, Ortho (g y) (Q y))

include hq ho

theorem mixed_term (hn : 0 < g x n n) (hb : g x (second Q x) n = 0)
    (hz : ∀ z, g x n z = 0 → ∃ a b : ℝ, z = a • first Q x + b • second Q x)
    (u v : E3) :
    g x (C.covD (second Q) x v) (C.covD (first Q) x u) =
      g x n (C.covD (second Q) x v) * g x n (C.covD (first Q) x u) / g x n n := by
  have ha : DifferentiableAt ℝ (first Q) x := hq.fst.differentiableAt (by simp)
  have hb' : DifferentiableAt ℝ (second Q) x := hq.snd.differentiableAt (by simp)
  exact ho.self_of_nhds.product hn hb hz
    (length_derivative C ha (ho.mono fun _ h => h.aa) u)
    (length_derivative C hb' (ho.mono fun _ h => h.bb) v)

theorem frame_curvature (hn : 0 < g x n n) (hb : g x (second Q x) n = 0)
    (hz : ∀ z, g x n z = 0 → ∃ a b : ℝ, z = a • first Q x + b • second Q x)
    (u v : E3) :
    fderiv ℝ (connection C Q) x u v - fderiv ℝ (connection C Q) x v u =
      g x (C.curvature x u v (second Q x)) (first Q x) +
        (g x n (C.covD (second Q) x v) * g x n (C.covD (first Q) x u) -
         g x n (C.covD (second Q) x u) * g x n (C.covD (first Q) x v)) / g x n n := by
  rw [connection_exterior C hq,mixed_term C hq ho hn hb hz,mixed_term C hq ho hn hb hz]
  ring


variable {f : E3 → ℝ}

omit hq ho in
theorem second_product {A : E3 → E3} (hf : ContDiffAt ℝ ∞ f x)
    (ha : ContDiffAt ℝ ∞ A x)
    (ht : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = 0) (u : E3) :
    g x (C.gradient f x) (C.covD A x u) = -C.hessian f x u (A x) := by
  have he : pairing f A =ᶠ[𝓝 x] fun _ => 0 := ht
  have hd := C.pairing_deriv hf ha u
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply] at hd
  rw [C.gradient_pair]
  exact eq_neg_of_add_eq_zero_right hd.symm

theorem adapted_curvature (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (ha : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (first Q y) = 0)
    (hb : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (second Q y) = 0)
    (hz : ∀ z, fderiv ℝ f x z = 0 → ∃ a b : ℝ, z = a • first Q x + b • second Q x) :
    fderiv ℝ (connection C Q) x (first Q x) (second Q x) -
      fderiv ℝ (connection C Q) x (second Q x) (first Q x) = C.levelCurvature f x := by
  have h₀ : g x (second Q x) (C.gradient f x) = 0 := by
    rw [C.symm,C.gradient_pair,hb.self_of_nhds]
  have h₁ := ho.self_of_nhds

  have he : determinant2 (g x) (first Q x) (second Q x) = 1 := by
    rw [determinant2,first,second,h₁.aa,h₁.bb,h₁.ab]
    norm_num
  have H := C.level_formula hf hp ha.self_of_nhds hb.self_of_nhds
  rw [he,mul_one] at H
  have hd (u : E3) := second_product C hf (show ContDiffAt ℝ ∞ (first Q) x from hq.fst) ha u
  have hd' (u : E3) := second_product C hf (show ContDiffAt ℝ ∞ (second Q) x from hq.snd) hb u
  rw [frame_curvature C hq ho hp h₀ (fun z h => hz _ (by rwa [C.gradient_pair] at h)),
    hd,hd,hd',hd',H,C.hessian_symm hf (second Q x) (first Q x)]
  dsimp only [determinant2,HessianForm,hessian,gradientSq,ContinuousLinearMap.comp_apply]
  ring

end Cut.Surface

end StationaryEnds.RiemannianAppendix
