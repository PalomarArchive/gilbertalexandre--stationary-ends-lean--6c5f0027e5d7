module

public import StationaryEnds.RiemannianAppendix.MetricTrace

/-!
# Exterior derivative of the rotated tangential differential

In an orthonormal tangent frame the test form pairs the two
components of a differential with the opposite coframe elements.
Its exterior derivative is the trace of the induced Hessian.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection

namespace Cut.Surface

def star (g : E3 → Bil3) (u : E3 → ℝ) (A B : E3 → E3) : Stokes.Form E3 :=
  fun x => fderiv ℝ u x (A x) • g x (B x) - fderiv ℝ u x (B x) • g x (A x)

variable {g : E3 → Bil3} (C : MetricConnection g) {f u : E3 → ℝ}
variable {x : E3} {A B : E3 → E3}

theorem star_apply (g : E3 → Bil3) (u : E3 → ℝ) (A B : E3 → E3) (x v : E3) :
    star g u A B x v =
      fderiv ℝ u x (A x) * g x (B x) v - fderiv ℝ u x (B x) * g x (A x) v := by
  simp [star]

theorem star_swap : star g u B A = -star g u A B := by
  ext x v
  simp [star_apply]

variable (hu : ContDiffAt ℝ 2 u x)
variable (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
include C hu hA hB

theorem star_smooth : ContDiffAt ℝ 1 (star g u A B) x := by
  have hd := hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hg := (C.smooth.contDiffAt (x := x)).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)


  have ha := hA.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have hb := hB.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  exact ((hd.clm_apply ha).smul (hg.clm_apply hb)).sub ((hd.clm_apply hb).smul (hg.clm_apply ha))

omit C hB in
theorem pairing_u (v : E3) :
    fderiv ℝ (fun y => fderiv ℝ u y (A y)) x v =
      fderiv ℝ (fderiv ℝ u) x v (A x) + fderiv ℝ u x (fderiv ℝ A x v) := by
  have hd := ((hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  rw [(hd.clm_apply (hA.differentiableAt (by simp)).hasFDerivAt).fderiv]
  simp [add_comm]

omit hB hu in
theorem pairing_g (v w : E3) :
    fderiv ℝ (fun y => g y (A y) w) x v =
      g x (C.covD A x v) w + g x (A x) (C.Γ x v w) := by
  have hh := metric_derivative C (hA.differentiableAt (by simp)) (differentiableAt_const w) v
  simpa [C.covD_apply] using hh


theorem star_partial (v w : E3) :
    fderiv ℝ (star g u A B) x v w - star g u A B x (C.Γ x v w) =
      (fderiv ℝ (fderiv ℝ u) x v (A x) + fderiv ℝ u x (fderiv ℝ A x v)) * g x (B x) w +
      fderiv ℝ u x (A x) * g x (C.covD B x v) w -
      ((fderiv ℝ (fderiv ℝ u) x v (B x) + fderiv ℝ u x (fderiv ℝ B x v)) * g x (A x) w +
      fderiv ℝ u x (B x) * g x (C.covD A x v) w) := by
  have hd := ((star_smooth C hu hA hB).differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ (fun y => star g u A B y w) x v = fderiv ℝ (star g u A B) x v w := by
    rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)).fderiv]
    simp
  have hu' (V : E3 → E3) (hv : ContDiffAt ℝ ∞ V x) :
      DifferentiableAt ℝ (fun y => fderiv ℝ u y (V y)) x :=
    ((hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
      one_ne_zero).clm_apply (hv.differentiableAt (by simp))

  have hg' (V : E3 → E3) (hv : ContDiffAt ℝ ∞ V x) :
      DifferentiableAt ℝ (fun y => g y (V y) w) x :=
    (((C.smooth.differentiable (by simp) x).clm_apply (hv.differentiableAt
      (by simp))).clm_apply (differentiableAt_const _))
  rw [← he]
  simp only [star_apply]
  rw [fderiv_fun_sub ((hu' A hA).fun_mul (hg' B hB)) ((hu' B hB).fun_mul (hg' A hA)),
    fderiv_fun_mul (hu' A hA) (hg' B hB),fderiv_fun_mul (hu' B hB) (hg' A hA)]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,pairing_g C hA,pairing_g C hB,
    pairing_u hu hA,pairing_u hu hB]
  ring


variable (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
variable (ha : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = 0)
variable (hb : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (B y) = 0)
variable (ho : ∀ᶠ y in 𝓝 x, Ortho (g y) (A y,B y))
variable (hz : ∀ z, fderiv ℝ f x z = 0 → ∃ a b : ℝ, z = a • A x + b • B x)

include hf hp ha hb ho hz

theorem star_covariant :
    fderiv ℝ (star g u A B) x (A x) (B x) - star g u A B x (C.Γ x (A x) (B x)) =
      surfaceHessian C f u x (A x) (A x) := by
  have he := field_derivative C hf hp hA ha hb.self_of_nhds ho hz
  have h₁ : g x (B x) (B x) = 1 := ho.self_of_nhds.bb
  have h₂ : g x (A x) (B x) = 0 := ho.self_of_nhds.ab
  have h₃ := length_derivative C (hB.differentiableAt (by simp)) (ho.mono fun _ h => h.bb) (A x)
  rw [star_partial C hu hA hB,he,h₁,h₂,C.symm _ (C.covD B x _),h₃,map_sub,map_smul,
    smul_eq_mul,surfaceHessian]
  ring


theorem star_exterior :
    fderiv ℝ (star g u A B) x (A x) (B x) - fderiv ℝ (star g u A B) x (B x) (A x) =
      metricLaplace C f u x := by
  have ho' : ∀ᶠ y in 𝓝 x, Ortho (g y) (B y,A y) :=
    ho.mono fun _ h => ⟨h.bb,h.ba,h.ab,h.aa⟩
  have hz' (z : E3) (hh : fderiv ℝ f x z = 0) : ∃ a b : ℝ, z = a • B x + b • A x := by
    obtain ⟨a,b,he⟩ := hz _ hh
    exact ⟨b,a,he.trans (add_comm _ _)⟩
  have h₁ := star_covariant C hu hA hB hf hp ha hb ho hz
  have h₂ := star_covariant C hu hB hA hf hp hb ha ho' hz'
  rw [star_swap,fderiv_neg,neg_apply,neg_apply,Pi.neg_apply,neg_apply,C.torsion] at h₂
  rw [operator_trace C u hp ho.self_of_nhds ha.self_of_nhds hb.self_of_nhds hz]
  dsimp only
  linarith

end Cut.Surface

end StationaryEnds.RiemannianAppendix
