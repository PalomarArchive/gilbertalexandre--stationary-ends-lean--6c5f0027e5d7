module

public import StationaryEnds.RiemannianAppendix.FiberHessian

/-!
# A positive fiber density from the physical angular phase
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff RealInnerProductSpace

namespace Cut.Fiber

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w L : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) (B : MetricFace C Φ μ P)
variable {K M : ℝ} {v : E3 → ℝ} {d : Stokes.Form E3}


def weighted (g : E3 → Bil3) (d : Stokes.Form E3) (e : ℝ) (b z : Plane) :=
  e * pull A (rotate g (normal (T.pull Φ)) d) b z

variable {e : ℝ}

theorem weighted_period {i : Plane} (hi : Function.Periodic A.u i) (b : Plane) :
    Function.Periodic (weighted A g d e b) i :=
  fun z => congrArg (e * ·) (pull_period A hi _ b z)

variable [BorelSpace X] [LocallyConnectedSpace X]

namespace Field

variable {A} (h : Field C A v d K M)
include B h

theorem smooth_weight (e : ℝ) (b : Plane) : ContDiff ℝ 1 (weighted A g d e b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨u,hu⟩ := h.representative z
  have hs := (rotate_pull A B hu).1
  have hh := A.smooth.contDiffAt (x := z)
  exact contDiffAt_const.mul ((hs.comp z (hh.of_le (by norm_num))).clm_apply
    ((hh.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const))

theorem weight_lower (he : ∀ z, e * signed A z = |signed A z|) (z : Plane) :
    √(A.gram2 g z) * ((M/K)^2/2) ≤ weighted A g d e (0,1) z := by
  let x := A.u z
  let N := normal (T.pull Φ)
  obtain ⟨u,hu⟩ := h.representative z
  have hr : Reference (N x) (reference N (seed (N x)) x) :=
    reference_basis (unit A B z) (seed_ne _ _)
  have hp : (M/K)^2 ≤ 2 * power (pair g N x) (d x) := by
    rw [← hu.2.eq_of_nhds]
    exact (pow_le_pow_left₀ (div_pos h.scale h.pos).le
      (h.bounds _ (A.mem z) _ hu).2 2).trans (phase_power C hr u T.t)
  have hl : coaxis (g x) (pair g N x) (d x) (A.dv z) =
      signed A z * Surface.density (g x) N x * power (pair g N x) (d x) :=
    polar_value C hr (tangent A B z (1,0)) (tangent A B z (0,1))
      (h.derivative _ (1,0)) (h.derivative _ (0,1)) x
  change _ ≤ e * coaxis (g x) (pair g N x) (d x) (A.dv z)
  rw [hl,← mul_assoc,← mul_assoc,he,show |signed A z| * Surface.density (g x) N x =
      √(A.gram2 g z) from unsigned A B z]
  exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)

theorem weight_norm (he : |e| = 1) (z b : Plane) :
    |weighted A g d e (1,0) z*b.1 + weighted A g d e (0,1) z*b.2| ≤
      2*(K*M) * normAt g (A.u z,fderiv ℝ A.u z b) := by
  obtain ⟨u,hu⟩ := h.representative z
  let x := A.u z
  let N := normal (T.pull Φ)
  let U := rotate g N d x
  have hr : Reference (N x) (reference N (seed (N x)) x) :=
    reference_basis (unit A B z) (seed_ne _ _)
  have hd : ∀ v, |d x v| ≤ K*M * normAt g (x,v) := by
    rw [← hu.2.eq_of_nhds]
    exact (h.bounds _ (A.mem z) _ hu).1.differential
  have hh : |U (fderiv ℝ A.u z b)| ≤ 2*(K*M) * normAt g (x,fderiv ℝ A.u z b) :=
    bounded C (hr.polar_ortho C x) (mul_pos h.pos h.scale) hd _
  have ht : weighted A g d e (1,0) z*b.1 + weighted A g d e (0,1) z*b.2 =
      e * U (fderiv ℝ A.u z b) := by
    conv_rhs => rw [show b = b.1 • ((1,0):Plane) + b.2 • ((0,1):Plane) by ext <;> simp]
    change e * U _ * b.1 + e * U _ * b.2 = _
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [ht,abs_mul,he,one_mul]
  exact hh

theorem weight_curl (hD : 0 < D) (hL : 0 < L) (hb : T.Bounds C Φ L)
    (he : ∀ z, e * signed A z = |signed A z|) (z : Plane) :
    |fderiv ℝ (weighted A g d e (0,1)) z (1,0) - fderiv ℝ (weighted A g d e (1,0)) z (0,1)| ≤
      curlCost K D w L / (M*R) * weighted A g d e (0,1) z := by
  obtain ⟨u,hu⟩ := h.representative z
  let W := rotate g (normal (T.pull Φ)) d
  obtain ⟨hs,hh⟩ := rotate_pull A B hu
  have hd (v : Plane) : DifferentiableAt ℝ (pull A W v) z :=
    ((hs.differentiableAt one_ne_zero).comp z (A.regular_u z)).clm_apply
      ((A.regular_d z).clm_apply (differentiableAt_const _))
  have hf (v : Plane) : fderiv ℝ (weighted A g d e v) z =
      e • fderiv ℝ (pull A W v) z := fderiv_const_mul (hd v) e
  have hp := h.pos
  have hm := h.scale
  have hr := B.scale
  have hl := curl_pos hp hD B.regular hL
  change fderiv ℝ (pull A W _) z _ - fderiv ℝ (pull A W _) z _ = _ at hh
  rw [hf,hf,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,hh,
    ← mul_assoc,he,← mul_assoc,unsigned A B z,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ √(A.gram2 g z) * (laplaceCost K D w L * M / R) :=
      mul_le_mul_of_nonneg_left (h.laplace B hD hb hu) (sqrt_nonneg _)
    _ = curlCost K D w L / (M*R) * (√(A.gram2 g z) * ((M/K)^2/2)) := by
      unfold curlCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.weight_lower B he z) (by positivity)

theorem coform (hD : 0 < D) (hL : 0 < L) (hb : T.Bounds C Φ L) :
    ∃ H : Coform (curlCost K D w L / (M*R)),
      (∀ z, √(A.gram2 g z) * ((M/K)^2/2) ≤ H.q z) ∧
      ∀ z (b : Plane), |H.p z * b.1 + H.q z * b.2| ≤
        2*(K*M) * normAt g (A.u z,fderiv ℝ A.u z b) := by
  obtain ⟨e,he,he'⟩ := orientation A B
  have h₁ : Function.Periodic A.u (1,0) := fun z => (A.fibers _ _).mpr (flatTorus.first z)
  have h₂ : Function.Periodic A.u (0,1) := fun z => (A.fibers _ _).mpr (flatTorus.second z)
  have h₃ (z : Plane) : 0 < weighted A g d e (0,1) z :=
    (mul_pos (sqrt_pos.mpr (A.gram_pos C z))
      (div_pos (pow_pos (div_pos h.scale h.pos) _) (by norm_num))).trans_le (h.weight_lower B he' z)
  exact ⟨⟨_,_,h.smooth_weight B e (1,0),h.smooth_weight B e (0,1),h₃,
    weighted_period A h₁ _,weighted_period A h₂ _,weighted_period A h₂ _,
    h.weight_curl B hD hL hb he'⟩,h.weight_lower B he',h.weight_norm B he⟩

end Field

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
