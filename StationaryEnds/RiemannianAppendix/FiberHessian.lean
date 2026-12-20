module

public import StationaryEnds.RiemannianAppendix.FiberGeometry

/-!
# Horizontal speed and Laplace bounds for an adapted phase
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


def laplaceCost (K D w L : ℝ) := 2 * (K + 9*L*K*Calibration.cost D w)

def curlCost (K D w L : ℝ) := 2*K^2 * laplaceCost K D w L

theorem laplace_pos (hK : 0 < K) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < laplaceCost K D w L := by
  have hc := Calibration.cost_pos hD hw
  unfold laplaceCost
  positivity

theorem curl_pos (hK : 0 < K) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < curlCost K D w L :=
  mul_pos (by positivity) (laplace_pos hK hD hw hL)

structure Field (C : MetricConnection g) (A : Angles Φ P) (v : E3 → ℝ)
    (d : Stokes.Form E3) (K M : ℝ) : Prop where
  pos : 0 < K
  scale : 0 < M
  smooth : Spin.SmoothPhase (Φ ⁻¹' frontier P.U) v d
  phase : ∀ z, (v (A.u z) : Circle) = (z.1 : Circle)
  bounds : ∀ x, Φ x ∈ frontier P.U → ∀ u, Spin.Representative d x u →
    Calibration.Derivatives.Bounds C u x (K*M) R ∧
      M/K ≤ gradNorm C (fun y => T.t - T.pull Φ y) u x

namespace Field

variable {A} (h : Field C A v d K M)
include h

theorem representative (z : Plane) : ∃ u : E3 → ℝ, Spin.Representative d (A.u z) u := by
  obtain ⟨u,hu,he⟩ := h.smooth _ (A.mem z)
  exact ⟨u,hu,he.mono fun _ hy => hy.2⟩

theorem derivative (z e : Plane) : d (A.u z) (fderiv ℝ A.u z e) = e.1 := by
  obtain ⟨u,hu,he⟩ := h.smooth _ (A.mem z)
  have hf : ∀ᶠ y in 𝓝 z, ((u ∘ A.u) y : Circle) = (y.1 : Circle) := by
    filter_upwards [A.smooth.continuous.continuousAt he] with y hy
    exact hy.1.symm.trans (h.phase y)
  have hd := Stokes.difference (hu.continuousAt.comp A.smooth.continuous.continuousAt)
    (continuous_fst.continuousAt (x := z)) hf
  have hh := hd.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hu.differentiableAt (by simp)) (A.regular_u z),fderiv_add_const,
    he.self_of_nhds.2,fderiv_fst] at hh
  exact DFunLike.congr_fun hh e

theorem base : Differential (g := g) A Prod.fst (K*M) := by
  refine ⟨differentiable_fst,fun z e => ?_⟩
  obtain ⟨u,hu⟩ := h.representative z
  have hd := (h.bounds _ (A.mem z) _ hu).1.differential (fderiv ℝ A.u z e)
  rw [hu.2.eq_of_nhds,h.derivative] at hd
  rw [fderiv_fst]
  exact hd

variable [BorelSpace X] [LocallyConnectedSpace X]
include B

theorem laplace (hD : 0 < D) (hb : T.Bounds C Φ L)
    {u : E3 → ℝ} {z : Plane} (hu : Spin.Representative d (A.u z) u) :
    |metricLaplace C (T.pull Φ) u (A.u z)| ≤ laplaceCost K D w L * M / R := by
  let x := A.u z
  have hd := (h.bounds _ (A.mem z) _ hu).1
  have ht : x ∈ T.strip Φ := A.in_strip B z
  have hm (e : E3) (he : normAt g (x,e) = 1) :
      |surfaceHessian C (T.pull Φ) u x e e| ≤ (K + 9*L*K*Calibration.cost D w) * M / R := by
    have h₁ := B.hessian_le hb ht e e
    have h₂ := hd.hessian e e
    have h₃ := hd.differential (C.normalized (T.pull Φ) x)
    change |C.hessian u x e e| ≤ _ * normAt g (x,e) * normAt g (x,e) at h₂
    rw [he,mul_one,mul_one] at h₁ h₂
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (B.normalized_bound hD ht)
      (mul_pos h.pos h.scale).le)
    have hr := B.scale
    rw [show surfaceHessian C (T.pull Φ) u x e e =
      C.hessian u x e e - C.hessian (T.pull Φ) x e e * fderiv ℝ u x (C.normalized (T.pull Φ) x) by
      rw [surfaceHessian,adjustment,C.hessian_eq hu.1,map_add,map_smul,smul_eq_mul]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add h₂ (mul_le_mul h₁ h₄ (abs_nonneg _) ((abs_nonneg _).trans h₁))).trans_eq
      (by field_simp)
  rw [metricLaplace]
  exact (abs_add_le _ _).trans ((add_le_add
    (hm _ (C.norm_axis _ _ _)) (hm _ (C.norm_axis _ _ _))).trans_eq (by unfold laplaceCost; ring))

end Field

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
