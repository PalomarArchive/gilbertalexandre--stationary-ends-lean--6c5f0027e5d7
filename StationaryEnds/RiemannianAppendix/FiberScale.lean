module

public import StationaryEnds.RiemannianAppendix.FiberDensity
public import StationaryEnds.RiemannianAppendix.SpinLinkTorus

/-!
# Scaling the vertical winding bound

A diameter bound controls the dimensionless inverse gradient. For a
short essential loop the additive curl term absorbs into one turn.
The resulting fiber mass bound then controls the normalized area.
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


def threshold (K B : ℝ) := 1/(8*B*K)

def lip (K B M R m : ℝ) := 4*(K*M)/m + 2*(B/(M*R))*(K*M)

theorem threshold_pos {J : ℝ} (hK : 0 < K) (hJ : 0 < J) : 0 < threshold K J :=
  by unfold threshold; positivity

theorem lip_pos {J m : ℝ} (hK : 0 < K) (hJ : 0 < J) (hM : 0 < M)
    (hR : 0 < R) (hm : 0 < m) : 0 < lip K J M R m :=
  by unfold lip; positivity

theorem scale_bound {J s : ℝ} (hK : 0 < K) (hJ : 0 < J) (hM : 0 < M)
    (hR : 0 < R) (h : 1/2 ≤ K*M*(R*s)) (hs : s ≤ threshold K J) :
    J/(M*R) ≤ 1/2 := by
  have hh := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hR.le)
    (mul_pos hK hM).le)
  unfold threshold at hh
  field_simp at hh ⊢
  linarith

theorem area_bound {J m s l : ℝ} (hK : 0 < K) (hJ : 0 < J) (hM : 0 < M)
    (hR : 0 < R) (hm : 0 < m)
    (h : 1 ≤ lip K J M R m * R * l) (hl : l ≤ threshold K J)
    (hs : (R^2*((M/K)^2/2)) * s ≤ m) : M*R*s ≤ 16*K^3*l := by
  have hh : 2*(J/(M*R))*(K*M)*R*l ≤ 1/2 := by
    unfold threshold at hl
    field_simp at hl ⊢
    linarith
  unfold lip at h
  have ht : 1/2 ≤ 4*(K*M)/m * R * l := by linarith
  field_simp at ht hs
  have hf := hs.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply (mul_le_mul_iff_right₀ (mul_pos hM hR)).mp
  linarith

variable {c : ℝ} {H : Coform c}

theorem Coform.total {m : ℝ} (hm : ∀ x, H.mass x ≤ m) :
    (∫ z in square, H.q z) ≤ m := by
  rw [Spin.square_integral H.hq.continuous]
  have hh := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (H.smooth.continuous.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hm x)
  simpa [mass,column] using hh

theorem paired {J m : ℝ} (hK : 0 < K) (hJ : 0 < J) (hM : 0 < M)
    (hR : 0 < R) (hm : 0 < m) {H : Coform (J / (M*R))}
    (hs : ∀ x, m ≤ 2 * H.mass x)
    (hn : ∀ z (b : Plane), |H.p z * b.1 + H.q z * b.2| ≤
      2*(K*M) * normAt g (A.u z,fderiv ℝ A.u z b))
    (hb : Differential (g := g) A Prod.fst (K*M)) :
    Control A g H.potential (K*M) (lip K J M R m) := by
  refine ⟨hb,H.potential_smooth.differentiable one_ne_zero,fun z b => ?_⟩
  have ht : |b.1| ≤ K*M * normAt g (A.u z,fderiv ℝ A.u z b) := by
    have hh := hb.2 z b
    rw [fderiv_fst] at hh
    exact hh
  have hp : 2*(K*M) / H.mass z.1 ≤ 4*(K*M)/m := by
    rw [div_le_div_iff₀ (H.pos _) hm]
    linarith [mul_le_mul_of_nonneg_left (hs z.1) (mul_pos hK hM).le]
  refine (H.estimate z b).trans ?_
  rw [lip,add_mul,mul_assoc (2*(J/(M*R))) (K*M)]
  exact add_le_add ((div_le_div_of_nonneg_right (hn _ _) (H.pos _).le).trans
    (by rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right hp (sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left ht (by positivity))

variable [BorelSpace X] [LocallyConnectedSpace X]

include B in
theorem Coform.area (Y : FaceAtlas Φ P) (hR : 0 < R)
    (hd : ∀ z, √(A.gram2 g z) * ((M/K)^2/2) ≤ H.q z)
    {m : ℝ} (hm : ∀ x, H.mass x ≤ m) :
    (R^2*((M/K)^2/2)) * (Y.area g).real univ ≤ m := by
  rw [A.angular_total Y B,← MeasureTheory.integral_const_mul]
  refine le_trans (setIntegral_mono_on
    (((A.regular C).integrableOn_Icc).const_mul _) H.hq.continuous.integrableOn_Icc
    measurableSet_Icc (fun z _ => ?_)) (Coform.total hm)
  rw [Angles.element]
  exact le_trans (le_of_eq (by field_simp)) (hd z)

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
