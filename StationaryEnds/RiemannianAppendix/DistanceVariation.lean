module

public import StationaryEnds.RiemannianAppendix.LocalLogarithm

/-!
# First variation of squared distance in both variables

For every nearby pair a Jacobi field computes the endpoint variation
of the squared length. The two gradients are the initial and terminal
geodesic velocities with opposite signs and the common factor two.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace NNReal

variable {g : E3 → Bil3} {C : MetricConnection g} (A : Endpoint C)

theorem path_one (p : Initial) : A.path p 1 = A.point p := by
  change A.point (p.1,(1:ℝ) • p.2) = A.point p
  rw [one_smul]

theorem shift_one (p d : Initial) : A.shift p d 1 = fderiv ℝ A.point p d := by
  have hd : HasDerivAt (fun a : ℝ => p + a • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p)
  have he := ((A.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  simp only [shift,variation,A.path_one]
  simpa only [Function.comp_def,zero_smul,add_zero] using he

theorem conserved_speed (p : Initial) :
    g (A.point p) (A.speed p 1) (A.speed p 1) = g p.1 p.2 p.2 := by
  have hd (t) := C.geodesic_speed (A.path_deriv p t) (A.speed_deriv p t)
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa only [A.path_zero,A.speed_zero,A.path_one] using he

theorem endpoint_pair (p d : Initial) :
    g (A.point p) (A.speed p 1) (fderiv ℝ A.point p d) =
      g p.1 p.2 d.1 + g p.1 p.2 (d.2 + C.Γ p.1 p.2 d.1) := by
  let k := fun t => g (A.path p t) (A.speed p t) (A.covShift p d t)
  let l := fun t => g (A.path p t) (A.speed p t) (A.shift p d t)
  have h := A.field p d
  have hk (t) : HasDerivAt k 0 t := by
    have hd := C.product_rule (A.path_deriv p t) (A.speed_deriv p t) (h.second t)
    rw [neg_add_cancel,sub_add_cancel,map_zero,zero_apply,zero_add,map_neg,C.symm,
      C.orthogonal,neg_zero] at hd
    exact hd
  have hl (t) : HasDerivAt l (k 0) t := by
    have he := is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt)
      (fun s => (hk s).deriv) t 0
    rw [←he]
    simpa only [neg_add_cancel,sub_add_cancel,map_zero,zero_apply,zero_add]
      using C.product_rule (A.path_deriv p t) (A.speed_deriv p t) (h.first t)
  have hz (t) : HasDerivAt (fun s => l s - s * k 0) 0 t := by
    simpa using (hl t).fun_sub ((hasDerivAt_id' t).mul_const (k 0))
  have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) 1 0
  simp only [l,k,A.path_one,A.shift_one,A.path_zero,A.speed_zero,covShift,A.rate_zero,
    A.shift_zero,one_mul,zero_mul,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

variable {L : Initial → E3} {x : E3}

def logSquare (g : E3 → Bil3) (L : Initial → E3) (p : Initial) :=
  g p.1 (L p) (L p)

theorem logSquare_smooth (C : MetricConnection g) {p : Initial} (hs : ContDiffAt ℝ ∞ L p) :
    ContDiffAt ℝ ∞ (logSquare g L) p :=
  ((C.smooth.contDiffAt.comp p contDiffAt_fst).clm_apply hs).clm_apply hs

theorem logSquare_deriv {p : Initial} (hs : ContDiffAt ℝ ∞ L p)
    (he : ∀ᶠ q in 𝓝 p, A.point (q.1,L q) = q.2) (d : Initial) :
    fderiv ℝ (logSquare g L) p d = 2 * (g p.2 (A.speed (p.1,L p) 1) d.2 -
      g p.1 (L p) d.1) := by
  have hp := he.self_of_nhds
  have hL := (hs.differentiableAt (by simp)).hasFDerivAt
  have hh := (A.smooth.differentiable (by simp) (p.1,L p)).hasFDerivAt.comp p
    ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.prodMk hL)
  have ht : fderiv ℝ A.point (p.1,L p) (d.1,fderiv ℝ L p d) = d.2 :=
    DFunLike.congr_fun (hh.unique
      ((ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.congr_of_eventuallyEq he)) d
  have hq := A.endpoint_pair (p.1,L p) (d.1,fderiv ℝ L p d)
  rw [hp,ht] at hq
  have hd : HasDerivAt (fun a : ℝ => p + a • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p)
  have h₁ := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt 0 hd
  have h₂ := ((show DifferentiableAt ℝ L (p + (0:ℝ) • d) by
    simpa using hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have h₃ := ((show DifferentiableAt ℝ (logSquare g L) (p + (0:ℝ) • d) by
    simpa using (logSquare_smooth C hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have h₄ := h₃.unique (C.product_rule h₁ h₂ h₂)
  simp only [show (ContinuousLinearMap.fst ℝ E3 E3) d = d.1 from rfl,zero_smul,add_zero] at h₄
  rw [C.symm p.1 _ (L p)] at h₄
  rw [C.torsion p.1 d.1] at h₄
  dsimp only at hq
  linarith

theorem log_first (hL : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ A.point (p.1,L p) = p.2) :
    ∀ᶠ p in 𝓝 (x,x), (∀ u, fderiv ℝ (fun y => g y (L (y,p.2)) (L (y,p.2))) p.1 u =
      -2 * g p.1 (L p) u) ∧
      C.gradientSq (fun y => g y (L (y,p.2)) (L (y,p.2))) p.1 = 4 * g p.1 (L p) (L p) := by
  filter_upwards [hL,hL.eventually_nhds] with p hp hq
  let Q := fun y => logSquare g L (y,p.2)
  have hd : ∀ u, fderiv ℝ Q p.1 u = -2 * g p.1 (L p) u := by
    intro u
    have h := ((logSquare_smooth C hp.1).differentiableAt (by simp)).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
    have he : fderiv ℝ Q p.1 u = fderiv ℝ (logSquare g L) p (u,0) :=
      DFunLike.congr_fun h.fderiv u
    rw [he,A.logSquare_deriv hp.1 (hq.mono fun _ h => h.2)]
    simp only [map_zero]
    ring
  refine ⟨hd,?_⟩
  have he : (-2:ℝ) • (L p) = C.gradient Q p.1 := by
    apply C.gradient_unique
    intro w
    rw [hd,map_smul,smul_apply,smul_eq_mul]
  change C.gradientSq Q p.1 = _
  rw [gradientSq,←he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem log_second (hL : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ A.point (p.1,L p) = p.2) :
    ∀ᶠ p in 𝓝 (x,x), (∀ u, fderiv ℝ (fun y => g p.1 (L (p.1,y)) (L (p.1,y))) p.2 u =
      2 * g p.2 (A.speed (p.1,L p) 1) u) ∧
      C.gradientSq (fun y => g p.1 (L (p.1,y)) (L (p.1,y))) p.2 = 4 * g p.1 (L p) (L p) := by
  filter_upwards [hL,hL.eventually_nhds] with p hp hq
  let Q := fun y => logSquare g L (p.1,y)
  have hd : ∀ u, fderiv ℝ Q p.2 u = 2 * g p.2 (A.speed (p.1,L p) 1) u := by
    intro u
    have h := ((logSquare_smooth C hp.1).differentiableAt (by simp)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have he : fderiv ℝ Q p.2 u = fderiv ℝ (logSquare g L) p (0,u) :=
      DFunLike.congr_fun h.fderiv u
    rw [he,A.logSquare_deriv hp.1 (hq.mono fun _ h => h.2)]
    simp
  refine ⟨hd,?_⟩
  have he : (2:ℝ) • (A.speed (p.1,L p) 1) = C.gradient Q p.2 := by
    apply C.gradient_unique
    intro w
    rw [hd,map_smul,smul_apply,smul_eq_mul]
  change C.gradientSq Q p.2 = _
  have hspeed := A.conserved_speed (p.1,L p)
  rw [hp.2] at hspeed
  dsimp only at hspeed
  rw [gradientSq,←he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    hspeed]
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection.Endpoint
