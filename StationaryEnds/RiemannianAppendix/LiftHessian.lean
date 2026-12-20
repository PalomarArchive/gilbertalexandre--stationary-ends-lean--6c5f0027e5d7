module

public import StationaryEnds.RiemannianAppendix.MetricCollars
public import StationaryEnds.RiemannianAppendix.NormalChartControl

/-!
# Physical second derivatives from the lifted scalar bounds

In a normal lift the radial velocity solves the geodesic equation
at its center. Thus the Christoffel correction in the Hessian of a
scalar cancels the acceleration term of the lift. Polarization gives
the mixed derivatives too.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace
open Blowdown MetricConnection

namespace Cut.Kernel

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {p : X}
variable {g : E3 → Bil3} {C : MetricConnection g} (A : C.Exponential Φ p)
variable {f : E3 → ℝ} {a R D : ℝ}

def raised (a R : ℝ) (f : E3 → ℝ) (u : E3) := 10 * f (chart A a R u) - 11

theorem raised_smooth (hf : ContDiffAt ℝ ∞ f (A.F 0)) : ContDiffAt ℝ ∞ (raised A a R f) 0 := by
  have h : ContDiffAt ℝ ∞ f (chart A a R 0) := by simpa [chart]
  exact (contDiffAt_const.mul (h.comp 0 (chart_smooth A a R).contDiffAt)).sub contDiffAt_const

theorem radial_chart (u : E3) (s : ℝ) :
    chart A a R (s • u) = A.ray ((a*R) • u) s := by
  rw [chart,Exponential.ray,smul_comm]


theorem raised_radial (u : E3) {s : ℝ} (hf : DifferentiableAt ℝ f (A.ray ((a*R) • u) s)) :
    fderiv ℝ (raised A a R f) (s • u) u =
      10 * fderiv ℝ f (A.ray ((a*R) • u) s) (A.vel ((a*R) • u) s) := by
  have hf' : DifferentiableAt ℝ f (chart A a R (s • u)) := by rwa [radial_chart]
  have hg : DifferentiableAt ℝ (raised A a R f) (s • u) :=
    ((hf'.comp _ ((chart_smooth A a R).differentiable (by simp) _)).const_mul _).sub_const _
  have hu : HasDerivAt (fun t : ℝ => t • u) u s := by simpa using (hasDerivAt_id' s).smul_const u
  have hd := ((hf.hasFDerivAt.comp_hasDerivAt s (A.tangent ((a*R) • u) s)).const_mul 10).sub_const 11
  refine (hg.hasFDerivAt.comp_hasDerivAt s hu).unique (hd.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => by simp [raised,radial_chart]

theorem raised_first (hf : ContDiffAt ℝ ∞ f (A.F 0)) (u : E3) :
    fderiv ℝ (raised A a R f) 0 u =
      10 * (a * R * fderiv ℝ f (A.F 0) (fderiv ℝ A.F 0 u)) := by
  simpa [Exponential.ray,Exponential.vel,map_smul] using
    raised_radial A (a := a) (R := R) (f := f) u (s := 0)
      (by simpa [Exponential.ray] using hf.differentiableAt (by simp))

theorem raised_diagonal (hf : ContDiffAt ℝ ∞ f (A.F 0)) (u : E3) :
    fderiv ℝ (fderiv ℝ (raised A a R f)) 0 u u = 10 * (a*R)^2 *
      C.hessian f (A.F 0) (fderiv ℝ A.F 0 u) (fderiv ℝ A.F 0 u) := by
  let v := (a*R) • u
  have hg := raised_smooth (a := a) (R := R) A hf
  have h₁ := (along_at ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) u).clm_apply
    (hasDerivAt_const (0:ℝ) u)
  simp only [zero_add,map_zero,add_zero] at h₁
  have hy : ContDiffAt ℝ ∞ f (A.ray v 0) := by simpa [Exponential.ray]
  have hd := ((hy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he := hd.comp_hasDerivAt 0 (A.tangent v 0)
  have h₂ := (he.clm_apply (A.equation v 0)).const_mul 10
  have hs := ((hy.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have h₃ := (A.tangent v 0).continuousAt.tendsto.eventually hs
  have hh := h₁.unique (h₂.congr_of_eventuallyEq
    (h₃.mono fun _ h => raised_radial A u (h.differentiableAt one_ne_zero)))
  rw [hh,C.hessian_eq hf]
  simp only [Exponential.ray,Exponential.vel,Function.comp_apply,v,zero_smul,map_smul,map_neg,
    smul_apply,smul_eq_mul]
  ring

theorem raised_second (hf : ContDiffAt ℝ ∞ f (A.F 0)) (u v : E3) :
    fderiv ℝ (fderiv ℝ (raised A a R f)) 0 u v = 10 * (a*R)^2 *
      C.hessian f (A.F 0) (fderiv ℝ A.F 0 u) (fderiv ℝ A.F 0 v) := by
  have h := raised_diagonal (a := a) (R := R) A hf (u+v)
  have hg := (raised_smooth (a := a) (R := R) A hf).isSymmSndFDerivAt (by simp) v u
  have hs := C.hessian_symm hf (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 u)
  simp only [map_add,add_apply,hg,raised_diagonal A hf] at h
  simp only [hessian,map_add,add_apply] at h hs ⊢
  rw [hs] at h
  linear_combination h / 2

theorem unit_axis (f : E3 → ℝ) (i : Fin 3) :
    ∃ u : E3, ‖u‖ = 1 ∧ fderiv ℝ A.F 0 u = C.axis f (A.F 0) i := by
  obtain ⟨u,hu⟩ := frame_onto A.ortho (C.axis f (A.F 0) i)
  have hn := frame_pairing A.ortho u u
  rw [hu,C.axis_pair,ite_eq_left rfl,real_inner_self_eq_norm_sq] at hn
  exact ⟨u,by nlinarith [norm_nonneg u],hu⟩

theorem raised_grad_bound (hf : ContDiffAt ℝ ∞ f (A.F 0))
    (h : Sard.Bound liftOrder D (raised A a R f)) (ha : 0 < a) :
    R * √(C.gradientSq f (A.F 0)) ≤ D / (10*a) := by
  obtain ⟨u,hu,he⟩ := unit_axis A f 2
  have hb := h.next.value (x := 0) (mem_closedBall_self (by norm_num))
  have hh := ((fderiv ℝ (raised A a R f) 0).le_opNorm u).trans
    (show _ ≤ D by rw [hu,mul_one]; exact hb)
  rw [raised_first A hf,he,← C.gradient_pair,C.normal_pair,ite_eq_left rfl,Real.norm_eq_abs] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith [(le_abs_self _).trans hh]

theorem raised_hessian_bound (hf : ContDiffAt ℝ ∞ f (A.F 0))
    (h : Sard.Bound liftOrder D (raised A a R f)) (ha : 0 < a) (i j : Fin 3) :
    |R^2 * C.components f (A.F 0) i j| ≤ D / (10*a^2) := by
  obtain ⟨u,hu,he⟩ := unit_axis A f i
  obtain ⟨v,hv,he'⟩ := unit_axis A f j
  let M := fderiv ℝ (fderiv ℝ (raised A a R f)) 0
  have hb : ‖M‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_one] using h.next.norm 1
      (Sard.order_pos (Module.finrank ℝ E3)) 0 (mem_closedBall_self (by norm_num))
  have h₁ := M.le_opNorm u
  have h₂ := (M u).le_opNorm v
  rw [hu,mul_one] at h₁
  rw [hv,mul_one] at h₂
  have hh := h₂.trans (h₁.trans hb)
  unfold M at hh
  rw [raised_second A hf,he,he',Real.norm_eq_abs] at hh
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < 10 * a ^ 2),← abs_mul,
    components]
  exact (congrArg abs (by ring)).le.trans hh

end Cut.Kernel

end StationaryEnds.RiemannianAppendix
