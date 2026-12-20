module

public import StationaryEnds.RiemannianAppendix.GeodesicFlow
public import StationaryEnds.RiemannianAppendix.GeodesicComparison
public import StationaryEnds.RiemannianAppendix.MetricHessian
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
# Jacobi fields of an endpoint map with moving initial point

An affine variation of the initial point and velocity suffices at
one point of differentiability of a vector field. Taking this
variation in the smooth geodesic flow avoids differentiating the
field away from that point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric MeasureTheory Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g} {V : E3 → E3} {x : E3} {f : E3 → ℝ}

/-- Pointwise twice differentiability suffices for symmetry. -/
theorem gradient_symmetry (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hV : DifferentiableAt ℝ (C.gradient f) x) (u v : E3) :
    g x (C.covD (C.gradient f) x u) v = g x (C.covD (C.gradient f) x v) u := by
  have hd := ((C.smooth.differentiable (by simp) x).hasFDerivAt.clm_apply hV.hasFDerivAt)
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt f (g y (C.gradient f y)) y := by
    filter_upwards [hf] with y hy
    rw [show g y (C.gradient f y) = fderiv ℝ f y from
      ContinuousLinearMap.ext (C.gradient_pair f y)]
    exact hy.hasFDerivAt
  have h := second_derivative_symmetric_of_eventually he hd u v
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    C.metric] at h
  rw [C.torsion x u v] at h
  simp only [covD_apply,map_add,add_apply]
  linarith

namespace Endpoint

variable (A : Endpoint C)

abbrev Initial := E3 × E3

def path (p : Initial) (t : ℝ) := (A.flow.map (p,t)).1
def speed (p : Initial) (t : ℝ) := (A.flow.map (p,t)).2

theorem path_zero (p : Initial) : A.path p 0 = p.1 := by rw [path,A.flow.zero]
theorem speed_zero (p : Initial) : A.speed p 0 = p.2 := by rw [speed,A.flow.zero]

theorem path_deriv (p : Initial) (t : ℝ) : HasDerivAt (A.path p) (A.speed p t) t :=
  (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (A.flow.solve p t)

theorem speed_deriv (p : Initial) (t : ℝ) :
    HasDerivAt (A.speed p) (-(C.Γ (A.path p t) (A.speed p t) (A.speed p t))) t :=
  (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (A.flow.solve p t)

def variation (F : Initial → ℝ → E3) (p d : Initial) (t : ℝ) :=
  deriv (fun a : ℝ => F (p + a • d) t) 0

private theorem vary {F : Initial → ℝ → E3} (hs : ContDiff ℝ ∞ (Function.uncurry F))
    (p d : Initial) (a t : ℝ) :
    HasDerivAt (fun r : ℝ => F (p + r • d) t) (deriv (fun r : ℝ => F (p + r • d) t) a) a := by
  have hd : DifferentiableAt ℝ (fun r : ℝ => (p + r • d,t)) a := by fun_prop
  exact (((hs.differentiable (by simp)) _).comp _ hd).hasDerivAt

private theorem interchange {F G : Initial → ℝ → E3}
    (hs : ContDiff ℝ ∞ (Function.uncurry F))
    (hd : ∀ p t, HasDerivAt (F p) (G p t) t) (p d : Initial) (t : ℝ) :
    HasDerivAt (variation F p d) (variation G p d t) t := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun a : ℝ => F (p + a • d))) :=
    hs.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => (p + z.1 • d,z.2)) by fun_prop)
  exact commute h (vary hs p d) (fun a => hd (p + a • d)) 0 t

def shift (p d : Initial) := variation A.path p d
def rate (p d : Initial) := variation A.speed p d
def covShift (p d : Initial) (t : ℝ) :=
  A.rate p d t + C.Γ (A.path p t) (A.speed p t) (A.shift p d t)

theorem shift_zero (p d : Initial) : A.shift p d 0 = d.1 := by
  simp only [shift,variation,A.path_zero,Prod.fst_add,Prod.smul_fst]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d.1).const_add p.1).deriv

theorem rate_zero (p d : Initial) : A.rate p d 0 = d.2 := by
  simp only [rate,variation,A.speed_zero,Prod.snd_add,Prod.smul_snd]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d.2).const_add p.2).deriv

theorem shift_deriv (p d : Initial) (t : ℝ) :
    HasDerivAt (A.shift p d) (A.rate p d t) t :=
  interchange (F := A.path) A.flow.smooth.fst A.path_deriv p d t

theorem rate_deriv (p d : Initial) (t : ℝ) :
    HasDerivAt (A.rate p d)
      (-(fderiv ℝ C.Γ (A.path p t) (A.shift p d t) (A.speed p t) (A.speed p t) +
        C.Γ (A.path p t) (A.rate p d t) (A.speed p t) +
        C.Γ (A.path p t) (A.speed p t) (A.rate p d t))) t := by
  have h := interchange (F := A.speed) A.flow.smooth.snd A.speed_deriv p d t
  have hv := vary (F := A.speed) A.flow.smooth.snd p d 0 t
  have hx := vary (F := A.path) A.flow.smooth.fst p d 0 t
  have hd := (C.connection_rule hx hv hv).neg.deriv
  simp only [zero_smul,add_zero] at hd
  exact h.congr_deriv hd

theorem field (p d : Initial) :
    C.Jacobi (A.path p) (A.speed p) (A.shift p d) (A.covShift p d) := by
  constructor
  · intro t
    rw [covShift,add_sub_cancel_right]
    exact A.shift_deriv p d t
  · intro t
    have hc := C.connection_rule (A.path_deriv p t) (A.speed_deriv p t) (A.shift_deriv p d t)
    refine ((A.rate_deriv p d t).fun_add hc).congr_deriv ?_
    simp only [covShift,curvature,map_add,map_neg,neg_apply,
      C.torsion _ (A.rate p d t) (A.speed p t),
      C.torsion _ (C.Γ _ (A.speed p t) (A.speed p t)) (A.shift p d t),
      C.torsion _ (A.shift p d t) (A.speed p t),
      C.gamma_symm _ (A.speed p t) (A.speed p t) (A.shift p d t)]
    abel

theorem differential_zero (V : E3 → E3) (x : E3) :
    fderiv ℝ (fun z => A.point (z,(0:ℝ) • V z)) x = ContinuousLinearMap.id ℝ E3 := by
  have he : (fun z => A.point (z,(0:ℝ) • V z)) = id := funext fun z => A.path_zero (z,V z)
  rw [he,fderiv_id]

theorem field_of_differentiable (hV : DifferentiableAt ℝ V x) (u : E3) :
    ∃ Z : ℝ → E3, Z 0 = C.covD V x u ∧
      C.Jacobi (A.path (x,V x)) (A.speed (x,V x))
        (fun t : ℝ => fderiv ℝ (fun z => A.point (z,t • V z)) x u) Z := by
  let d := (u,fderiv ℝ V x u)
  refine ⟨A.covShift (x,V x) d,?_,?_⟩
  · rw [covShift,A.path_zero,A.speed_zero,A.rate_zero,A.shift_zero]
    rfl
  have he : (fun t : ℝ => fderiv ℝ (fun z => A.point (z,t • V z)) x u) =
      A.shift (x,V x) d := by
    funext t
    have hv := ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hV.hasFDerivAt.const_smul t))
    have hp := (A.smooth.differentiable (by simp) (x,t • V x)).hasFDerivAt
    have hh := (hp.comp x hv).fderiv
    have h₁ : HasDerivAt (fun a : ℝ => x + a • u) u 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
    have h₂ : HasDerivAt (fun a : ℝ => t • (V x + a • fderiv ℝ V x u))
        (t • fderiv ℝ V x u) 0 := by
      simpa only [one_smul] using! ((((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ V x u)).const_add
        (V x)).const_smul t)
    have h₃ := ((A.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (h₁.prodMk h₂)).deriv
    simp only [zero_smul,add_zero] at h₃
    exact (DFunLike.congr_fun hh u).trans h₃.symm
  rw [he]
  exact A.field _ _

end Endpoint
end StationaryEnds.RiemannianAppendix.MetricConnection
