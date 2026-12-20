module

public import StationaryEnds.Completion.SurfaceMetric

/-!
# Trace identities for the physical metric

The adapted frame need not be differentiable. The inverse tangential
metric has smooth entries in Cartesian coordinates. The trace formulas
below remove any frame choices before differentiating a coefficient.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) (f : E3 → ℝ)
  {S : Set E3} {x : E3}

/-- Entries of the inverse metric on covectors restricted to the level set. -/
def coaxis (i : Fin 3) (x : E3) :=
  C.project f x (C.gradient (innerSL ℝ (ev i)) x)

def symbol (x : E3) (i j : Fin 3) := coaxis C f i x j

theorem symbol_eq (hp : 0 < C.gradientSq f x) (i j : Fin 3) :
    symbol C f x i j =
      C.axis f x 0 i * C.axis f x 0 j + C.axis f x 1 i * C.axis f x 1 j := by
  have h := frame_resolution (C.adapted_ortho f x) (coaxis C f i x)
  have hp₀ (k : Fin 3) (hk : k ≠ 2) :
      g x (C.axis f x k) (coaxis C f i x) = C.axis f x k i := by
    rw [C.symm,coaxis,C.project_pair (C.axis_tangent _ _ hk),C.gradient_pair,
      ContinuousLinearMap.fderiv,innerSL_apply_apply,ev_left]
  have hv : g x (C.axis f x 2) (coaxis C f i x) = 0 := by
    have hz := C.projected_tangent hp (C.gradient (innerSL ℝ (ev i)) x)
    rw [← C.gradient_pair,C.normal,map_smul,smul_apply,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr hp).ne'
  rw [Fin.sum_univ_three] at h
  have he : C.axis f x 0 i • C.axis f x 0 + C.axis f x 1 i • C.axis f x 1 =
      coaxis C f i x := by
    have h' : g x (C.axis f x 0) (coaxis C f i x) • C.axis f x 0 +
        g x (C.axis f x 1) (coaxis C f i x) • C.axis f x 1 +
        g x (C.axis f x 2) (coaxis C f i x) • C.axis f x 2 = coaxis C f i x := h
    rwa [hp₀ 0 (by decide),hp₀ 1 (by decide),hv,zero_smul,add_zero] at h'
  simp only [symbol,← he,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem MetricLevel.symbol_smooth (G : MetricLevel C f S) (hx : x ∈ S) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => symbol C f y i j) x := by
  have hf := G.smoothLevel _ hx
  have hn := C.normalized_smooth hf (G.positive x hx)
  have hd := C.gradient_smooth (x := x) (innerSL ℝ (ev i)).contDiff.contDiffAt
  have hp : ContDiffAt ℝ ∞ (coaxis C f i) x :=
    hd.sub (((hf.fderiv_right (by simp)).clm_apply hd).smul hn)
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hp

theorem contract_bilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E3 →L[ℝ] E3 →L[ℝ] V) (a b : E3) :
    (∑ i, ∑ j, (a i * b j) • F (ev i) (ev j)) = F a b := by
  calc
    _ = (F (∑ i, a i • ev i)) (∑ j, b j • ev j) := by
      simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = _ := by rw [ev_sum,ev_sum]

theorem contract_symbol (hp : 0 < C.gradientSq f x) (F : Bil3) :
    (∑ i, ∑ j, symbol C f x i j * F (ev i) (ev j)) =
      F (C.axis f x 0) (C.axis f x 0) + F (C.axis f x 1) (C.axis f x 1) := by
  simp only [symbol_eq C f hp,add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (contract_bilinear F _ _) (contract_bilinear F _ _)

def covariantL (x : E3) : Bil3 :=
  fderiv ℝ (fderiv ℝ f) x -
    ((ContinuousLinearMap.compL ℝ E3 E3 ℝ) (fderiv ℝ f x)).comp (C.Γ x)

theorem covariantL_apply (hf : ContDiffAt ℝ ∞ f x) (a b : E3) :
    covariantL C f x a b = C.hessian f x a b := (C.hessian_eq hf a b).symm

def adjustmentL (x : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  C.Γ x + ((ContinuousLinearMap.smulRightL ℝ E3 E3).flip (C.normalized f x)).comp
    (covariantL C f x)

theorem adjustmentL_apply (hf : ContDiffAt ℝ ∞ f x) (a b : E3) :
    adjustmentL C f x a b = adjustment C f x a b := by
  change C.Γ x a b + covariantL C f x a b • C.normalized f x = _
  rw [covariantL_apply C f hf,adjustment]

def surfaceHessianL (u : E3 → ℝ) (x : E3) : Bil3 :=
  fderiv ℝ (fderiv ℝ u) x -
    ((ContinuousLinearMap.compL ℝ E3 E3 ℝ) (fderiv ℝ u x)).comp (adjustmentL C f x)

theorem surfaceHessianL_apply (hf : ContDiffAt ℝ ∞ f x) (u : E3 → ℝ) (a b : E3) :
    surfaceHessianL C f u x a b = surfaceHessian C f u x a b := by
  change fderiv ℝ (fderiv ℝ u) x a b - fderiv ℝ u x (adjustmentL C f x a b) = _
  rw [adjustmentL_apply C f hf,surfaceHessian]

theorem metricLaplace_symbol (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (u : E3 → ℝ) :
    metricLaplace C f u x = ∑ i, ∑ j, symbol C f x i j * surfaceHessian C f u x (ev i) (ev j) := by
  simp only [metricLaplace,← surfaceHessianL_apply C f hf,contract_symbol C f hp]

theorem covariantL_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (covariantL C f) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact (hd.fderiv_right (by simp)).sub
    (((ContinuousLinearMap.compL ℝ E3 E3 ℝ).contDiff.contDiffAt.comp x hd).clm_comp
      C.smoothΓ.contDiffAt)

theorem adjustmentL_smooth (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) :
    ContDiffAt ℝ ∞ (adjustmentL C f) x :=
  C.smoothΓ.contDiffAt.add (((ContinuousLinearMap.smulRightL ℝ E3 E3).flip.contDiff.contDiffAt.comp
    x (C.normalized_smooth hf hp)).clm_comp (covariantL_smooth C f hf))

theorem adjustmentL_normal (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) (a b : E3) :
    fderiv ℝ f x (adjustmentL C f x a b) = fderiv ℝ (fderiv ℝ f) x a b := by
  rw [adjustmentL_apply C f hf,adjustment,map_add,map_smul,C.normalized_speed hp,C.hessian_eq hf,
    smul_eq_mul,mul_one]
  ring

def dualAxis (i : Fin 3) (x : E3) := C.gradient (innerSL ℝ (ev i)) x

theorem dualAxis_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (dualAxis C i) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    C.gradient_smooth (innerSL ℝ (ev i)).contDiff.contDiffAt

theorem dualAxis_apply (x a : E3) (i : Fin 3) :
    g x (dualAxis C i x) a = a i := by
  rw [dualAxis,C.gradient_pair,ContinuousLinearMap.fderiv,innerSL_apply_apply,ev_left]

theorem full_square (x : E3) (l : E3 →L[ℝ] ℝ) :
    (∑ i, l (C.axis f x i) ^ 2) = ∑ i, l (ev i) * l (dualAxis C i x) := by
  let v := (C.musical x).symm l
  have hv (a) : g x v a = l a :=
    DFunLike.congr_fun ((C.musical x).apply_symm_apply l) a
  have he (i) : l (dualAxis C i x) = v i := by
    rw [← hv,C.symm,dualAxis_apply]
  have h := congrArg l (frame_resolution (C.adapted_ortho f x) v)
  change l (∑ i, g x (C.axis f x i) v • C.axis f x i) = l v at h
  have hh (i) : g x (C.axis f x i) v = l (C.axis f x i) :=
    (C.symm _ _ _).trans (hv _)
  simp only [map_sum,map_smul,smul_eq_mul,hh,← sq] at h
  rw [h]
  simpa only [map_sum,map_smul,smul_eq_mul,he,mul_comm] using
    (congrArg l (ev_sum v)).symm

theorem square_split (hp : 0 < C.gradientSq f x) (d : E3)
    (l : E3 →L[ℝ] ℝ) (r : E3 → ℝ) (hr : ∀ v, l v = g x d v + r v) :
    l (C.axis f x 0)^2 + l (C.axis f x 1)^2 = g x d d + 2*r d +
      (∑ i, r (ev i) * r (dualAxis C i x)) -
      C.gradientSq f x * l (C.normalized f x)^2 := by
  let p := l - g x d
  have he (v) : p v = r v := by rw [show p v = l v - g x d v from rfl,hr]; ring
  have h₁ := congrArg p (frame_resolution (C.adapted_ortho f x) d)
  have h₂ := congrArg (g x d) (frame_resolution (C.adapted_ortho f x) d)
  have hh (i) : g x (C.adapted f x (Blowdown.axes i)) d = g x d (C.axis f x i) :=
    C.symm _ _ _
  simp only [map_sum,map_smul,smul_eq_mul,hh] at h₁ h₂
  change ∑ i, g x d (C.axis f x i) * p (C.axis f x i) = p d at h₁
  change ∑ i, g x d (C.axis f x i) * g x d (C.axis f x i) = g x d d at h₂
  have h₃ := full_square C f x p
  have hn : C.gradientSq f x * l (C.normalized f x)^2 = l (C.axis f x 2)^2 := by
    rw [normalized,C.normal,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
      Real.sq_sqrt hp.le]
    field_simp
  rw [hn,← h₂,← he d,← h₁]
  simp only [he] at h₁ h₃ ⊢
  rw [← h₃]
  simp only [Fin.sum_univ_three,hr]
  ring

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
