module

public import StationaryEnds.RiemannianAppendix.FiberWinding
public import StationaryEnds.RiemannianAppendix.CalibrationNormalBounds
public import StationaryEnds.RiemannianAppendix.PhysicalHessian

/-!
# Rotating the phase differential on the boundary

The rotated differential applied to a vertical parameter vector is
the tangential energy density times signed area. Both the comass and
the positive density are controlled without differentiating an adapted
coordinate frame.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff RealInnerProductSpace

namespace Cut.Fiber

open Surface

def coaxis (G : Bil3) (q : Basis2) (d : E3 →L[ℝ] ℝ) := d q.1 • G q.2 - d q.2 • G q.1

def power (q : Basis2) (d : E3 →L[ℝ] ℝ) := d q.1 ^ 2 + d q.2 ^ 2

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {n x a b : E3} {q : Basis2} {d : E3 →L[ℝ] ℝ} {K : ℝ}

theorem coaxis_apply (G : Bil3) (q : Basis2) (d : E3 →L[ℝ] ℝ) (v : E3) :
    coaxis G q d v = d q.1 * G q.2 v - d q.2 * G q.1 v := by simp [coaxis]

include C in
theorem bounded (ho : Ortho (g x) q) (hK : 0 < K)
    (hd : ∀ v, |d v| ≤ K * normAt g (x,v)) (v : E3) :
    |coaxis (g x) q d v| ≤ 2*K * normAt g (x,v) := by
  have he (w : E3) (hw : g x w w = 1) : |d w| ≤ K ∧ |g x w v| ≤ normAt g (x,v) := by
    have hh := C.cauchy x w v
    rw [hw,one_mul] at hh
    exact ⟨by simpa [normAt,hw] using hd w,by rw [← Real.sqrt_sq_eq_abs]; exact sqrt_le_sqrt hh⟩
  obtain ⟨ha,hb⟩ := he q.1 ho.aa
  obtain ⟨hc,hf⟩ := he q.2 ho.bb
  rw [coaxis_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hf (abs_nonneg _) hK.le)
    (mul_le_mul hc hb (abs_nonneg _) hK.le)).trans_eq (by ring)

include C in
theorem polar_span (h : Reference n q) (x : E3) {v : E3} (hv : ⟪n,v⟫ = 0) :
    ∃ a b : ℝ, v = a • (polar (g x) q).1 + b • (polar (g x) q).2 := by
  obtain ⟨h₁,h₂⟩ := h.polar_tangent (g x)
  refine tangent_expansion h.unit h₁ h₂ hv ?_
  intro h'
  have he := h.polar_area C x
  rw [h',mul_zero] at he
  exact zero_ne_one he

include C in
theorem polar_value (h : Reference n q) (ha : ⟪n,a⟫ = 0) (hb : ⟪n,b⟫ = 0)
    (hd : d a = 1) (he : d b = 0) (x : E3) :
    coaxis (g x) (polar (g x) q) d b =
      triple n a b * areaRatio (g x) q * power (polar (g x) q) d := by
  obtain ⟨r,s,rfl⟩ := polar_span C h x ha
  obtain ⟨t,u,rfl⟩ := polar_span C h x hb
  have ho := h.polar_ortho C x
  rw [coaxis_apply,triple_change,mul_assoc _ (triple _ _ _),mul_comm (triple _ _ _),
    h.polar_area C x,mul_one]
  simp only [power,map_add,map_smul,smul_eq_mul,ho.aa,ho.ab,ho.ba,ho.bb,
    mul_one,mul_zero,zero_add,add_zero] at hd he ⊢
  linear_combination
    -(d (polar (g x) q).1*u - d (polar (g x) q).2*t) * hd +
      (d (polar (g x) q).1*s - d (polar (g x) q).2*r) * he

include C in
theorem polar_power (h : Reference n q) (x : E3)
    {v : E3} (hv : ⟪n,v⟫ = 0) (hu : g x v v = 1) (d : E3 →L[ℝ] ℝ) :
    (d v)^2 ≤ power (polar (g x) q) d := by
  obtain ⟨r,s,rfl⟩ := polar_span C h x hv
  have ho := h.polar_ortho C x
  simp only [power,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ho.aa,ho.ab,ho.ba,ho.bb,
    mul_one,mul_zero,zero_add,add_zero] at hu ⊢
  linear_combination
    (d (polar (g x) q).1 ^ 2 + d (polar (g x) q).2 ^ 2) * hu +
      sq_nonneg (s*d (polar (g x) q).1 - r*d (polar (g x) q).2)

theorem phase_power {f : E3 → ℝ} (h : Reference (normal f x) q) (u : E3 → ℝ) (b : ℝ) :
    gradNorm C (fun y => b - f y) u x ^ 2 ≤
      2 * power (polar (g x) q) (fderiv ℝ u x) := by
  let k := fun y => b - f y
  have ht (i : Fin 3) (hi : i ≠ 2) : ⟪normal f x,C.axis k x i⟫ = 0 := by
    have he : fderiv ℝ f x (C.axis k x i) = 0 := by
      have ha := C.axis_tangent k x hi
      unfold k at ha
      rwa [fderiv_const_sub,neg_apply,neg_eq_zero] at ha
    rw [normal_dot,he,mul_zero]
  rw [gradNorm_sq,two_mul]
  exact add_le_add
    (polar_power C h x (ht 0 (by decide)) (by simp [C.axis_pair]) _)
    (polar_power C h x (ht 1 (by decide)) (by simp [C.axis_pair]) _)

def pair (g : E3 → Bil3) (N : E3 → E3) (x : E3) :=
  polar (g x) (reference N (seed (N x)) x)

def rotate (g : E3 → Bil3) (N : E3 → E3) (D : Stokes.Form E3) : Stokes.Form E3 :=
  fun x => coaxis (g x) (pair g N x) (D x)

theorem rotate_local {u : E3 → ℝ} {D : Stokes.Form E3} {N : E3 → E3}
    (h : fderiv ℝ u =ᶠ[𝓝 x] D) :
    rotate g N D =ᶠ[𝓝 x] globalStar g N u := by
  filter_upwards [h] with y hy
  rw [rotate,← hy]
  rfl

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
