module

public import StationaryEnds.RiemannianAppendix.SpinPhysicalEstimate
public import StationaryEnds.RiemannianAppendix.SpinAligned
public import StationaryEnds.RiemannianAppendix.SpinGeodesicCost

/-!
# The angular form and boundary area

In an orthonormal basis starting with a tangent to the fiber,
the wedge product sees only the derivative along the fiber. The
Gram determinant gives the Jacobian back to the torus coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface MetricConnection

variable {S : Set E3} {R : Ramp} {f k u : E3 → ℝ} {D : Stokes.Form E3}
    {Y M : Plane → E3} {F : Plane → ℝ} {a b : ℤ} {z : Plane} {x : E3}
    {g : E3 → Bil3} (C : MetricConnection g)

lemma Defining.surj (h : Defining S Y k) {v : E3} (hv : ⟪inward Y k z,v⟫ = 0) :
    ∃ w : Plane, fderiv ℝ Y z w = v := by
  let L := fderiv ℝ Y z
  have hi : Function.Injective L.toLinearMap := h.immersion _
  obtain ⟨p,hp⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hl (w : Plane) : p (L w) = w := LinearMap.congr_fun hp w
  have hn := Surface.nonzero p.toContinuousLinearMap (hl (1,0)) (hl (0,1))
  have hu := h.unit z
  have h₁ : ⟪inward Y k z,L (1,0)⟫ = 0 := h.orth _ _
  have h₂ : ⟪inward Y k z,L (0,1)⟫ = 0 := h.orth _ _
  rw [cross_tangent hu h₁ h₂] at hn
  obtain ⟨a,b,he⟩ := tangent_expansion hu h₁ h₂ hv
    (fun hz => hn (by rw [hz,zero_smul]))
  exact ⟨a • ((1,0) : Plane) + b • (0,1),by rw [map_add,map_smul,map_smul]; exact he.symm⟩

def detPlane (v w : Plane) := v.1*w.2-v.2*w.1

lemma plane_expansion (v : Plane) : v = v.1 • ((1,0):Plane) + v.2 • (0,1) := by
  ext <;> simp

lemma plane_expand_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane →L[ℝ] E) (v : Plane) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  conv_lhs => rw [plane_expansion v,map_add,map_smul,map_smul]

lemma det_expand (A B : Plane →L[ℝ] ℝ) (v w : Plane) :
    A v * B w - A w * B v = detPlane v w * Stokes.skew A B (1,0) (0,1) := by
  rw [plane_expand_apply A v,plane_expand_apply A w,
    plane_expand_apply B v,plane_expand_apply B w]
  simp only [detPlane,Stokes.skew,smul_eq_mul]
  ring

include C in
lemma det_area {v w : Plane} (h : Ortho (g (Y z)) (fderiv ℝ Y z v,fderiv ℝ Y z w)) :
    |detPlane v w| * areaElement g Y z = 1 := by
  have he : determinant2 (g (Y z)) (fderiv ℝ Y z v) (fderiv ℝ Y z w) = 1 := by
    have ha := h.aa
    have hb := h.bb
    have hc := h.ab
    dsimp only at ha hb hc
    rw [determinant2,ha,hb,hc]
    norm_num
  rw [plane_expand_apply _ v,plane_expand_apply _ w,determinant_change _ _ (C.symm (Y z) _ _)] at he
  apply_fun Real.sqrt at he
  rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,sqrt_one] at he
  exact he

include C in
lemma area_factor {v w : Plane} (h : Ortho (g (Y z)) (fderiv ℝ Y z v,fderiv ℝ Y z w))
    (A B : Plane →L[ℝ] ℝ) (hv : A v = 0) :
    |Stokes.skew A B (1,0) (0,1)| = areaElement g Y z * (|A w| * |B v|) := by
  have hh := congrArg abs (det_expand A B v w)
  rw [hv,zero_mul,zero_sub,abs_neg,abs_mul,abs_mul] at hh
  rw [hh,← mul_assoc,mul_comm _ |detPlane v w|,det_area C h,one_mul]

include C in
lemma Trace.area_line (T : Trace S f D Y k F a b)
    {v w : Plane} (h : Ortho (g (Y z)) (fderiv ℝ Y z v,fderiv ℝ Y z w))
    (hv : D (Y z) (fderiv ℝ Y z v) = 0) (B : Plane → Plane →L[ℝ] ℝ) :
    |R.line F (fun z v => B z v) z| =
      |deriv R.degree (F z)| * areaElement g Y z *
        (|D (Y z) (fderiv ℝ Y z w)| * |B z v|) := by
  have hp (t) : fderiv ℝ (R.degree ∘ F) z t =
      deriv R.degree (F z) * D (Y z) (fderiv ℝ Y z t) := by
    rw [T.weight,Ramp.weight,smul_apply,smul_eq_mul,R.deriv_of_circle (T.value z)]
  have hz : fderiv ℝ (R.degree ∘ F) z v = 0 := by rw [hp,hv,mul_zero]
  change |Stokes.skew (fderiv ℝ (R.degree ∘ F) z) (B z) (1,0) (0,1)| = _
  rw [area_factor C h _ _ hz,hp,abs_mul]
  ring

end Spin

end StationaryEnds.RiemannianAppendix.Cut
