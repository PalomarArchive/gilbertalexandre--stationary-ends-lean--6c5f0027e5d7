module

public import StationaryEnds.RiemannianAppendix.ExteriorVolume

/-!
# From the geodesic deviation equation to the volume Jacobian

The columns are the two Jacobi fields normal to a unit geodesic, in a
parallel orthonormal frame. The Wronskian vanishes even inside the
exceptional ball. The trace condition on curvature is used only after
the chosen radial offset.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

/-- The transverse equations `Y'' = -R Y`, with the two initial directions
of the angular variation normalized in the initial parallel frame. -/
structure JacobiPair (T : ℝ) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  z : ℝ → ℝ
  k : ℝ → ℝ
  m : ℝ → ℝ
  n : ℝ → ℝ
  base : a 0 = 0 ∧ b 0 = 0 ∧ c 0 = 0 ∧ d 0 = 0
  initial : u 0 = 1 ∧ v 0 = 0 ∧ w 0 = 0 ∧ z 0 = 1
  equations : ∀ s ∈ Ico 0 T,
    HasDerivAt a (u s) s ∧ HasDerivAt b (v s) s ∧
    HasDerivAt c (w s) s ∧ HasDerivAt d (z s) s ∧
    HasDerivAt u (-(k s * a s + m s * c s)) s ∧
    HasDerivAt v (-(k s * b s + m s * d s)) s ∧
    HasDerivAt w (-(m s * a s + n s * c s)) s ∧
    HasDerivAt z (-(m s * b s + n s * d s)) s

namespace JacobiPair

variable {T : ℝ} (P : JacobiPair T)

def det (s : ℝ) := P.a s * P.d s - P.b s * P.c s

def detVel (s : ℝ) := P.u s * P.z s - P.v s * P.w s

def A (s : ℝ) := P.u s * P.d s - P.v s * P.c s

def B (s : ℝ) := P.v s * P.a s - P.u s * P.b s

def C (s : ℝ) := P.w s * P.d s - P.z s * P.c s

def D (s : ℝ) := P.z s * P.a s - P.w s * P.b s

/-- Parallel symmetry of the shape operator follows from the initial
values, without assuming radial curvature is nonnegative along the core. -/
theorem wronskian {s : ℝ} (hs : s ∈ Ico 0 T) : P.B s = P.C s := by
  let f := fun t => P.B t - P.C t
  have h : ∀ t ∈ Ico 0 T, HasDerivAt f 0 t := by
    intro t ht
    obtain ⟨ha,hb,hc,hd,hu,hv,hw,hz⟩ := P.equations t ht
    refine (((hv.mul ha).sub (hu.mul hb)).sub ((hw.mul hd).sub (hz.mul hc))).congr_deriv ?_
    ring
  have hc := (convex_Ico (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := f) (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [((h t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Ico 0 T t ht)]
      simp) hs ⟨le_rfl, hs.1.trans_lt hs.2⟩
  apply sub_eq_zero.mp
  change f s = 0
  rw [hc]
  obtain ⟨ha,hb,hc',hd⟩ := P.base
  simp [f,B,C,ha,hb,hc',hd]

theorem jacobian {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivAt P.det (P.A s + P.D s) s ∧
    HasDerivAt P.A (P.detVel s - P.k s * P.det s) s ∧
    HasDerivAt P.D (P.detVel s - P.n s * P.det s) s ∧
    P.detVel s * P.det s = P.A s * P.D s - P.B s ^ 2 := by
  obtain ⟨ha,hb,hc,hd,hu,hv,hw,hz⟩ := P.equations s hs
  refine ⟨((ha.mul hd).sub (hb.mul hc)).congr_deriv ?_,
    ((hu.mul hd).sub (hv.mul hc)).congr_deriv ?_,
    ((hz.mul ha).sub (hw.mul hb)).congr_deriv ?_, ?_⟩
  · unfold A D
    ring
  · unfold det detVel
    ring
  · unfold det detVel
    ring
  · rw [sq, P.wronskian hs]
    nth_rw 1 [← P.wronskian hs]
    unfold det detVel A D B C
    ring

private theorem abs_rate {f : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt f d s) (hn : f s ≠ 0) :
    HasDerivAt (fun t => |f t|) (d / f s * |f s|) s := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [abs_of_neg hn, mul_neg, div_mul_cancel₀ _ hn.ne]
    apply h.neg.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with t ht
    exact abs_of_neg ht
  · rw [abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
    apply h.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hn)] with t ht
    exact abs_of_pos ht

def area (r₀ r t : ℝ) := |P.det (r₀ + (r-r₀)*t)|

theorem ray {r₀ r : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < r) (hrT : r < T)
    (hn : ∀ s ∈ Ioo r₀ T, P.det s ≠ 0)
    (hric : ∀ s ∈ Ioo r₀ T, 0 ≤ P.k s + P.n s) :
    JacobiRay (P.area r₀ r) := by
  let L := r-r₀
  let φ := fun t => r₀ + L*t
  have hL : 0 < L := sub_pos.mpr hr
  refine ⟨(T-r₀)/L, fun t => L * (P.A (φ t) / P.det (φ t)),
    fun t => L * (P.B (φ t) / P.det (φ t)), fun t => L * (P.D (φ t) / P.det (φ t)),
    fun t => L^2 * P.k (φ t), fun t => L^2 * P.n (φ t), ?_, ?_⟩
  · rw [lt_div_iff₀ hL]
    dsimp [L]
    linarith
  intro t ht
  have hs : φ t ∈ Ioo r₀ T := by
    unfold φ
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hL ht.1)
    · linarith [(lt_div_iff₀ hL).mp ht.2]
  obtain ⟨hj,ha,hd,he⟩ := P.jacobian ⟨hr₀.trans hs.1.le,hs.2⟩
  have hz := hn (φ t) hs
  have hφ : HasDerivAt φ L t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul L).const_add r₀)
  refine ⟨abs_pos.mpr hz, ((abs_rate hj hz).comp t hφ).congr_deriv ?_,
    (((ha.div hj hz).comp t hφ).const_mul L).congr_deriv ?_,
    (((hd.div hj hz).comp t hφ).const_mul L).congr_deriv ?_, ?_⟩
  · change ((P.A (φ t) + P.D (φ t)) / P.det (φ t) * |P.det (φ t)|) * L =
      _ * |P.det (φ t)|
    ring
  · field_simp
    linear_combination he
  · field_simp
    linear_combination he
  · rw [← mul_add]
    exact mul_nonneg (sq_nonneg _) (hric _ hs)

end JacobiPair
end StationaryEnds.RiemannianAppendix
