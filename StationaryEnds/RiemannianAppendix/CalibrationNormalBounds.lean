module

public import StationaryEnds.RiemannianAppendix.CalibrationThird
public import StationaryEnds.RiemannianAppendix.SpinEstimate

/-!
# Normal scale bounds

Read covariant derivatives from radial jets, through the polarized
third-order term needed in Bochner's formula.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection MetricConnection.Horizontal

namespace Derivatives

variable {g : E3 → Bil3} (C : MetricConnection g) {u : E3 → ℝ} {x v : E3}
    {z : State} {i j k : Index}


open Kernel

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {p : X}
    {C} {A : C.Exponential Φ p} {a r K M : ℝ}

theorem preimage (A : C.Exponential Φ p) (v : E3) :
    ∃ w : E3, fderiv ℝ A.F 0 w = v ∧ ‖w‖ = normAt g (A.F 0,v) := by
  obtain ⟨w,rfl⟩ := frame_onto A.ortho v
  exact ⟨w,rfl,by rw [normAt,frame_pairing A.ortho,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]⟩

theorem jet_first (h : ContDiffAt ℝ ∞ u (A.F 0))
    (hj : JetAt 3 (M*r*K) (u ∘ chart A a r) 0) (ha : 0 < a) (hr : 0 < r)
    (v : E3) :
    |fderiv ℝ u (A.F 0) v| ≤ K/a*M * normAt g (A.F 0,v) := by
  obtain ⟨w,rfl,hw⟩ := preimage A v
  have hb := ((fderiv ℝ (u ∘ chart A a r) 0).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hj.deriv.value (norm_nonneg _))
  rw [first_value A h, Real.norm_eq_abs, abs_mul,abs_of_pos (mul_pos ha hr)] at hb
  rw [←hw,← mul_le_mul_iff_right₀ (mul_pos ha hr)]
  exact hb.trans_eq (by field_simp)

theorem jet_second (h : ContDiffAt ℝ ∞ u (A.F 0))
    (hj : JetAt 3 (M*r*K) (u ∘ chart A a r) 0) (ha : 0 < a) (hr : 0 < r)
    (v w : E3) :
    |C.hessian u (A.F 0) v w| ≤ K/a^2*M/r * normAt g (A.F 0,v) * normAt g (A.F 0,w) := by
  obtain ⟨v,rfl,hv⟩ := preimage A v
  obtain ⟨w,rfl,hw⟩ := preimage A w
  let E := fderiv ℝ (fderiv ℝ (u ∘ chart A a r)) 0
  have hl := (E.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hj.deriv.deriv.value (norm_nonneg _))
  have hb := ((E v).le_opNorm w).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  dsimp only [E] at hb
  rw [second_value A h,second_eq C h,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)] at hb
  rw [←hv,←hw,← mul_le_mul_iff_right₀ (pow_pos (mul_pos ha hr) 2)]
  exact hb.trans_eq (by field_simp)

theorem jet_third (h : ContDiffAt ℝ ∞ u (A.F 0))
    (hj : JetAt 3 (M*r*K) (u ∘ chart A a r) 0) (ha : 0 < a) (hr : 0 < r)
    (v : E3) :
    |third C u (A.F 0) v v v| ≤ K/a^3*M/r^2 * normAt g (A.F 0,v)^3 := by
  obtain ⟨w,rfl,hw⟩ := preimage A v
  let E := fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ chart A a r))) 0
  have hl := (E.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hj.deriv.deriv.deriv.value (norm_nonneg _))
  have hp := ((E w).le_opNorm w).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hb := ((E w w).le_opNorm w).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  dsimp only [E] at hb
  rw [radial_third A w h,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (mul_pos ha hr) 3)] at hb
  rw [←hw,← mul_le_mul_iff_right₀ (pow_pos (mul_pos ha hr) 3)]
  exact hb.trans_eq (by field_simp)

theorem column_norm (h : regular g z) (i : Index) :
    normAt g (z.1,column i z) = 1 := by
  rw [normAt,column,frame_pairing h,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact OrthonormalBasis.norm_eq_one (EuclideanSpace.basisFun (Fin 3) ℝ) i

theorem column_sum (h : regular g z) (i j : Index) :
    normAt g (z.1,column i z + column j z) ≤ 2 ∧
    normAt g (z.1,column i z - column j z) ≤ 2 := by
  have hi : ‖axes i‖ = 1 := OrthonormalBasis.norm_eq_one (EuclideanSpace.basisFun (Fin 3) ℝ) i
  have hj : ‖axes j‖ = 1 := OrthonormalBasis.norm_eq_one (EuclideanSpace.basisFun (Fin 3) ℝ) j
  simp only [normAt,column,← map_add,← map_sub,frame_pairing h,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  constructor <;> linarith [norm_add_le (axes i) (axes j), norm_sub_le (axes i) (axes j)]

theorem polarization (h : ContDiffAt ℝ ∞ u z.1) (i j : Index) :
    6 * third C u z.1 (column i z) (column i z) (column j z) =
      third C u z.1 (column i z + column j z) (column i z + column j z)
          (column i z + column j z) -
        third C u z.1 (column i z - column j z) (column i z - column j z)
          (column i z - column j z) -
        2 * third C u z.1 (column j z) (column j z) (column j z) -
        2 * fderiv ℝ u z.1 (C.curvature z.1 (column i z) (column j z) (column i z)) := by
  have hf := third_flip C h i i j
  have hc := third_commute C h i j i
  simp only [third,map_add,map_sub,add_apply,sub_apply] at hf hc ⊢
  linear_combination 4 * hf + 2 * hc

/-- Pointwise order-zero curvature control at the physical scale. -/
def Curved (C : MetricConnection g) (x : E3) (K r : ℝ) :=
  ∀ v w t, normAt g (x,v) = 1 → normAt g (x,w) = 1 → normAt g (x,t) = 1 →
    normAt g (x,C.curvature x v w t) ≤ K/r^2

structure Bounds (C : MetricConnection g) (u : E3 → ℝ) (x : E3) (M r : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ u x
  differential : ∀ v, |fderiv ℝ u x v| ≤ M * normAt g (x,v)
  hessian : ∀ v w, |C.hessian u x v w| ≤ M/r * normAt g (x,v) * normAt g (x,w)
  trace : ∀ W, OrthonormalAt (g x) W → ∀ i j,
    |third C u x (W (axes i)) (W (axes i)) (W (axes j))| ≤ M/r^2

theorem Bounds.of_representative {d : Stokes.Form E3} {v : E3 → ℝ}
    (H : Bounds C u x M r) (hu : fderiv ℝ u =ᶠ[𝓝 x] d) (hv : Spin.Representative d x v) :
    Bounds C v x M r := by
  have he := hv.2.trans hu.symm
  have hs : second C v =ᶠ[𝓝 x] second C u := by
    filter_upwards [he,he.fderiv (𝕜 := ℝ)] with y hy h
    rw [second,second,hy,h]
  refine ⟨hv.1,fun w => ?_,fun w t => ?_,fun W hW i j => ?_⟩
  · rw [he.eq_of_nhds]; exact H.differential _
  · rw [← second_eq C hv.1,hs.eq_of_nhds,second_eq C H.smooth]; exact H.hessian _ _
  · rw [third,hs.fderiv_eq,hs.eq_of_nhds]; exact H.trace W hW i j

theorem polarized_bound {B L : ℝ} (h : ContDiffAt ℝ ∞ u z.1)
    (hW : regular g z) (hc : Curved C z.1 K r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hB : 0 ≤ B)
    (h₁ : ∀ v, |fderiv ℝ u z.1 v| ≤ L * normAt g (z.1,v))
    (h₃ : ∀ v, |third C u z.1 v v v| ≤ B / r^2 * normAt g (z.1,v)^3)
    (i j : Index) :
    |third C u z.1 (column i z) (column i z) (column j z)| ≤ (3*B + L*K)/r^2 := by
  have hv : ∀ v, normAt g (z.1,v) ≤ 2 → |third C u z.1 v v v| ≤ 8 * (B / r^2) := by
    intro v hvr
    rw [mul_comm (8:ℝ)]
    exact (h₃ _).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (show 0 ≤ normAt g (z.1,v) from Real.sqrt_nonneg _) hvr 3).trans
        (by norm_num)) (by positivity))
  have ha := hv _ (column_sum hW i j).1
  have hb := hv _ (column_sum hW i j).2
  have hd := h₃ (column j z)
  rw [column_norm hW,one_pow,mul_one] at hd
  have he := (h₁ _).trans (mul_le_mul_of_nonneg_left
    (hc _ _ _ (column_norm hW i) (column_norm hW j) (column_norm hW i)) hL)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 6)).mp
  rw [show (6:ℝ) = |6| by norm_num,←abs_mul,polarization h i j (C:=C)]
  rw [abs_le] at ha hb hd he ⊢
  have hn : 0 ≤ L*K/r^2 := by positivity
  simp only [div_eq_mul_inv] at ha hb hd he hn ⊢
  constructor <;> norm_num <;> linarith

def factor (K a B : ℝ) := K/a + K/a^2 + (3*(K/a^3) + K/a*B)

theorem factor_pos {B : ℝ} (hK : 0 < K) (ha : 0 < a) (hB : 0 < B) : 0 < factor K a B := by
  unfold factor
  positivity

theorem jet_bound {B : ℝ} (h : ContDiffAt ℝ ∞ u (A.F 0))
    (hj : JetAt 3 (M*r*K) (u ∘ chart A a r) 0) (ha : 0 < a) (hr : 0 < r)
    (hc : Curved C (A.F 0) B r) (hK : 0 < K) (hM : 0 < M) (hB : 0 < B) :
    Bounds C u (A.F 0) (factor K a B * M) r := by
  have h₁ := jet_first h hj ha hr
  have h₂ := jet_second h hj ha hr
  have h₃ := jet_third h hj ha hr
  have hp : 0 < K/a := by positivity
  have hq : 0 < K/a^2 := by positivity
  have ht : 0 < 3*(K/a^3) + K/a*B := by positivity
  refine ⟨h,fun v => (h₁ v).trans ?_,fun v w => (h₂ v w).trans ?_,fun W hW i j => ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (by unfold factor; linarith) hM.le
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold factor; linarith) hM.le) hr.le
  · refine (polarized_bound (z := (A.F 0,W)) h hW hc hB.le (by positivity) (by positivity)
      h₁ h₃ i j).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold factor
    linarith [mul_pos hp hM,mul_pos hq hM]

theorem curved_exterior {o : X} {J : C.CurvatureTower} {r₀ : ℝ} (h : J.Decay Φ o r₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, r₀ < dist (Φ x) o → Curved C x B (dist (Φ x) o) := by
  obtain ⟨B,hB,hc⟩ := h 0
  refine ⟨B,hB,fun x hx v w t hv hw ht => ?_⟩
  have hq := hc x hx ![v,w,t]
  rw [J.initial] at hq
  simpa [Fin.prod_univ_three,hv,hw,ht] using hq

theorem regular_bounds [MeasurableSpace X] [ProperSpace X] {μ : Measure X}
    (h : Physical μ Φ g) {S : Set X} {o : X} {B : ℝ} {v : E3 → ℝ} {d : Stokes.Form E3}
    (hj : VariableKernel.Regular C Φ S o a K M v d) (ha : 0 < a) (hK : 0 < K)
    (hM : 0 < M) (hB : 0 < B) (hx : x ∈ Φ ⁻¹' S) (hr : 0 < dist (Φ x) o)
    (hc : Curved C x B (dist (Φ x) o)) (hu : Spin.Representative d x u) :
    Bounds C u x (factor K a B * M) (dist (Φ x) o) := by
  obtain ⟨q,hq,he,hb⟩ := hj.2 x hx
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := C.exists_exp h x (C.adapted u x)
  let A : C.Exponential Φ (Φ x) := ⟨F,hF,congrArg Φ h₀,
    by rw [h₀,h₁]; exact C.adapted_ortho u x,h₂⟩
  have hs : A.F 0 = x := h₀
  have H := jet_bound (A := A) (u := q) (by rw [hs]; exact hq)
    (hb A) ha hr (B := B) (by rw [hs]; exact hc) hK hM hB
  rw [hs] at H
  exact H.of_representative he hu
end Derivatives

end StationaryEnds.RiemannianAppendix.Cut.Calibration
