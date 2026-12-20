module

public import StationaryEnds.RiemannianAppendix.CalibrationSmoothing
public import StationaryEnds.RiemannianAppendix.HorizontalBracket
public import StationaryEnds.RiemannianAppendix.LiftHessian

/-!
# Third covariant derivatives in a normal lift

Differentiate the Hessian along a radial geodesic. This controls the
symmetric diagonal of the third covariant derivative. The horizontal
commutator below accounts for the other permutations.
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

/-- The Hessian written without the musical isomorphisms. -/
def second (u : E3 → ℝ) (x : E3) : Bil3 :=
  fderiv ℝ (fderiv ℝ u) x -
    ((ContinuousLinearMap.compL ℝ E3 E3 ℝ) (fderiv ℝ u x)).comp (C.Γ x)

theorem second_apply (u : E3 → ℝ) (x v w : E3) :
    second C u x v w =
      fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ u x (C.Γ x v w) := rfl

theorem second_eq (h : ContDiffAt ℝ ∞ u x) (v w : E3) :
    second C u x v w = C.hessian u x v w := (C.hessian_eq h v w).symm

theorem second_smooth (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (second C u) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ u) x := h.fderiv_right (by simp)
  exact (hd.fderiv_right (by simp)).sub
    ((((ContinuousLinearMap.compL ℝ E3 E3 ℝ).contDiff.contDiffAt).comp x hd).clm_comp
      C.smoothΓ.contDiffAt)

def third (u : E3 → ℝ) (x v w t : E3) :=
  fderiv ℝ (second C u) x v w t -
    second C u x (C.Γ x v w) t - second C u x w (C.Γ x v t)

theorem parallel_deriv (h : ContDiffAt ℝ ∞ u x) {p q r : ℝ → E3} {v w t : E3}
    (hp : p 0 = x) (hq : q 0 = w) (hr : r 0 = t)
    (hp' : HasDerivAt p v 0)
    (hq' : HasDerivAt q (-(C.Γ x v w)) 0)
    (hr' : HasDerivAt r (-(C.Γ x v t)) 0) :
    HasDerivAt (fun s => second C u (p s) (q s) (r s)) (third C u x v w t) 0 := by
  have hd := ((second_smooth C h).differentiableAt (by simp)).hasFDerivAt
  rw [← hp] at hd
  have hc := ((hd.comp_hasDerivAt 0 hp').clm_apply hq').clm_apply hr'
  apply hc.congr_deriv
  simp only [Function.comp_apply,hp,hq,hr,map_neg,neg_apply,add_apply,third]
  ring

theorem H_second (h : ContDiffAt ℝ 2 u z.1) (i j : Index) :
    H C i (H C j (base u)) z = second C u z.1 (column i z) (column j z) := by
  have he : H C j (base u) =ᶠ[𝓝 z]
      (fun y => base (fderiv ℝ u) y (column j y)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (h.eventually (by simp))] with y hy
    exact H_base C j (hy.differentiableAt (by simp))
  have hd := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (base (fderiv ℝ u)) z := hd.comp _ differentiableAt_fst
  rw [H,he.fderiv_eq,fderiv_clm_apply hs ((smooth_column j).differentiable (by simp) z)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  change fderiv ℝ u z.1 (H C i (column j) z) +
    H C i (base (fderiv ℝ u)) z (column j z) = _
  rw [H_base C i hd,H_column,map_neg,second_apply]
  ring

theorem H_third (h : ContDiffAt ℝ ∞ u z.1) (i j k : Index) :
    H C i (H C j (H C k (base u))) z =
      third C u z.1 (column i z) (column j z) (column k z) := by
  let d := Horizontal.horizontal C i z
  let γ := fun t : ℝ => z + t • d
  have hd : HasDerivAt γ d 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)
  have h₀ : γ 0 = z := by simp [γ]
  have hv (l : Index) : HasDerivAt (fun t => column l (γ t))
      (-(C.Γ z.1 (column i z) (column l z))) 0 := by
    have hm := (((smooth_column l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd)
    rw [h₀,column_derivative] at hm
    exact hm
  have hv' := parallel_deriv C h (p := fun t => (γ t).1)
    (by rw [h₀]) (by rw [h₀]) (by rw [h₀]) hd.fst (hv j) (hv k)
  have hl := along_state ((smooth_H C j (smooth_H C k (smooth_base h))).differentiableAt
    (by simp)) d
  refine hl.unique (hv'.congr_of_eventuallyEq ?_)
  have hy : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 u (γ t).1 := by
    have hm := hd.continuousAt.fst.tendsto
    rw [h₀] at hm
    exact hm.eventually ((h.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  exact hy.mono fun t ht => H_second C (z := γ t) ht j k


theorem third_flip (h : ContDiffAt ℝ ∞ u z.1) (i j k : Index) :
    third C u z.1 (column i z) (column j z) (column k z) =
      third C u z.1 (column i z) (column k z) (column j z) := by
  rw [← H_third C h, ← H_third C h]
  apply H_local
  filter_upwards [continuous_fst.continuousAt.eventually
    ((h.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy
  rw [H_second C (z := y) hy,H_second C (z := y) hy,second_apply,second_apply,
    hy.isSymmSndFDerivAt (by norm_num),C.torsion]

theorem third_commute (h : ContDiffAt ℝ ∞ u z.1) (i j k : Index) :
    third C u z.1 (column i z) (column j z) (column k z) -
      third C u z.1 (column j z) (column i z) (column k z) =
      -fderiv ℝ u z.1 (C.curvature z.1 (column i z) (column j z) (column k z)) := by
  have he : H C k (base u) =ᶠ[𝓝 z]
      (fun y => base (fderiv ℝ u) y (column k y)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy
    exact H_base C k (hy.differentiableAt one_ne_zero)
  have hd := h.fderiv_right (m:=∞) (by simp)
  rw [← H_third C h, ← H_third C h,H_commute C i j (smooth_H C k (smooth_base h)),
    he.fderiv_eq,fderiv_clm_apply ((smooth_base (z:=z) hd).differentiableAt (by simp))
      ((smooth_column k).differentiable (by simp) z)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    column_derivative,Horizontal.action,neg_apply,map_neg]
  have hbase : fderiv ℝ (base (fderiv ℝ u)) z =
      (fderiv ℝ (fderiv ℝ u) z.1).comp (ContinuousLinearMap.fst ℝ E3 MetricConnection.Frame) :=
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp z
      ((ContinuousLinearMap.fst ℝ E3 MetricConnection.Frame).hasFDerivAt)).fderiv
  rw [hbase,ContinuousLinearMap.comp_apply]
  change _ + fderiv ℝ (fderiv ℝ u) z.1 0 (column k z) = _
  rw [map_zero,zero_apply,add_zero]
  rfl

variable {C} {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {p : X}
    (A : C.Exponential Φ p) {a R : ℝ}

open Kernel

theorem radial_first (v : E3) {s : ℝ} (hf : DifferentiableAt ℝ u (A.ray ((a*R) • v) s)) :
    fderiv ℝ (u ∘ chart A a R) (s • v) v =
      fderiv ℝ u (A.ray ((a*R) • v) s) (A.vel ((a*R) • v) s) := by
  have hf' : DifferentiableAt ℝ u (chart A a R (s • v)) := by rwa [radial_chart]
  have hg := hf'.comp _ ((chart_smooth A a R).differentiable (by simp) _)
  have hu : HasDerivAt (fun t : ℝ => t • v) v s := by simpa using (hasDerivAt_id' s).smul_const v
  have hd := hf.hasFDerivAt.comp_hasDerivAt s (A.tangent ((a*R) • v) s)
  refine (hg.hasFDerivAt.comp_hasDerivAt s hu).unique (hd.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => by simp [radial_chart]

theorem radial_second (v : E3) {s : ℝ} (hf : ContDiffAt ℝ 2 u (A.ray ((a*R) • v) s)) :
    fderiv ℝ (fderiv ℝ (u ∘ chart A a R)) (s • v) v v =
      second C u (A.ray ((a*R) • v) s) (A.vel ((a*R) • v) s) (A.vel ((a*R) • v) s) := by
  let w := (a*R) • v
  have hf' : ContDiffAt ℝ 2 u (chart A a R (s • v)) := by rwa [radial_chart]
  have hg : ContDiffAt ℝ 2 (u ∘ chart A a R) (s • v) :=
    hf'.comp _ (((chart_smooth A a R).of_le (by simp)).contDiffAt)
  have hu : HasDerivAt (fun t : ℝ => t • v) v s := by simpa using (hasDerivAt_id' s).smul_const v
  have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := (hd.comp_hasDerivAt s hu).clm_apply (hasDerivAt_const s v)
  simp only [map_zero,add_zero] at h₁
  have he := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := (he.comp_hasDerivAt s (A.tangent w s)).clm_apply (A.equation w s)
  have hs := (A.tangent w s).continuousAt.tendsto.eventually (hf.eventually (by simp))
  have hh := h₁.unique (h₂.congr_of_eventuallyEq
    (hs.mono fun _ h => radial_first A v (h.differentiableAt (by simp))))
  rw [hh,second_apply]
  simp only [Function.comp_apply,w,map_neg,sub_eq_add_neg]
  rfl

theorem radial_third (v : E3) (hf : ContDiffAt ℝ ∞ u (A.F 0)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ chart A a R))) 0 v v v =
      (a*R)^3 * third C u (A.F 0) (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 v)
        (fderiv ℝ A.F 0 v) := by
  let w := (a*R) • v
  have hf' : ContDiffAt ℝ ∞ u (chart A a R 0) := by simpa [chart]
  have hg := hf'.comp 0 ((chart_smooth A a R).contDiffAt)
  have hd := ((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)
  have h₁ := ((along_at hd v).clm_apply (hasDerivAt_const (0:ℝ) v)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [zero_add,map_zero,add_zero] at h₁
  have hy : ContDiffAt ℝ ∞ u (A.ray w 0) := by simpa [Exponential.ray]
  have h₂ := parallel_deriv C hy rfl rfl rfl (A.tangent w 0) (A.equation w 0) (A.equation w 0)
  have hs := (A.tangent w 0).continuousAt.tendsto.eventually
    ((hy.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have hh := h₁.unique (h₂.congr_of_eventuallyEq
    (hs.mono fun _ h => radial_second A v h))
  rw [hh]
  simp only [third,Exponential.ray,Exponential.vel,w,zero_smul,map_smul,smul_apply,smul_eq_mul]
  ring

theorem first_value (hf : ContDiffAt ℝ ∞ u (A.F 0)) (v : E3) :
    fderiv ℝ (u ∘ chart A a R) 0 v =
      a * R * fderiv ℝ u (A.F 0) (fderiv ℝ A.F 0 v) := by
  simpa [Exponential.ray,Exponential.vel,map_smul] using
    radial_first A (a := a) (R := R) (u := u) v (s := 0)
      (by simpa [Exponential.ray] using hf.differentiableAt (by simp))

theorem diagonal (hf : ContDiffAt ℝ ∞ u (A.F 0)) (v : E3) :
    fderiv ℝ (fderiv ℝ (u ∘ chart A a R)) 0 v v =
      (a * R)^2 * second C u (A.F 0) (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 v) := by
  have h := radial_second A (a := a) (R := R) (u := u) v (s := 0)
    (by simpa [Exponential.ray] using hf.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞))
  simp only [Exponential.ray,Exponential.vel,zero_smul,map_smul,smul_apply,smul_eq_mul] at h
  rw [h]
  ring

theorem second_value (hf : ContDiffAt ℝ ∞ u (A.F 0)) (v w : E3) :
    fderiv ℝ (fderiv ℝ (u ∘ chart A a R)) 0 v w =
      (a * R)^2 * second C u (A.F 0) (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 w) := by
  have hh : ContDiffAt ℝ ∞ u (chart A a R 0) := by simpa [chart]
  have hg := (hh.comp _ (chart_smooth A a R).contDiffAt).isSymmSndFDerivAt (by simp) w v
  have hs := C.hessian_symm hf (fderiv ℝ A.F 0 w) (fderiv ℝ A.F 0 v)
  rw [← second_eq C hf,← second_eq C hf] at hs
  have h := diagonal A (a := a) (R := R) hf (v+w)
  simp only [map_add,add_apply,hg,diagonal A hf,hs] at h
  linear_combination h / 2
end Derivatives

end StationaryEnds.RiemannianAppendix.Cut.Calibration
