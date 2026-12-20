module

public import StationaryEnds.RiemannianAppendix.DegreeAlternating

/-!
# Pullback primitives and their derivatives
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

def tripleL (d : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (triple d)
      (by intros; simp only [triple,PiLp.add_apply]; ring)
      (by intros; simp only [triple,PiLp.smul_apply,smul_eq_mul]; ring)
      (by intros; simp only [triple,PiLp.add_apply]; ring)
      (by intros; simp only [triple,PiLp.smul_apply,smul_eq_mul]; ring)))

theorem tripleL_apply (d u v : E3) : tripleL d u v = triple d u v := rfl

private theorem jac3_add (d u v w t : Quat) :
    jac3 d (u+v) w t = jac3 d u w t + jac3 d v w t := by
  simp only [jac3,triple,Prod.fst_add,Prod.snd_add,PiLp.add_apply]
  ring

private theorem jac3_smul (d u v w : Quat) (t : ℝ) :
    jac3 d (t • u) v w = t * jac3 d u v w := by
  simp only [jac3,triple,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul]
  ring

private def jac3L₂ (d u : Quat) : Quat →L[ℝ] Quat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (jac3 d u)
      (fun v w t => by rw [jac3_cycle, jac3_add, jac3_cycle d u v,jac3_cycle d u w])
      (fun t v w => by rw [jac3_cycle,jac3_smul,jac3_cycle d u v,smul_eq_mul])
      (fun v w t => by rw [← jac3_cycle d (w+t),jac3_add,←jac3_cycle d w,←jac3_cycle d t])
      (fun t v w => by rw [← jac3_cycle d (t • w),jac3_smul,←jac3_cycle d w,smul_eq_mul])))

private def jac3L (d : Quat) : Quat →L[ℝ] Quat →L[ℝ] Quat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := jac3L₂ d
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro w
      apply ContinuousLinearMap.ext
      intro t
      exact jac3_add d u v w t
    map_smul' := by
      intro t u
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      exact jac3_smul d u v w t }

private theorem jac3L_apply (d u v w : Quat) : jac3L d u v w = jac3 d u v w := rfl

def height3L (d : Quat) : Quat →L[ℝ] ℝ :=
  d.1 • ContinuousLinearMap.fst ℝ ℝ E3 +
    (innerSL ℝ d.2).comp (ContinuousLinearMap.snd ℝ ℝ E3)

theorem height3L_apply (d y : Quat) : height3L d y = height3 d y := rfl

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y} {b : ℝ → ℝ}

/-- For the surface Stokes formula the pulled-back one-form is bundled. -/
def oneForm (d : E3) (b : ℝ → ℝ) (U : Y → E3) (x : Y) : Y →L[ℝ] ℝ :=
  b (height2 d (U x)) • (tripleL d (U x)).comp (fderiv ℝ U x)

theorem oneForm_apply (d : E3) (U : Y → E3) (x v : Y) :
    oneForm d b U x v = form2 d b U x v := rfl

theorem oneForm_smooth (d : E3) (hb : ContDiff ℝ 1 b) {U : Y → E3}
    (hU : ContDiffAt ℝ 2 U x) : ContDiffAt ℝ 1 (oneForm d b U) x := by
  have hu := hU.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  exact (hb.contDiffAt.comp x
    ((innerSL ℝ d).contDiff.contDiffAt.comp x hu)).smul
      (((tripleL d).contDiff.contDiffAt.comp x hu).clm_comp
        (hU.fderiv_right (by norm_num)))

theorem form3_smooth (d : Quat) (hb : ContDiff ℝ 1 b) {U : E3 → Quat}
    {p : E3} (hU : ContDiffAt ℝ 2 U p) (u v : E3) :
    ContDiffAt ℝ 1 (fun y => form3 d b U y u v) p := by
  have hu := hU.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ U) p := hU.fderiv_right (by norm_num)
  exact (hb.contDiffAt.comp p ((height3L d).contDiff.contDiffAt.comp p hu)).mul
    ((((jac3L d).contDiff.contDiffAt.comp p hu).clm_apply (hd.clm_apply contDiffAt_const)).clm_apply
      (hd.clm_apply contDiffAt_const))

theorem tangent2 {U : Y → E3} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1) (v : Y) : ⟪U x, fderiv ℝ U x v⟫ = 0 := by
  have he : (fun y => ⟪U y,U y⟫) =ᶠ[𝓝 x] fun _ => 1 :=
    h.mono fun _ hu => by simp [hu]
  have ha := (hU.hasFDerivAt.inner ℝ hU.hasFDerivAt).fderiv
  rw [he.fderiv_eq, fderiv_fun_const] at ha
  have hv := DFunLike.congr_fun ha v
  simp [fderivInnerCLM_apply,real_inner_comm (fderiv ℝ U x v)] at hv
  rw [real_inner_comm]
  linarith only [hv]

theorem tangent3 {U : Y → Quat} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, unit (U y)) (v : Y) : orthogonal (U x) (fderiv ℝ U x v) := by
  have he : (fun y => (U y).1*(U y).1 + ⟪(U y).2,(U y).2⟫) =ᶠ[𝓝 x] fun _ => 1 :=
    h.mono fun _ hu => by simpa only [real_inner_self_eq_norm_sq,← sq,unit] using hu
  have hd := hU.hasFDerivAt
  have ha := ((hd.fst.fun_mul hd.fst).fun_add (hd.snd.inner ℝ hd.snd)).fderiv
  rw [he.fderiv_eq, fderiv_fun_const] at ha
  have hv := DFunLike.congr_fun ha v
  simp [fderivInnerCLM_apply,real_inner_comm (U x).2] at hv
  unfold orthogonal
  linarith only [hv]

private theorem dform2 (d : E3) (hb : ContDiff ℝ 1 b) {U : Y → E3}
    (hU : ContDiffAt ℝ 2 U x) (u v : Y) :
    fderiv ℝ (fun y => form2 d b U y v) x u =
      deriv b (height2 d (U x)) * height2 d (fderiv ℝ U x u) *
        triple d (U x) (fderiv ℝ U x v) +
      b (height2 d (U x)) * (triple d (fderiv ℝ U x u) (fderiv ℝ U x v) +
        triple d (U x) (fderiv ℝ (fderiv ℝ U) x u v)) := by
  have hu := (hU.differentiableAt (by norm_num)).hasFDerivAt
  have hd := ((hU.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hz := (innerSL ℝ d).hasFDerivAt.comp x hu
  have hm := ((hb.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt x hz
  have ht := ((tripleL d).hasFDerivAt.comp x hu).clm_apply
    (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x))
  have H := DFunLike.congr_fun (hm.fun_mul ht).fderiv u
  refine H.trans ?_
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,
    zero_apply,map_zero,zero_add,smul_eq_mul,tripleL_apply,
    innerSL_apply_apply,height2]
  ring

private theorem dform3 (d : Quat) (hb : ContDiff ℝ 1 b) {U : E3 → Quat}
    {p : E3} (hU : ContDiffAt ℝ 2 U p) (u v w : E3) :
    fderiv ℝ (fun y => form3 d b U y v w) p u =
      deriv b (height3 d (U p)) * height3 d (fderiv ℝ U p u) *
        jac3 d (U p) (fderiv ℝ U p v) (fderiv ℝ U p w) +
      b (height3 d (U p)) * (jac3 d (fderiv ℝ U p u) (fderiv ℝ U p v) (fderiv ℝ U p w) +
        jac3 d (U p) (fderiv ℝ (fderiv ℝ U) p u v) (fderiv ℝ U p w) +
        jac3 d (U p) (fderiv ℝ U p v) (fderiv ℝ (fderiv ℝ U) p u w)) := by
  have hu := (hU.differentiableAt (by norm_num)).hasFDerivAt
  have hd := ((hU.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hz := (height3L d).hasFDerivAt.comp p hu
  have hm := ((hb.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt p hz
  have ht := (((jac3L d).hasFDerivAt.comp p hu).clm_apply
    (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v p))).clm_apply
    (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w p))
  have H := DFunLike.congr_fun (hm.fun_mul ht).fderiv u
  refine H.trans ?_
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,
    zero_apply,map_zero,zero_add,smul_eq_mul,jac3L_apply,height3L_apply]
  ring

theorem form2_derivative {d : E3} (hd : ‖d‖ = 1) (hb : ContDiff ℝ 1 b)
    {U : Y → E3} (hU : ContDiffAt ℝ 2 U x) (h : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1) (u v : Y) :
    fderiv ℝ (fun y => form2 d b U y v) x u -
      fderiv ℝ (fun y => form2 d b U y u) x v =
    multiplier 2 b (height2 d (U x)) * triple (U x) (fderiv ℝ U x u) (fderiv ℝ U x v) := by
  have ht := tangent2 (hU.differentiableAt (by norm_num)) h
  have hsym := hU.isSymmSndFDerivAt (by simp)
  rw [dform2 d hb hU,dform2 d hb hU,hsym u v,
    triple_swap d (fderiv ℝ U x v) (fderiv ℝ U x u),
    ← differential_area hd h.self_of_nhds (ht u) (ht v)]
  ring

theorem form3_derivative {d : Quat} (hd : unit d) (hb : ContDiff ℝ 1 b)
    {U : E3 → Quat} {p : E3} (hU : ContDiffAt ℝ 2 U p)
    (h : ∀ᶠ y in 𝓝 p, unit (U y)) (u v w : E3) :
    fderiv ℝ (fun y => form3 d b U y v w) p u +
      fderiv ℝ (fun y => form3 d b U y w u) p v +
      fderiv ℝ (fun y => form3 d b U y u v) p w =
    multiplier 3 b (height3 d (U p)) *
      jac3 (U p) (fderiv ℝ U p u) (fderiv ℝ U p v) (fderiv ℝ U p w) := by
  have ht := tangent3 (hU.differentiableAt (by norm_num)) h
  have hsym := hU.isSymmSndFDerivAt (by simp)
  rw [dform3 d hb hU,dform3 d hb hU,dform3 d hb hU,hsym u v,hsym v w,hsym w u,
    jac3_cycle d (fderiv ℝ U p v) (fderiv ℝ U p w) (fderiv ℝ U p u),
    jac3_cycle d (fderiv ℝ U p w) (fderiv ℝ U p u) (fderiv ℝ U p v),
    jac3_swap d (U p) (fderiv ℝ U p w) (fderiv ℝ (fderiv ℝ U) p v u),
    jac3_swap d (U p) (fderiv ℝ U p u) (fderiv ℝ (fderiv ℝ U) p w v),
    jac3_swap d (U p) (fderiv ℝ U p v) (fderiv ℝ (fderiv ℝ U) p u w),
    ← differential_volume hd h.self_of_nhds (ht u) (ht v) (ht w)]
  ring

end StationaryEnds.RiemannianAppendix.Cut.Degree
