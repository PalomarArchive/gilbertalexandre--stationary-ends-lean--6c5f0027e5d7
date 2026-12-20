module

public import StationaryEnds.RiemannianAppendix.SpinLinkTorus

/-!
# Closedness of the angular area form
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : E → E3} {x : E}

theorem omega_smooth (hn : ContDiffAt ℝ 2 n x) (u v : E) :
    ContDiffAt ℝ 1 (fun y => omega n y u v) x := by
  have hc := hn.fderiv_right (m := 1) (by norm_num)
  have ht := hn.of_le (by simp : (1:ℕ∞ω) ≤ 2)
  unfold omega
  simp_rw [← cross_dot]
  exact ((smooth_cross.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp x
    (ht.prodMk (hc.clm_apply contDiffAt_const))).inner ℝ
      (hc.clm_apply contDiffAt_const)

private theorem omega_derivative (hn : ContDiffAt ℝ 2 n x)
    (hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (u v w : E) :
    fderiv ℝ (fun y => omega n y v w) x u =
      Degree.triple (n x) (fderiv ℝ (fderiv ℝ n) x u v) (fderiv ℝ n x w) +
      Degree.triple (n x) (fderiv ℝ n x v) (fderiv ℝ (fderiv ℝ n) x u w) := by
  have hd := hn.differentiableAt (by norm_num)
  have hc := (hn.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hm (a : E) : DifferentiableAt ℝ (fun y => fderiv ℝ n y a) x :=
    hc.clm_apply (differentiableAt_const _)
  have he : Degree.triple (fderiv ℝ n x u) (fderiv ℝ n x v) (fderiv ℝ n x w) = 0 := by
    rw [Degree.projected_area _ hu.self_of_nhds (d_unit hd hu v) (d_unit hd hu w),
      Degree.height2,real_inner_comm (n x),d_unit hd hu u,zero_mul]
  unfold omega
  simp_rw [← cross_dot]
  rw [d_inner (diff_cross hd (hm v)) (hm w),derivative_cross hd (hm v),
    fderiv_clm_apply hc (differentiableAt_const _),
    fderiv_clm_apply hc (differentiableAt_const _),inner_add_left,cross_dot,he]
  simp

theorem omega_closed (hn : ContDiffAt ℝ 2 n x)
    (hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (u v w : E) :
    fderiv ℝ (fun y => omega n y w v) x u -
      fderiv ℝ (fun y => omega n y w u) x v =
        fderiv ℝ (fun y => omega n y u v) x w := by
  have hs := hn.isSymmSndFDerivAt (by simp)
  rw [omega_derivative hn hu,omega_derivative hn hu,omega_derivative hn hu,
    hs u v,hs u w,hs v w,Degree.triple_swap (n x) (fderiv ℝ (fderiv ℝ n) x w v)
      (fderiv ℝ n x u)]
  ring

/-- Contract a two-form with the velocity of the periodic parameter. -/
def contraction (q : E3 × ℝ → E3) (z : E3 × ℝ) : E3 →L[ℝ] ℝ :=
  (innerSL ℝ (cross (q z) (fderiv ℝ q z (0,1)))).comp
    ((fderiv ℝ q z).comp (ContinuousLinearMap.inl ℝ E3 ℝ))

theorem contraction_apply (q : E3 × ℝ → E3) (z : E3 × ℝ) (v : E3) :
    contraction q z v = omega q z (0,1) (v,0) :=
  cross_dot _ _ _

theorem contraction_smooth {q : E3 × ℝ → E3} {z : E3 × ℝ}
    (hq : ContDiffAt ℝ 2 q z) :
    ContDiffAt ℝ 1 (contraction q) z := by
  have hc := hq.fderiv_right (m := 1) (by norm_num)
  have ht := hq.of_le (by simp : (1:ℕ∞ω) ≤ 2)
  have hs : ContDiffAt ℝ 1
      (fun y => cross (q y) (fderiv ℝ q y (0,1))) z :=
    ((smooth_cross.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp z
      (ht.prodMk (hc.clm_apply contDiffAt_const)))
  exact ((innerSL ℝ).contDiff.contDiffAt.comp z hs).clm_comp
    (hc.clm_comp contDiffAt_const)

variable {q : E3 × ℝ → E3} {p : E3} {t : ℝ}

private theorem contraction_derivative (hq : ContDiffAt ℝ 2 q (p,t)) (u v : E3) :
    fderiv ℝ (fun y => contraction q (y,t)) p u v =
      fderiv ℝ (fun z => omega q z (0,1) (v,0)) (p,t) (u,0) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p)
  have hd := ((contraction_smooth hq).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v (p,t))).fderiv
  simp only [contraction_apply,ContinuousLinearMap.comp_zero,zero_add] at he
  rw [he]
  exact DFunLike.congr_fun (DFunLike.congr_fun (hd.comp p hi).fderiv u) v

theorem contraction_curl (hq : ContDiffAt ℝ 2 q (p,t))
    (h : ∀ᶠ z in 𝓝 (p,t), ‖q z‖ = 1) (u v : E3) :
    HasDerivAt (fun s => omega q (p,s) (u,0) (v,0))
      (fderiv ℝ (fun y => contraction q (y,t)) p u v -
        fderiv ℝ (fun y => contraction q (y,t)) p v u) t := by
  rw [contraction_derivative hq,contraction_derivative hq,omega_closed hq h]
  exact ((omega_smooth hq (u,0) (v,0)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))

end StationaryEnds.RiemannianAppendix.Cut.Spin
