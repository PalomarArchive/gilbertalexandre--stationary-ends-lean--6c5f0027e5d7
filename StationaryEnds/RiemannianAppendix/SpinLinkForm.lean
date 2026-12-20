module

public import StationaryEnds.RiemannianAppendix.SpinLinkAngular

/-!
# The closed linking one-form on the complement of a periodic curve
-/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 6
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

/-- Integrating a contracted area form along one period. -/
def transgression (q : E3 × ℝ → E3) (p : E3) : E3 →L[ℝ] ℝ :=
  ∫ t in (0:ℝ)..1, contraction q (p,t)

private theorem symmetric_integral_of_period
    (D : ℝ → E3 →L[ℝ] E3 →L[ℝ] ℝ) (hd' : ContinuousOn D (uIcc 0 1))
    (u v : E3) (g : ℝ → ℝ) (hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt g (D t u v - D t v u) t)
    (he : g 1 = g 0) :
    (∫ t in (0:ℝ)..1, D t) u v = (∫ t in (0:ℝ)..1, D t) v u := by
  have hi : IntervalIntegrable D volume 0 1 := hd'.intervalIntegrable
  have hi' (w : E3) : IntervalIntegrable (fun t => D t w) volume 0 1 :=
    (hd'.clm_apply continuousOn_const).intervalIntegrable
  have hi'' (w z : E3) : IntervalIntegrable (fun t => D t w z) volume 0 1 :=
    ((hd'.clm_apply continuousOn_const).clm_apply continuousOn_const).intervalIntegrable
  rw [ContinuousLinearMap.intervalIntegral_apply hi,
    ContinuousLinearMap.intervalIntegral_apply hi,
    ContinuousLinearMap.intervalIntegral_apply (hi' u),
    ContinuousLinearMap.intervalIntegral_apply (hi' v),← sub_eq_zero,
    ← intervalIntegral.integral_sub (hi'' u v) (hi'' v u),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hi'' u v).sub (hi'' v u)),he,sub_self]


private theorem period_smooth {U : Set E3} (hU : IsOpen U) {p : E3} (hp : p ∈ U)
    {F : E3 → ℝ → E3 →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ uIcc 0 1)) :
    ContDiffAt ℝ 1 (fun x => ∫ t in (0:ℝ)..1, F x t) p ∧
    (fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, F x t) p =
      ∫ t in (0:ℝ)..1, fderiv ℝ (fun y => F y t) p) ∧
    ContinuousOn (fun t => fderiv ℝ (fun y => F y t) p) (uIcc 0 1) := by
  have hn := hU.mem_nhds hp
  have hc := ContDiffOn.parametric_intervalIntegral
    (f := F) (μ := volume) (a := 0) (b := 1) (n := 1) hU hF
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := F) (μ := volume) (a := 0) (b := 1) hn hF
  have he := (ContDiffOn.fderiv_left (f := F) (n := 0) hU hF).continuousOn
  exact ⟨hc.contDiffAt hn,hd.fderiv,he.comp
    (f := fun t : ℝ => (p,t)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ ht => ⟨hp,ht⟩)⟩

theorem transgression_closed {q : E3 × ℝ → E3} {p : E3}
    (hq : ∀ t : ℝ, ContDiffAt ℝ 2 q (p,t))
    (hu : ∀ t : ℝ, ∀ᶠ z in 𝓝 (p,t), ‖q z‖ = 1)
    (hp : Function.Periodic q (0,1)) : Stokes.ClosedAt (transgression q) p := by
  let T := uIcc (0:ℝ) 1
  let F := fun x : E3 => fun t : ℝ => contraction q (x,t)
  have ho : IsOpen {z | ContDiffAt ℝ 2 q z} := isOpen_iff_mem_nhds.mpr
    fun _ hz => (show ContDiffAt ℝ 2 q _ from hz).eventually (by simp)
  have hs : ({p} : Set E3) ×ˢ T ⊆ {z | ContDiffAt ℝ 2 q z} := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    change x = p at hx
    subst x
    exact hq t
  obtain ⟨U,V,hU,_,hUp,hV,hq'⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_uIcc ho hs
  have hp' := singleton_subset_iff.mp hUp
  have hF : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ T) := fun z hz =>
    (contraction_smooth (hq' ⟨hz.1,hV hz.2⟩)).contDiffWithinAt
  obtain ⟨hc,hd,hd'⟩ := period_smooth hU hp' hF
  refine ⟨hc,?_⟩
  intro u v
  let D := fun t => fderiv ℝ (fun y => F y t) p
  change fderiv ℝ (transgression q) p = ∫ t in (0:ℝ)..1, D t at hd
  have hder (t : ℝ) (_ : t ∈ T) : HasDerivAt (fun s => omega q (p,s) (u,0) (v,0))
      (D t u v - D t v u) t := contraction_curl (hq t) (hu t) u v
  have he : omega q (p,1) (u,0) (v,0) = omega q (p,0) (u,0) (v,0) := by
    have he' : (p,(0:ℝ))+(0,1) = (p,1) := by simp
    have hh : DifferentiableAt ℝ q ((p,(0:ℝ))+(0,1)) := by
      rw [he']
      exact (hq 1).differentiableAt (by norm_num)
    rw [← he',omega,omega,hp,periodic_derivative hp hh]
  rw [hd]
  exact symmetric_integral_of_period D hd' u v _ hder he

def toCurve (p : ℝ → E3) (z : E3 × ℝ) : E3 := normal (z.1 - p z.2)

/-- Division by the area of the unit sphere makes all periods integral. -/
def linkForm (p : ℝ → E3) : Stokes.Form E3 :=
  (4*π)⁻¹ • transgression (toCurve p)

variable {p : ℝ → E3} {x : E3}

theorem toCurve_smooth (hp : ContDiff ℝ 2 p) {t : ℝ} (h : x ≠ p t) :
    ContDiffAt ℝ 2 (toCurve p) (x,t) :=
  ((smooth_normal (sub_ne_zero.mpr h)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp _
    (f := fun z : E3 × ℝ => z.1 - p z.2) (by fun_prop)

theorem linkForm_closed (hp : ContDiff ℝ 2 p) (hp' : Function.Periodic p 1)
    (h : ∀ t, x ≠ p t) : Stokes.ClosedAt (linkForm p) x := by
  have hn (t : ℝ) : ∀ᶠ z in 𝓝 (x,t), ‖toCurve p z‖ = 1 := by
    have hh : ∀ᶠ z : E3 × ℝ in 𝓝 (x,t), z.1 ≠ p z.2 :=
      (isOpen_ne_fun continuous_fst (hp.continuous.comp continuous_snd)).mem_nhds (h t)
    exact hh.mono fun _ hy => normal_unit (sub_ne_zero.mpr hy)
  have ht : Function.Periodic (toCurve p) (0,1) :=
    fun z => by simp [toCurve,hp' z.2]
  have H := transgression_closed (fun t => toCurve_smooth hp (h t)) hn ht
  refine ⟨contDiffAt_const.smul H.1,fun u v => ?_⟩
  rw [linkForm,((H.1.differentiableAt one_ne_zero).hasFDerivAt.const_smul _).fderiv]
  simp only [smul_apply, H.2 u v]

theorem linkForm_apply (hp : ContDiff ℝ 2 p) (h : ∀ t, x ≠ p t) (v : E3) :
    linkForm p x v = (4*π)⁻¹ *
      ∫ t in (0:ℝ)..1, omega (toCurve p) (x,t) (0,1) (v,0) := by
  have hc : Continuous (fun t => contraction (toCurve p) (x,t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (contraction_smooth (toCurve_smooth hp (h t))).continuousAt.comp
        (f := fun s => (x,s)) (by fun_prop)
  change (4*π)⁻¹ * transgression (toCurve p) x v = _
  rw [transgression,ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  simp_rw [contraction_apply]

end StationaryEnds.RiemannianAppendix.Cut.Spin
