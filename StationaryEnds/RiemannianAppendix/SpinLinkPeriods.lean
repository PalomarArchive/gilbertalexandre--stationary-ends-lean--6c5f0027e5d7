module

public import StationaryEnds.RiemannianAppendix.SpinLinkForm
public import StationaryEnds.RiemannianAppendix.SpinLinkPrimitive

/-!
# Linking periods on the planar cover of a torus
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {Y : Plane → E3} {p : ℝ → E3} {F : Plane → ℝ}

private theorem omega_line (hp : ContDiff ℝ 2 p) (hY : ContDiff ℝ 2 Y)
    (h : ∀ z t, Y z ≠ p t) (v : Plane) (s t : ℝ) :
    omega (fun z : Plane => normal (Y (z.2 • v) - p z.1)) (s,t) (1,0) (0,1) =
      omega (toCurve p) (Y (t • v),s) (0,1) (fderiv ℝ Y (t • v) v,0) := by
  let H : Plane → E3 × ℝ := fun z => (Y (z.2 • v),z.1)
  let L : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hd := ((hY.differentiable (by simp) (t • v)).hasFDerivAt.comp (s,t)
    L.hasFDerivAt).prodMk (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hq := (toCurve_smooth hp (h (t • v) s)).differentiableAt (by norm_num)
  have he := (hq.hasFDerivAt.comp (s,t) hd).fderiv
  change omega (toCurve p ∘ H) (s,t) (1,0) (0,1) = _
  rw [omega,omega]
  erw [he]
  simp [L,H]

theorem link_along (hp : ContDiff ℝ 2 p) (hY : ContDiff ℝ 2 Y)
    (h : ∀ z t, Y z ≠ p t)
    (hF : ∀ z, HasFDerivAt F (pullback Y (linkForm p) z) z)
    (hF' : ContDiff ℝ 2 F) (v : Plane) :
    Link p (fun t => Y (t • v)) = 4*π * (F v - F 0) := by
  let U : Plane → E3 := fun z => normal (Y (z.2 • v) - p z.1)
  have hU : ContDiff ℝ 2 U := contDiff_iff_contDiffAt.mpr fun z =>
    ((smooth_normal (sub_ne_zero.mpr (h (z.2 • v) z.1))).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp
      z (f := fun w : Plane => Y (w.2 • v) - p w.1) (by fun_prop)
  have hc : Continuous (fun z => omega U z (1,0) (0,1)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuous_omega ((hU.of_le (by simp : (1:ℕ∞ω) ≤ 2)).contDiffAt) _ _
  have hd (t : ℝ) :
      HasDerivAt (fun r => F (r • v)) (fderiv ℝ F (t • v) v) t := by
    have hv : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact (hF (t • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hv
  have hf := hF'.continuous_fderiv (by simp)
  have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ F (t • v) v) volume 0 1 :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [one_smul,zero_smul] at he
  rw [Link,← square_integral hc,← he,← intervalIntegral.integral_const_mul]
  refine Eq.trans (integral_rectangle zero_le_one hc.integrableOn_Icc) ?_
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [U]
  simp_rw [omega_line hp hY h]
  rw [(hF _).fderiv,pullback,ContinuousLinearMap.comp_apply,
    linkForm_apply hp (h _),mul_inv_cancel_left₀ (by positivity)]

private theorem link_increment (hp : ContDiff ℝ 2 p) (hp' : Function.Periodic p 1)
    (hY : ContDiff ℝ 2 Y) (h : ∀ z t, Y z ≠ p t)
    (hF : ∀ z, HasFDerivAt F (pullback Y (linkForm p) z) z)
    (hF' : ContDiff ℝ 2 F) (v : Plane) (hv : Function.Periodic Y v) :
    ∃ c : ℤ, ∀ z, F (z+v) = F z + c := by
  have ht : Function.Periodic (fun t : ℝ => Y (t • v)) 1 := by
    intro t
    simp only [add_smul,one_smul,hv (t • v)]
  obtain ⟨c,hc⟩ := link_degree hp (γ := fun t => Y (t • v)) (by fun_prop)
    hp' ht (fun s t => h _ _)
  rw [link_along hp hY h hF hF' v] at hc
  have he := mul_left_cancel₀ (by positivity : 4*π ≠ 0) hc
  refine ⟨c,fun z => ?_⟩
  rw [covering_shift hY hv hF,he]

theorem link_lift (hp : ContDiff ℝ 2 p) (hp' : Function.Periodic p 1)
    (hY : ContDiff ℝ 2 Y) (h₁ : Function.Periodic Y (1,0)) (h₂ : Function.Periodic Y (0,1))
    (h : ∀ z t, Y z ≠ p t) :
    ∃ (G : Plane → ℝ) (c d : ℤ), PeriodicLift G c d ∧
      ∀ z, HasFDerivAt G (pullback Y (linkForm p) z) z := by
  obtain ⟨G,hG,hG'⟩ := covering_primitive hY (fun z => linkForm_closed hp hp' (h z))
  obtain ⟨c,hc⟩ := link_increment hp hp' hY h hG' hG _ h₁
  obtain ⟨d,hd⟩ := link_increment hp hp' hY h hG' hG _ h₂
  exact ⟨G,c,d,⟨hG,hc,hd⟩,hG'⟩

theorem lattice_shift {a b : ℤ} (h : PeriodicLift F a b) (s t : ℤ) (z : Plane) :
    F (z+((s:ℝ),(t:ℝ))) = F z + ((s*a+t*b : ℤ):ℝ) := by
  let G : Plane → ℝ := fun y => F y - y.1 * a - y.2 * b
  have h₁ : Function.Periodic G (1,0) := by
    intro y
    unfold G
    rw [h.first]
    simp
    ring
  have h₂ : Function.Periodic G (0,1) := by
    intro y
    unfold G
    rw [h.second]
    simp
    ring
  have he := ((h₁.zsmul s).add_period (h₂.zsmul t)) z
  have hs : s • ((1,0):Plane) + t • ((0,1):Plane) = ((s:ℝ),(t:ℝ)) := by
    ext <;> simp
  rw [hs] at he
  unfold G at he
  simp only [Prod.fst_add,Prod.snd_add] at he
  push_cast
  linarith

theorem link_lattice (hp : ContDiff ℝ 2 p) (hY : ContDiff ℝ 2 Y) (h : ∀ z t, Y z ≠ p t)
    {c d : ℤ} (hF : PeriodicLift F c d)
    (hF' : ∀ z, HasFDerivAt F (pullback Y (linkForm p) z) z) (s t : ℤ) :
    Link p (fun r => Y (r • ((s:ℝ),(t:ℝ)))) = 4*π * ((s*c+t*d : ℤ):ℝ) := by
  have he := lattice_shift hF s t 0
  rw [zero_add] at he
  rw [link_along hp hY h hF' hF.smooth,he,add_sub_cancel_left]

end StationaryEnds.RiemannianAppendix.Cut.Spin
