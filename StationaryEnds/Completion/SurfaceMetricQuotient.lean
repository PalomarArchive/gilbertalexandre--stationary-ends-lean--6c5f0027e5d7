module

public import StationaryEnds.Completion.SurfaceDiagonal

/-!
# Singular quotients for the symmetric metric chord

Positive definiteness gives a uniform lower bound on each chord over
the compact level. Dividing a function vanishing to second order by the
regularized chord produces a bounded kernel with integrable tangent slope.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} (C : MetricConnection g)
  {N : E3 → E3} {F : PairSpace → ℝ}

include C in
theorem metric_lower (hs : IsCompact S) (hne : S.Nonempty) :
    ∃ b > (0:ℝ), ∀ x ∈ S, ∀ v, b * ‖v‖^2 ≤ g x v v := by
  let K := S ×ˢ sphere (0:E3) 1
  have hk : K.Nonempty := hne.prod ⟨ev 0,by simp [ev_norm]⟩
  have hc : Continuous (fun p : PairSpace => g p.1 p.2 p.2) :=
    ((C.smooth.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨p,hp,hm⟩ := (hs.prod (isCompact_sphere (0:E3) 1)).exists_isMinOn hk hc.continuousOn
  have hn : ‖p.2‖ = 1 := by simpa using hp.2
  refine ⟨g p.1 p.2 p.2,C.pos _ _ (norm_pos_iff.mp (by rw [hn]; exact one_pos)),?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have h := norm_pos_iff.mpr hv
  have he : ‖v‖⁻¹ • v ∈ sphere (0:E3) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ h.ne']
  have hq := mul_le_mul_of_nonneg_right (hm (show (x,‖v‖⁻¹ • v) ∈ K from ⟨hx,he⟩))
    (sq_nonneg ‖v‖)
  refine hq.trans_eq ?_
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

include C in
theorem span_lower (hs : IsCompact S) (hne : S.Nonempty) :
    ∃ b > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, b * ‖x-y‖^2 ≤ spanSq g x y := by
  obtain ⟨b,hb,h⟩ := metric_lower C hs hne
  refine ⟨b,hb,fun x hx y hy => ?_⟩
  unfold spanSq
  linarith [h _ hx (x-y),h _ hy (x-y)]

include C in
theorem span_short (S : Set E3) : Short S (fun p => spanSq g p.1 p.2) :=
  let d := delta_thin S
  have h₁ : Joint S (fun p => g p.1) := fun _ _ _ _ =>
    (C.smooth.comp contDiff_fst).contDiffAt.of_le (by simp)
  have h₂ : Joint S (fun p => g p.2) := fun _ _ _ _ =>
    (C.smooth.comp contDiff_snd).contDiffAt.of_le (by simp)
  (((d.pair h₁).apply d).add ((d.pair h₂).apply d)).div 2

theorem quotient_bound_metric {d b A B r u w z : ℝ}
    (hb : 0 < b) (ha : 0 < A) (hB : 0 < B) (hr : 0 ≤ r)
    (hd : b*r^2 ≤ d) (hp : 0 < d) (hu : |u| ≤ A*r^2)
    (hw : |w| ≤ A*r) (hz : |z| ≤ B*r) :
    |(w*d-u*z)/d^2| * r ≤ A/b + A*B/b^2 := by
  rw [abs_div,abs_of_nonneg (sq_nonneg d),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (|w| * d + |u| * |z|)*r := by
      refine mul_le_mul_of_nonneg_right ?_ hr
      simpa [abs_mul,abs_of_pos hp] using abs_sub (w*d) (u*z)
    _ ≤ (A*r*d + A*r^2*(B*r))*r := by gcongr
    _ = A/b * (b*r^2)*d + A*B/b^2 * (b*r^2)*(b*r^2) := by field_simp
    _ ≤ A/b*d*d + A*B/b^2*d*d := by gcongr
    _ = _ := by ring

include C in
theorem span_add_pos {x y : E3} {t : ℝ} (ht : 0 ≤ t) (hd : 0 < chord x y + t) :
    0 < spanSq g x y + t := by
  rcases eq_or_ne x y with h|h
  · simpa [h,chord,spanSq] using hd
  exact add_pos_of_pos_of_nonneg (spanSq_pos C h) ht

include C in
theorem Short.divide (H : Short S F) (G : Embedded S N) :
    Tame S N (fun t x y => F (x,y) / (spanSq g x y + t)) := by
  have D := span_short C S
  obtain ⟨b,hb,hl⟩ := span_lower C G.compact G.connected.nonempty
  obtain ⟨A,ha,a⟩ := H.bounds G.compact
  obtain ⟨B,hB,c⟩ := D.bounds G.compact
  refine ⟨⟨?_,A/b + A*B/b^2,by positivity,?_⟩,A/b,by positivity,?_⟩
  · intro t ht x hx y hy hd
    have hu := ((H.smooth x hx y hy).comp (f := Prod.snd) (t,x,y) contDiffAt_snd).of_le
      (by simp : (1:WithTop ℕ∞) ≤ 2)
    have hc := ((D.smooth x hx y hy).comp (f := Prod.snd) (t,x,y) contDiffAt_snd).of_le
      (by simp : (1:WithTop ℕ∞) ≤ 2)
    exact hu.div (hc.add contDiffAt_fst) (span_add_pos C ht.1 hd).ne'
  · intro t ht x hx y hy v hv _
    have hi : DifferentiableAt ℝ (fun z => F (z,y)) x :=
      ((H.smooth x hx y hy).differentiableAt (by simp)).comp
        (f := fun z => (z,y)) x (by fun_prop)
    have hj := ((spanSq_smooth C y).differentiable (by simp) x).hasFDerivAt.add_const t
    have hp := add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht.1
    rw [divide_deriv hi hj.differentiableAt hp.ne',hj.fderiv]
    exact quotient_bound_metric hb ha hB (norm_nonneg _)
      ((hl x hx y hy).trans (le_add_of_nonneg_right ht.1.le)) hp (a x hx y hy).1
      ((H.first hx hy hv).trans (a x hx y hy).2)
      ((D.first hx hy hv).trans (c x hx y hy).2)
  · intro t ht x hx y hy
    by_cases he : spanSq g x y + t = 0
    · simp only [he,div_zero,abs_zero]
      positivity
    have hp : 0 < spanSq g x y + t := lt_of_le_of_ne
      (add_nonneg (spanSq_nn C x y) ht.1) (Ne.symm he)
    rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hb]
    calc
      _ ≤ A * ‖x-y‖^2 * b :=
        mul_le_mul_of_nonneg_right (a x hx y hy).1 hb.le
      _ = A * (b*‖x-y‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hl x hx y hy).trans
        (le_add_of_nonneg_right ht.1)) ha.le

theorem Tame.finset {ι : Type} (I : Finset ι) {H : ι → Family}
    (h : ∀ i, Tame S N (H i)) :
    Tame S N (fun t x y => ∑ i ∈ I, H i t x y) := by
  classical
  induction I using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Tame.const N S 0
  | @insert i I hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Tame.div {f : Family} (H : Tame S N f) (a : ℝ) :
    Tame S N (fun t x y => f t x y / a) := by
  simpa only [div_eq_mul_inv] using H.mul (Tame.const N S a⁻¹)

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
