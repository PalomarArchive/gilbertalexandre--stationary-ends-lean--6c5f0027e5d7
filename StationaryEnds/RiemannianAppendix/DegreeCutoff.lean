module

public import StationaryEnds.RiemannianAppendix.DegreePrimitive

/-!
# A radial primitive with prescribed cap error
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {a : ℝ} {n : ℕ} {b : ℝ → ℝ}

private theorem radius_pos (ha : 0 < a) (ha' : a < 1) : 0 < 1-a^2 := by
  nlinarith

private theorem gap (h : Southern n b) (hn : 0 < n) (ha : 0 < a) (ha' : a < 1) :
    (b a + b (-a)) * (√(1-a^2))^n = 2 * b 0 := by
  let H : ℝ → ℝ := fun z => (b z + b (-z)) * (√(1-z^2))^n
  have hd (z : ℝ) (hz : z ∈ Icc 0 a) : HasDerivAt H 0 z := by
    have h₁ := hz.2.trans_lt ha'
    have h₂ : -z < 1 := by linarith [hz.1]
    have h₃ : 0 < 1-z^2 := by nlinarith [hz.1]
    have h₄ := Real.sqrt_pos.mpr h₃
    have h₅ := Real.sq_sqrt h₃.le
    have h₆ := h.mult z h₁
    have h₇ := h.mult (-z) h₂
    unfold multiplier at h₆ h₇
    have h₈ : (1-z^2) * (deriv b z - deriv b (-z)) =
        (n:ℝ) * z * (b z + b (-z)) := by linear_combination h₇ - h₆
    have hb := (h.diff _ h₁).hasDerivAt.add
      ((h.diff _ h₂).hasDerivAt.comp z (hasDerivAt_id' z).neg)
    have hr := ((((hasDerivAt_id' z).pow 2).const_sub 1).sqrt h₃.ne').pow n
    convert hb.mul hr using 1
    · rfl
    · simp only [Pi.pow_apply, Pi.add_apply, Function.comp_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_neg]
      rw [show (√(1-z^2))^n = (√(1-z^2))^(n-1)*√(1-z^2) by
        rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      rw [h₅]
      linear_combination -(√(1-z^2))^(n-1) * h₈
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) ha
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have hh : H a = H 0 := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp hz.symm).resolve_right (by linarith)
  simpa [H,two_mul] using hh

private theorem splice {f g : ℝ → ℝ}
    (hf : ∀ z ≤ a, DifferentiableAt ℝ f z ∧ ContinuousAt (deriv f) z)
    (hg : ∀ z ≥ a, DifferentiableAt ℝ g z ∧ ContinuousAt (deriv g) z)
    (he : f a = g a) (he' : deriv f a = deriv g a) :
    ∃ B : ℝ → ℝ, ContDiff ℝ 1 B ∧
      (∀ z ≤ a, B z = f z ∧ deriv B z = deriv f z) ∧
      (∀ z ≥ a, B z = g z ∧ deriv B z = deriv g z) := by
  let B : ℝ → ℝ := fun z => if z ≤ a then f z else g z
  have hL (z : ℝ) (hz : z ≤ a) : B z = f z := ite_eq_left hz
  have hR (z : ℝ) (hz : a ≤ z) : B z = g z := by
    rcases hz.eq_or_lt with rfl | h
    · exact (hL _ le_rfl).trans he
    exact ite_eq_right (not_le.mpr h)
  have ha : HasDerivAt B (deriv f a) a := by
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
    apply HasDerivWithinAt.union
    · exact (hf _ le_rfl).1.hasDerivAt.hasDerivWithinAt.congr hL (hL _ le_rfl)
    · rw [he']
      exact (hg _ le_rfl).1.hasDerivAt.hasDerivWithinAt.congr hR (hR _ le_rfl)
  have hdL (z : ℝ) (hz : z ≤ a) : HasDerivAt B (deriv f z) z := by
    rcases hz.eq_or_lt with rfl | h
    · exact ha
    apply (hf _ hz).1.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy using hL _ hy.le
  have hdR (z : ℝ) (hz : a ≤ z) : HasDerivAt B (deriv g z) z := by
    rcases hz.eq_or_lt with rfl | h
    · rwa [← he']
    apply (hg _ hz).1.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy using hR _ hy.le
  refine ⟨B,contDiff_one_iff_deriv.mpr ⟨?_,continuous_iff_continuousAt.mpr ?_⟩,
    fun z hz => ⟨hL _ hz,(hdL _ hz).deriv⟩,fun z hz => ⟨hR _ hz,(hdR _ hz).deriv⟩⟩
  · intro z
    rcases le_total z a with h | h
    · exact (hdL _ h).differentiableAt
    exact (hdR _ h).differentiableAt
  intro z
  rcases lt_trichotomy z a with h | rfl | h
  · apply (hf _ h.le).2.congr
    filter_upwards [gt_mem_nhds h] with y hy using (hdL _ hy.le).deriv.symm
  · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := z)]
    exact (((hf z le_rfl).2.continuousWithinAt.congr
      (fun y hy => (hdL _ hy).deriv) ha.deriv).union
      ((hg z le_rfl).2.continuousWithinAt.congr
        (fun y hy => (hdR _ hy).deriv) (hdR _ le_rfl).deriv))
  · apply (hg _ h.le).2.congr
    filter_upwards [lt_mem_nhds h] with y hy using (hdR _ hy.le).deriv.symm

/-- A continuously differentiable coefficient whose error is supported
in an arbitrarily small cap. Its scale is determined by the value of
the southern solution at the equator. -/
theorem Southern.cutoff (h : Southern n b) (hn : 0 < n) (ha : 0 < a) (ha' : a < 1) :
    ∃ (B : ℝ → ℝ) (c : ℝ), ContDiff ℝ 1 B ∧
      c * (√(1-a^2))^(n+2) = (n:ℝ)*b 0 ∧
      ∀ z, multiplier n B z = 1 + ((n:ℝ)+2)*c*weight a z := by
  let s := b a + b (-a)
  let c := (n:ℝ)*s/(2*(1-a^2))
  let g : ℝ → ℝ := fun z => -b (-z) + s + c*(z^2-a^2)
  have hp := radius_pos ha ha'
  have hc : 2*(1-a^2)*c = (n:ℝ)*s := by
    unfold c
    field_simp
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt g (deriv b (-z) + c*(2*z)) z := by
    have hb := (h.diff (-z) (by linarith)).hasDerivAt.comp z (hasDerivAt_id' z).neg
    convert (hb.neg.add_const s).add
      ((((hasDerivAt_id' z).pow 2).sub_const (a^2)).const_mul c) using 1
    · rfl
    · simp
  have hm (z : ℝ) (hz : 0 < z) :
      multiplier n g z = 1 + ((n:ℝ)+2)*c*(z*(z^2-a^2)) := by
    have hb := h.mult (-z) (by linarith)
    unfold multiplier at hb ⊢
    rw [(hd z hz).deriv]
    dsimp [g]
    linear_combination hb - z*hc
  have he : b a = g a := by simp [g,s]
  have he' : deriv b a = deriv g a := by
    have h₁ := h.mult a ha'
    have h₂ := hm a ha
    unfold multiplier at h₁ h₂
    rw [← he] at h₂
    apply mul_left_cancel₀ hp.ne'
    linear_combination h₂ - h₁
  have hreg (z : ℝ) (hz : a ≤ z) :
      DifferentiableAt ℝ g z ∧ ContinuousAt (deriv g) z := by
    have hp' := ha.trans_le hz
    refine ⟨(hd z hp').differentiableAt,?_⟩
    have hb : ContinuousAt (fun y => deriv b (-y) + c*(2*y)) z :=
      ((h.cont _ (show -z < 1 by linarith)).comp continuousAt_id.neg).add (by fun_prop)
    apply hb.congr
    filter_upwards [lt_mem_nhds hp'] with y hy using (hd _ hy).deriv.symm
  obtain ⟨B,hB,hL,hR⟩ := splice
    (fun z hz => ⟨h.diff z (hz.trans_lt ha'),h.cont z (hz.trans_lt ha')⟩) hreg he he'
  refine ⟨B,c,hB,?_,?_⟩
  · have hgap := gap h hn ha ha'
    change s * _ = _ at hgap
    rw [pow_add,Real.sq_sqrt hp.le]
    linear_combination ((√(1-a^2))^n/2)*hc + ((n:ℝ)/2)*hgap
  · intro z
    unfold weight
    split_ifs with hz
    · have H := hm z (ha.trans hz)
      unfold multiplier at H ⊢
      rw [(hR _ hz.le).1,(hR _ hz.le).2,H]
    · have H := h.mult z ((not_lt.mp hz).trans_lt ha')
      unfold multiplier at H ⊢
      rw [(hL _ (not_lt.mp hz)).1,(hL _ (not_lt.mp hz)).2,H,mul_zero,add_zero]

end StationaryEnds.RiemannianAppendix.Cut.Degree
