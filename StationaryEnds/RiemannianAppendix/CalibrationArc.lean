module

public import StationaryEnds.RiemannianAppendix.CompactLength
public import StationaryEnds.RiemannianAppendix.SmoothPhase

/-!
# Lifts and Lipschitz representatives of circle-valued maps

A lifted arc of speed bounded by d gives estimates on all subarcs,
including estimates on the variation of its phase. All lengths in
this module refer to the intrinsic metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {f : P → Circle} {p : ℝ → P}
  {u : ℝ → ℝ} {d : ℝ}

structure Arc (f : P → Circle) (d : ℝ) (p : ℝ → P) (u : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ d
  speed : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (p s) (p t) ≤ d * dist s t
  lift : Lift p f u 0 1

namespace Arc

theorem cont (A : Arc f d p u) : ContinuousOn p (Icc 0 1) := by
  have h : LipschitzOnWith d.toNNReal p (Icc 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa [Real.coe_toNNReal _ A.nonneg] using A.speed)
  exact h.continuousOn

theorem way (A : Arc f d p u) : Way f (p 0) (p 1) d (u 1 - u 0) := by
  refine ⟨A.nonneg,p,u,A.cont,rfl,rfl,?_,A.lift,rfl⟩
  have h := variation_bound (p := p) (u := fun t => d*t) (fun s hs t ht hst => by
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_sub] using A.speed t ht s hs)
  simpa using h

theorem portion (A : Arc f d p u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Arc f (d * (b-a)) (fun t => p (a+(b-a)*t)) (fun t => u (a+(b-a)*t)) := by
  let φ := fun t : ℝ => a+(b-a)*t
  have hm : MapsTo φ (Icc 0 1) (Icc 0 1) := by
    rintro t ⟨ht,ht'⟩
    constructor <;> unfold φ <;> nlinarith
  have hc : Continuous φ := by unfold φ; fun_prop
  refine ⟨mul_nonneg A.nonneg (sub_nonneg.mpr hab),fun s hs t ht => ?_,
    A.lift.cont.comp hc.continuousOn hm,fun t ht => A.lift.coe _ (hm ht)⟩
  have he : dist (φ s) (φ t) = (b-a)*dist s t := by
    simp only [φ,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [mul_assoc,← he]
  exact A.speed _ (hm hs) _ (hm ht)

theorem part_way (A : Arc f d p u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Way f (p a) (p b) (d * (b-a)) (u b-u a) := by
  simpa using (A.portion ha hab hb).way

theorem left (A : Arc f d p u) :
    Arc f (d/2) (fun t => p (t/2)) (fun t => u (t/2)) := by
  simpa only [sub_zero,zero_add,show d*(1/2)=d/2 by ring,
    show ∀ t : ℝ, (1/2)*t=t/2 by intro; ring]
    using A.portion (a := 0) le_rfl (b := 1/2) (by norm_num) (by norm_num)

theorem right (A : Arc f d p u) :
    Arc f (d/2) (fun t => p (1/2+t/2)) (fun t => u (1/2+t/2)) := by
  have he : 1-(1:ℝ)/2 = 1/2 := by norm_num
  simpa only [he,show d*(1/2)=d/2 by ring,
    show ∀ t : ℝ, (1/2)*t=t/2 by intro; ring]
    using A.portion (a := 1/2) (by norm_num) (b := 1) (by norm_num) le_rfl

theorem close (A : Arc f d p u)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist (f (p t)) (f (p 0)) < 1/2) :
    |u 1 - u 0| < 1/2 := by
  by_contra! hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (A.lift.cont.sub continuousOn_const).abs
    (show (1:ℝ)/2 ∈ Icc |u 0 - u 0| |u 1 - u 0| from ⟨by norm_num,hh⟩)
  change |u t - u 0| = (1:ℝ)/2 at he
  have hk := h t ht
  rw [← A.lift.coe _ ht,← A.lift.coe _ (left_mem_Icc.mpr zero_le_one),dist_eq_norm,
    ← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
      (by rw [he,abs_one]),he] at hk
  exact lt_irrefl _ hk

theorem small (A : Arc f d p u) {δ : ℝ}
    (h : ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < 1/2) (hd : d < δ) :
    |u 1 - u 0| < 1/2 := by
  apply A.close
  intro t ht
  apply h
  have he : dist t 0 ≤ 1 := by simpa [Real.dist_eq,abs_of_nonneg ht.1] using ht.2
  exact ((A.speed t ht _ (left_mem_Icc.mpr zero_le_one)).trans
    (mul_le_of_le_one_right A.nonneg he)).trans_lt hd

theorem large {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < 1/2)
    (n : ℕ) (A : Arc f d p u) (hd : δ/2 ≤ d) (hd' : d < 2^n*δ) :
    |u 1 - u 0| ≤ d / δ := by
  induction n generalizing d p u with
  | zero =>
    simp at hd'
    exact (A.small h hd').le.trans ((le_div_iff₀ hδ).mpr (by linarith))
  | succ n ih =>
    by_cases hl : d < δ
    · exact (A.small h hl).le.trans ((le_div_iff₀ hδ).mpr (by linarith))
    rw [pow_succ] at hd'
    have h₁ : δ / 2 ≤ d / 2 := by linarith
    have h₂ : d / 2 < 2 ^ n * δ := by linarith
    have ha := ih A.left h₁ h₂
    have hb := ih A.right h₁ h₂
    rw [zero_div] at ha
    rw [zero_div,add_zero,show (1:ℝ)/2 + 1/2 = 1 by norm_num] at hb
    exact (abs_sub_le (u 1) (u (1/2)) (u 0)).trans
      ((add_le_add hb ha).trans_eq (by rw [← add_div,add_halves]))

theorem bound [CompactSpace P] (F : C(P,Circle)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d p u}, Arc F d p u → p 0 = p 1 → u 1 - u 0 ≤ C * d := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous)
    ((1:ℝ)/2) (by norm_num)
  refine ⟨δ⁻¹,by positivity,?_⟩
  intro d p u A hclose
  by_cases hs : d < δ
  · obtain ⟨n,hn⟩ := A.lift.integer hclose
    have hh := A.small h hs
    rw [hn] at hh ⊢
    have h' : |n| < (1:ℤ) := by exact_mod_cast (show |(n:ℝ)| < 1 by linarith)
    have hz : n = 0 := by have := abs_lt.mp h'; omega
    rw [hz,Int.cast_zero]
    exact mul_nonneg (by positivity) A.nonneg
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/δ) (by norm_num : (1:ℝ) < 2)
  rw [inv_mul_eq_div]
  exact (le_abs_self _).trans (large hδ h n A (by linarith) ((div_lt_iff₀ hδ).mp hn))

end Arc

/-- Reparametrization retaining *both* endpoints and the real lift increment. -/
theorem arc_of_way {x y : P} {r : ℝ} (hf : Continuous f) (h : Way f x y d r) :
    ∃ p u, Arc f d p u ∧ p 0 = x ∧ p 1 = y ∧ u 1 - u 0 = r := by
  obtain ⟨hd,q,v,hq,rfl,rfl,hq',hv,rfl⟩ := h
  let l := (eVariationOn q (Icc 0 1)).toReal
  have hfin : BoundedVariationOn q (Icc 0 1) :=
    ne_of_lt (hq'.trans_lt ENNReal.ofReal_lt_top)
  have hld : l ≤ d :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq').trans_eq (ENNReal.toReal_ofReal hd)
  by_cases hl : l ≤ 0
  · refine ⟨q,v,⟨hd,fun s hs t ht => ?_,hv⟩,rfl,rfl,rfl⟩
    exact ((hfin.dist_le hs ht).trans hl).trans (by positivity)
  have h := lt_of_not_ge hl
  let s := fun t => variationOnFromTo q (Icc 0 1) 0 t
  have h₀ : s 0 = 0 := variationOnFromTo.self _ _ _
  have h₁ : s 1 = l := by
    unfold s l
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one,inter_self]
  have hle {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
      dist (q x) (q y) ≤ s y - s x := by
    have h₂ := variationOnFromTo.add hfin.locallyBoundedVariationOn
      (left_mem_Icc.mpr zero_le_one) hx hy
    rw [variationOnFromTo.eq_of_le _ _ hxy, inter_eq_self_of_subset_right
      (Icc_subset_Icc hx.1 hy.2)] at h₂
    have h₃ := (hfin.mono (Icc_subset_Icc hx.1 hy.2)).dist_le
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
    unfold s
    linarith
  have hdist {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      dist (q x) (q y) ≤ |s x-s y| := by
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm]
      exact (hle hx hy hxy).trans (le_abs_self _)
    rw [dist_comm]
    exact (hle hy hx hxy).trans (le_abs_self _)
  let a := fun t => s t / l
  have a₀ : a 0 = 0 := by simp [a,h₀]
  have a₁ : a 1 = 1 := by simp [a,h₁,h.ne']
  have ha : ContinuousOn a (Icc 0 1) := fun t ht =>
    ((hfin.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.mpr zero_le_one) ht).mpr (hq t ht)).div_const _
  have ham : MapsTo a (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have hh : MonotoneOn a (Icc 0 1) := fun _ hx _ hy he =>
      div_le_div_of_nonneg_right (sub_nonneg.mp (dist_nonneg.trans (hle hx hy he))) h.le
    exact ⟨a₀ ▸ hh (left_mem_Icc.mpr zero_le_one) ht ht.1,
      a₁ ▸ hh ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
  have has : Icc (0:ℝ) 1 ⊆ a '' Icc 0 1 := by
    simpa only [a₀,a₁] using intermediate_value_Icc zero_le_one ha
  choose! τ hτ hτ' using fun t (ht : t ∈ Icc (0:ℝ) 1) => has ht
  let p := q ∘ τ
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : p (a t) = q t := by
    have hw := hdist (hτ _ (ham ht)) ht
    have hs : s (τ (a t)) = s t := (div_left_inj₀ h.ne').mp (hτ' _ (ham ht))
    rw [hs,sub_self,abs_zero] at hw
    exact dist_le_zero.mp hw
  have hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist (p x) (p y) ≤ d * dist x y := by
    intro x hx y hy
    have hw := hdist (hτ _ hx) (hτ _ hy)
    have hx' : s (τ x) = x * l := (div_eq_iff h.ne').mp (hτ' x hx)
    have hy' : s (τ y) = y * l := (div_eq_iff h.ne').mp (hτ' y hy)
    rw [hx',hy',← sub_mul,abs_mul,abs_of_pos h,mul_comm,← Real.dist_eq] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right hld dist_nonneg)
  have hl' : LipschitzOnWith d.toNNReal p (Icc 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (by simpa [Real.coe_toNNReal _ hd] using hlip)
  obtain ⟨u,hu⟩ := Lift.exists_lift hl'.continuousOn hf
  refine ⟨p,u,⟨hd,hlip,hu⟩,by simpa [a₀] using he 0 (by simp),
    by simpa [a₁] using he 1 (by simp),?_⟩
  have hg : Lift q f (u ∘ a) 0 1 := by
    refine ⟨hu.cont.comp ha ham,fun t ht => ?_⟩
    rw [Function.comp_apply,hu.coe _ (ham ht),he _ ht]
  simpa [a₀,a₁] using hg.diff_eq hv zero_le_one

end StationaryEnds.RiemannianAppendix.Cut.Calibration
