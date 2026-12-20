module

public import StationaryEnds.RiemannianAppendix.CalibrationDomain

/-!
# Variation of both endpoints at the moving center

The variation is lifted continuously to the phase. Its change of
increment at the common center cancels between the two arms.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection StationaryEnds.Completeness

variable {X P : Type*} [MetricSpace X] [MetricSpace P] [MeasurableSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X} {g : E3 → Bil3} {C : MetricConnection g}
    {G : ComparisonArc C} {F : C(P,Circle)} {p : ℝ → P} {u : ℝ → ℝ} {d : ℝ}

theorem energy_variation (h : Physical μ Φ g) {q v : ℝ → E3}
    (hq : IndexForm.Admissible 0 1 q v) :
    ∃ L : ℝ, 0 ≤ L ∧ eVariationOn (Φ ∘ q) (Icc 0 1) ≤ ENNReal.ofReal L ∧
      L^2 ≤ 2 * ∫ t in (0:ℝ)..1, energy g (q t) (v t) := by
  let f := fun t => g (q t) (v t) (v t)
  have hc : ContinuousOn q (Icc 0 1) := fun t ht =>
    (hq.1 t ht).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 1) :=
    ((h.smooth.continuous.comp_continuousOn hc).clm_apply hq.2).clm_apply hq.2
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hj := hf.sqrt.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let l := fun t => ∫ s in (0:ℝ)..t, √(f s)
  let L := l 1
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => Real.sqrt_nonneg _)
  refine ⟨L,hL,?_,?_⟩
  · have he := variation_bound (p := Φ ∘ q) (u := l) (by
      intro s hs t ht hst
      have ha : IndexForm.Admissible s t q v :=
        ⟨fun x hx => hq.1 x (Icc_subset_Icc hs.1 ht.2 hx),hq.2.mono (Icc_subset_Icc hs.1 ht.2)⟩
      have h₁ := hf.sqrt.mono (Icc_subset_Icc le_rfl hs.2)
      have h₂ := hf.sqrt.mono (Icc_subset_Icc hs.1 ht.2)
      have hh := intervalIntegral.integral_add_adjacent_intervals
        (h₁.intervalIntegrable_of_Icc (μ := volume) hs.1)
        (h₂.intervalIntegrable_of_Icc (μ := volume) hst)
      unfold l
      rw [← hh,add_sub_cancel_left]
      exact h.segment_length hst ha)
    simpa only [L,l,intervalIntegral.integral_same,sub_zero] using he
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, f t - 2*L*√(f t) + L^2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    have hp : 0 ≤ f t := by
      by_cases he : v t = 0
      · simp [f,he]
      exact (h.pos _ _ he).le
    nlinarith [Real.sq_sqrt hp,sq_nonneg (√(f t) - L)]
  rw [intervalIntegral.integral_add (hi.sub (hj.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hi (hj.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hn
  change L^2 ≤ 2 * ∫ t in (0:ℝ)..1, f t / 2
  rw [intervalIntegral.integral_div]
  change 0 ≤ (∫ t in (0:ℝ)..1, f t) - 2*L*L + L^2 at hn
  linarith

namespace Domain

variable (B : Domain P X) [CompactSpace P]

omit [MeasurableSpace X] in
theorem vary (G : ComparisonArc C) (F : C(P,Circle))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Φ (G.q t) ∈ interior (range B.i)) :
    ∀ᶠ y in 𝓝 (G.q 1), ∀ t ∈ Icc (0:ℝ) 1,
      Φ (G.trial y t) ∈ interior (range B.i) ∧
        F (B.π (Φ (G.trial y t))) - F (B.π (Φ (G.q t))) ≠ Stokes.seam := by
  let I := Icc (0:ℝ) 1
  let f := fun z : E3 × I => Φ (G.trial z.1 z.2)
  let g' := fun z : E3 × I => Φ (G.q z.2)
  have hc : Continuous f := by
    refine Φ.continuous.comp (G.smooth_trial.continuousOn.comp_continuous
      (f := fun z : E3 × I => (z.1,z.2.val)) (by fun_prop) ?_)
    exact fun z => ⟨trivial,z.2.property⟩
  have hc' : Continuous g' := Φ.continuous.comp (G.smooth_q.continuous.comp
    (continuous_subtype_val.comp continuous_snd))
  have he : ∀ᶠ y in 𝓝 (G.q 1), ∀ t : I, t ∈ univ →
      f (y,t) ∈ interior (range B.i) ∧
        F (B.π (f (y,t))) - F (B.π (g' (y,t))) ≠ Stokes.seam := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    let z := (G.q 1,t)
    have hh : f z = g' z := by simp [z,f,g',ComparisonArc.trial,ComparisonArc.field]
    have hk : g' z ∈ interior (range B.i) := hi _ t.property
    have hl : f z ∈ interior (range B.i) := hh ▸ hk
    have h₁ : ContinuousAt (fun p => F (B.π (f p)) - F (B.π (g' p))) z :=
      (F.continuous.continuousAt.comp ((B.open_inside hl).comp hc.continuousAt)).sub
        (F.continuous.continuousAt.comp ((B.open_inside hk).comp hc'.continuousAt))
    have he₁ : ∀ᶠ p in 𝓝 z, f p ∈ interior (range B.i) :=
      hc.continuousAt (isOpen_interior.mem_nhds hl)
    have he₂ : ∀ᶠ p in 𝓝 z, F (B.π (f p)) - F (B.π (g' p)) ≠ Stokes.seam :=
      h₁.eventually_ne (by rw [hh,sub_self]; exact Stokes.seam_ne.symm)
    exact he₁.and he₂
  exact he.mono fun y hy t ht => hy ⟨t,ht⟩ trivial

theorem trial_way (h : Physical μ Φ g) (A : Arc F d p u)
    (he : ∀ t ∈ Icc (0:ℝ) 1, Φ (G.q t) = B.i (p (1/2-t/2)))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Φ (G.q t) ∈ interior (range B.i)) :
    ∀ᶠ y in 𝓝 (G.q 1), ∃ D : ℝ,
      Way F (B.π (Φ y)) (p 1) D
        (u 1-u 0 - Stokes.angle (F (B.π (Φ y)) - F (p 0)) + Stokes.angle 0) ∧
      D^2 ≤ 2*G.potential y + d^2/2 := by
  filter_upwards [B.vary G F hi] with y hy
  let q := Φ ∘ G.trial y
  let a := fun t : ℝ => 1/2-t/2
  have ha : MapsTo a (Icc 0 1) (Icc 0 1) := by
    rintro t ⟨ht,ht'⟩; constructor <;> unfold a <;> linarith
  have h₀ : a 0 = 1/2 := by norm_num [a]
  have h₁ : a 1 = 0 := by norm_num [a]
  have hp : ContinuousOn q (Icc 0 1) := Φ.continuous.comp_continuousOn
    (fun t ht => ((G.admissible y).1 t ht).continuousAt.continuousWithinAt)
  have hm : MapsTo q (Icc 0 1) (range B.i) := fun t ht => interior_subset (hy t ht).1
  let r := B.π ∘ q
  have hc : ContinuousOn r (Icc 0 1) := B.inside.comp hp hm
  have hr₀ : r 0 = p (1/2) := by
    simp only [r,q,Function.comp_apply,G.initial,he 0 (by simp),B.left _,zero_div,sub_zero]
  have hr₁ : r 1 = B.π (Φ y) := by
    simp only [r,q,Function.comp_apply,G.terminal]
  let w := fun t => u (a t) + Stokes.angle (F (r t)-F (p (a t)))
  have hw : Lift r F w 0 1 := by
    refine ⟨(A.lift.cont.comp (by unfold a; fun_prop) ha).add ?_,fun t ht => ?_⟩
    · have hp' := A.cont.comp (show ContinuousOn a (Icc 0 1) by unfold a; fun_prop) ha
      have hd := (F.continuous.comp_continuousOn hc).sub (F.continuous.comp_continuousOn hp')
      intro t ht
      apply ContinuousAt.comp_continuousWithinAt _ (hd _ ht)
      apply Stokes.angle_cont
      have hs := (hy t ht).2
      rw [he _ ht,B.left _] at hs
      exact hs
    unfold w
    rw [AddCircle.coe_add,Stokes.angle_coe,A.lift.coe _ (ha ht)]
    abel
  obtain ⟨l,hl,hq,hL⟩ := energy_variation h (G.admissible y)
  have hr : Way F (r 0) (r 1) l (w 1-w 0) :=
    ⟨hl,r,w,hc,rfl,rfl,(B.paths q hp hm).trans hq,hw,rfl⟩
  rw [hr₀,hr₁] at hr
  have hs := hr.symm.trans (A.part_way (a := 1/2) (by norm_num) (b := 1) (by norm_num) le_rfl)
  rw [show d*(1-(1:ℝ)/2) = d/2 by ring] at hs
  refine ⟨l+d/2,?_,?_⟩
  · rw [show -(w 1-w 0) + (u 1-u (1/2)) =
        u 1-u 0 - Stokes.angle (F (B.π (Φ y)) - F (p 0)) + Stokes.angle 0 by
      unfold w
      rw [h₀,h₁,hr₀,hr₁,sub_self]
      ring] at hs
    exact hs
  change l^2 ≤ G.potential y at hL
  nlinarith [sq_nonneg (l-d/2)]
end Domain

end StationaryEnds.RiemannianAppendix.Cut.Calibration
