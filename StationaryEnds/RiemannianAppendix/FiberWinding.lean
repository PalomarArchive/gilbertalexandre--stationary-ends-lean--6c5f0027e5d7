module

public import StationaryEnds.RiemannianAppendix.FiberRoutes

/-!
# Vertical winding in the intrinsic length metric

The angular lift need only be continuous. On short subintervals its
endpoint is forced by the two simultaneous bounds along physical face
routes. Continuous induction gives the estimate on the whole loop.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Fiber

theorem transfer {E : Type*} [MetricSpace E] (γ : RectLoop E) {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 < M) (hc : ContinuousOn f (Icc 0 1))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t,
      |f u - f t| ≤ M * dist (γ.path t) (γ.path u)) :
    |f 1 - f 0| ≤ M * γ.length := by
  let S := {t | |f t - f 0| ≤ M * γ.travel t}
  have hs : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (hc.sub continuousOn_const).abs
      (continuousOn_const.mul γ.travel_cont)
  have h : Icc 0 1 ⊆ S := by
    refine hs.Icc_subset_of_forall_mem_nhdsWithin (by simp [S,γ.travel_zero]) ?_
    rintro t ⟨(ht : |f t - f 0| ≤ M * γ.travel t),ha,hb⟩
    have h₁ : t ∈ Icc (0:ℝ) 1 := ⟨ha,hb.le⟩
    have h₂ : Icc (0:ℝ) 1 ∈ 𝓝[>] t :=
      mem_of_superset (Ioc_mem_nhdsGT hb) fun _ hu => ⟨ha.trans hu.1.le,hu.2⟩
    have h₃ := (hl t h₁).filter_mono (nhdsWithin_le_of_mem h₂)
    filter_upwards [h₂,h₃,self_mem_nhdsWithin] with u hu h₄ htu
    have h' := γ.travel_le h₁ hu
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (γ.travel_mono h₁ hu (le_of_lt htu)))] at h'
    exact (abs_sub_le (f u) (f t) (f 0)).trans (by
      linarith [mul_le_mul_of_nonneg_left h' hM.le])
  rw [← γ.travel_one]
  exact h (right_mem_Icc.mpr zero_le_one)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable {A : Angles Φ P} (B : MetricFace C Φ μ P)
variable {K N c : ℝ} {H : Coform c}
variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem Control.increment (h : Control A g H.potential K N) (hK : 0 < K) (hN : 0 < N)
    (γ : RectLoop B.Point) {p : ℝ → Plane} (hp : ContinuousOn p (Icc 0 1))
    (he : ∀ t ∈ Icc (0:ℝ) 1, A.point B (p t) = γ.path t) :
    |H.potential (p 1) - H.potential (p 0)| ≤ N * R * γ.length := by
  have hu := H.potential_smooth.continuous.comp_continuousOn hp
  refine transfer γ (mul_pos hN B.scale) hu ?_
  intro t ht
  have h₁ := ((hp.fst t ht).sub (continuousWithinAt_const (b := (p t).1))).abs
  have h₂ := ((hu t ht).sub (continuousWithinAt_const (b := H.potential (p t)))).abs
  have h₃ : ContinuousWithinAt (fun u => K * (R * dist (γ.path t) (γ.path u))) (Icc 0 1) t :=
    continuousWithinAt_const.mul (continuousWithinAt_const.mul
      (continuousWithinAt_const.dist (γ.continuous t ht)))
  filter_upwards [self_mem_nhdsWithin,
    h₁ (gt_mem_nhds (show |(p t).1 - (p t).1| < 1/2 by simp)),
    h₂ (gt_mem_nhds (show |H.potential (p t) - H.potential (p t)| < 1/2 by simp)),
    h₃ (gt_mem_nhds (show K * (R * dist (γ.path t) (γ.path t)) < 1/2 by simp))] with u hu' h₁' h₂' h₃'
  have hd := h.distance B hK hN (p t) (p u) (le_of_lt h₁') (le_of_lt h₂')
    (by rw [he t ht,he u hu']; exact h₃')
  rwa [he t ht,he u hu',← mul_assoc] at hd

theorem Control.vertical (h : Control A g H.potential K N) (hK : 0 < K) (hN : 0 < N)
    (F : C(B.Point,Circle)) (hf : ∀ z, F (A.point B z) = (z.1 : Circle))
    (γ : RectLoop B.Point) (Y : Angles Φ P) (hγ : (Y.surface B).torus.cls γ ≠ 0)
    (hw : winding F γ = 0) : 1 ≤ N * R * γ.length := by
  obtain ⟨p,hp,he⟩ := axes A B γ.path γ.continuous
  have hu : Lift γ.path F (fun t => (p t).1) 0 1 :=
    ⟨hp.fst,fun t ht => by rw [← he t ht,hf]⟩
  have h₁ := winding_eq F γ hu
  rw [hw,Int.cast_zero] at h₁
  have h₁' := sub_eq_zero.mp h₁.symm
  have hφ (t : ℝ) (ht : t ∈ Icc 0 1) :
      flatTorus.φ (p t) = (A.chart B).symm (γ.path t) := by
    rw [← he t ht,← A.chart_apply,(A.chart B).symm_apply_apply]
  have h₂ := hφ 0 (left_mem_Icc.mpr zero_le_one)
  rw [γ.closed,← hφ 1 (right_mem_Icc.mpr zero_le_one)] at h₂
  obtain ⟨n,hn⟩ := Character.coe_diff (x := (p 1).2) (y := (p 0).2)
    (congrArg Prod.snd h₂.symm)
  have hv : Lift γ.path (A.surface B).frame.v (fun t => (p t).2) 0 1 :=
    ⟨hp.snd,fun t ht => congrArg Prod.snd (hφ t ht)⟩
  have h₀ : Lift γ.path (A.surface B).frame.u (fun t => (p t).1) 0 1 :=
    ⟨hp.fst,fun t ht => congrArg Prod.fst (hφ t ht)⟩

  have hn' : n ≠ 0 := by
    intro he'
    have h₃ : winding (A.surface B).frame.u γ = 0 := by
      exact_mod_cast (winding_eq _ _ h₀).trans h₁.symm
    have h₄ : winding (A.surface B).frame.v γ = 0 := by
      have ht := winding_eq _ _ hv
      rw [hn,he',Int.cast_zero,add_zero,sub_self] at ht
      exact_mod_cast ht
    obtain ⟨f,hf'⟩ := (Y.surface B).frame.detect γ hγ
    obtain ⟨m,hm⟩ := (A.surface B).frame.character f
    have h₅ : (A.surface B).torus.cls γ = 0 := by
      change ((winding (A.surface B).frame.u γ : ℚ),(winding (A.surface B).frame.v γ : ℚ)) = _
      simp [h₃,h₄]
    have h₆ := hm γ
    rw [h₅,map_zero] at h₆
    exact hf' (by exact_mod_cast h₆)
  have hb := h.increment B hK hN γ hp he
  rw [show p 1 = ((p 0).1,(p 0).2 + n) from Prod.ext h₁' hn,H.drift,
    add_sub_cancel_left] at hb
  exact (show (1:ℝ) ≤ |(n:ℝ)| by exact_mod_cast Int.one_le_abs hn').trans hb

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
