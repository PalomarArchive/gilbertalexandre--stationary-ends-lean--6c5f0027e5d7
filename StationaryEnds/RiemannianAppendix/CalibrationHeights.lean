module

public import StationaryEnds.RiemannianAppendix.CalibrationContact

/-!
# Controlling the height at an interior contact

A path calibrated by a Lipschitz circle map is locally distance
minimizing. A midpoint inequality for the height then propagates
from short chords to the full observation interval by bisection.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {F : C(P,Circle)}
    {M T K : ℝ} {x y z : P}

theorem calibrated_way (h : Tight F M) (hT : 0 < T)
    (h₁ : Way F x y T (-(M*T))) (h₂ : Way F x z T (M*T)) :
    ∃ p : ℝ → P, p 0 = x ∧ p (-T) = y ∧ p T = z ∧
      ∀ s t, -T ≤ s → s ≤ t → t ≤ T → Way F (p s) (p t) (t-s) (M*(t-s)) := by
  obtain ⟨p,u,A,hp,hy,hu⟩ := arc_of_way F.continuous h₁
  obtain ⟨q,v,B,hq,hz,hv⟩ := arc_of_way F.continuous h₂
  have hu' (s : ℝ) (hs : s ∈ Icc 0 1) : u s-u 0 = -M*(T*s) := by
    have hl := abs_le.mp (h (A.part_way le_rfl hs.1 hs.2))
    have hr := abs_le.mp (h (A.part_way hs.1 hs.2 le_rfl))
    linarith
  have hv' (s : ℝ) (hs : s ∈ Icc 0 1) : v s-v 0 = M*(T*s) := by
    have hl := abs_le.mp (h (B.part_way le_rfl hs.1 hs.2))
    have hr := abs_le.mp (h (B.part_way hs.1 hs.2 le_rfl))
    linarith
  let γ := fun t : ℝ => if t ≤ 0 then p (-t/T) else q (t/T)
  have left (t : ℝ) (ht : t ≤ 0) : γ t = p (-t/T) := by simp [γ,ht]
  have right (t : ℝ) (ht : 0 ≤ t) : γ t = q (t/T) := by
    rcases eq_or_lt_of_le ht with rfl|ht
    · simp [γ,hp,hq]
    simp [γ,ht.not_ge]
  refine ⟨γ,by simp [γ,hp],by simp [left _ (neg_nonpos.mpr hT.le),hT.ne',hy],
    by simp [right _ hT.le,hT.ne',hz],?_⟩
  have hl (s t : ℝ) (hs : -T ≤ s) (hst : s ≤ t) (ht : t ≤ 0) :
      Way F (γ s) (γ t) (t-s) (M*(t-s)) := by
    have ha : -t/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) hT.le,(div_le_one hT).mpr (by linarith)⟩
    have hb : -s/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) hT.le,(div_le_one hT).mpr (by linarith)⟩
    have hl := (A.part_way ha.1 (show -t/T ≤ -s/T by gcongr) hb.2).symm
    have ha' := hu' _ ha
    have hb' := hu' _ hb
    rw [mul_div_cancel₀ _ hT.ne'] at ha' hb'
    rw [mul_sub,mul_div_cancel₀ _ hT.ne',mul_div_cancel₀ _ hT.ne',
      show -s - -t = t-s by ring,show -(u (-s/T)-u (-t/T)) = M*(t-s) by linarith] at hl
    rw [left _ (hst.trans ht),left _ ht]
    exact hl
  have hr (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      Way F (γ s) (γ t) (t-s) (M*(t-s)) := by
    have ha : s/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs hT.le,(div_le_one hT).mpr (hst.trans ht)⟩
    have hb : t/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (hs.trans hst) hT.le,(div_le_one hT).mpr ht⟩
    have hr := B.part_way ha.1 (show s/T ≤ t/T by gcongr) hb.2
    have ha' := hv' _ ha
    have hb' := hv' _ hb
    rw [mul_div_cancel₀ _ hT.ne'] at ha' hb'
    rw [mul_sub,mul_div_cancel₀ _ hT.ne',mul_div_cancel₀ _ hT.ne',
      show v (t/T)-v (s/T) = M*(t-s) by linarith] at hr
    rw [right _ hs,right _ (hs.trans hst)]
    exact hr
  intro s t hs hst ht
  rcases le_total t 0 with h₃|h₃
  · exact hl s t hs hst h₃
  rcases le_total 0 s with h₄|h₄
  · exact hr s t h₄ hst ht
  have hw := (hl s _ hs h₄ le_rfl).trans (hr _ t le_rfl h₃ ht)
  rw [← mul_add,show (0:ℝ)-s+(t-0) = t-s by ring] at hw
  exact hw

theorem calibrated_short (H : HasMinimizers P) (ht : Tight F M) (hM : 0 < M)
    {d : ℝ} (h : Way F x y d (M*d)) (hs : M*d < 1/2) : dist x y = d := by
  obtain ⟨p,u,A,rfl,rfl,-⟩ := arc_of_way F.continuous h
  have hd := A.speed 0 (by simp) 1 (by simp)
  simp at hd
  obtain ⟨r,hr⟩ := H.way F (p 0) (p 1)
  have hk := (mul_le_mul_of_nonneg_left hd hM.le).trans_lt hs
  have he := lift_rise_unique hr h ((ht hr).trans_lt hk) ((ht h).trans_lt hs)
  have hm := (le_abs_self _).trans (ht hr)
  rw [he] at hm
  exact le_antisymm hd (le_of_mul_le_mul_left hm hM)

theorem propagate (w : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (h : ∀ t d : ℝ, 0 < d → -T ≤ t-d → t+d ≤ T → d < ε →
      w (t-d) + w (t+d) ≤ 2*w t + K*d^2) :
    w (-T) + w T ≤ 2*w 0 + K*T^2 := by
  have hi (n : ℕ) (t d : ℝ) (hd : 0 < d) (hl : -T ≤ t-d) (hr : t+d ≤ T)
      (hs : d < 2^n*ε) : w (t-d) + w (t+d) ≤ 2*w t + K*d^2 := by
    induction n generalizing t d with
    | zero => exact h t d hd hl hr (by simpa using hs)
    | succ n ih =>
      rw [pow_succ] at hs
      have he : d/2 < 2^n*ε := by linarith
      have ha := ih (t-d/2) (d/2) (by linarith) (by linarith) (by linarith) he
      have hb := ih (t+d/2) (d/2) (by linarith) (by linarith) (by linarith) he
      have hc := ih t (d/2) (by linarith) (by linarith) (by linarith) he
      rw [show t-d/2-d/2 = t-d by ring,sub_add_cancel] at ha
      rw [add_sub_cancel_right,show t+d/2+d/2 = t+d by ring] at hb
      linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T/ε) (by norm_num : (1:ℝ)<2)
  simpa using hi n 0 T hT (by linarith) (by linarith) ((div_lt_iff₀ hε).mp hn)

/-- A quadratic midpoint bound for short minimizing triples in a ball. -/
def MidHeight (H : P → ℝ) (x : P) (T K : ℝ) :=
  ∀ a b c : P, dist x a ≤ T → dist x b ≤ T → dist x c ≤ T →
    ∀ d : ℝ, 0 < d → dist a b = d → dist b c = d → dist a c = 2*d →
      H a + H c ≤ 2*H b + K*d^2

theorem height_sum (hg : HasMinimizers P) (ht : Tight F M) (hM : 0 < M) (hT : 0 < T)
    (h₁ : Way F x y T (-(M*T))) (h₂ : Way F x z T (M*T))
    {H : P → ℝ} (h : MidHeight H x T K) (hx : H x = 0) :
    H y + H z ≤ K*T^2 := by
  obtain ⟨p,hp,hy,hz,hw⟩ := calibrated_way ht hT h₁ h₂
  have hb (s : ℝ) (hs : -T ≤ s) (hs' : s ≤ T) : dist x (p s) ≤ T := by
    rw [← hp]
    rcases le_total 0 s with h' | h'
    · obtain ⟨q,u,A,he,he',-⟩ := arc_of_way F.continuous (hw 0 s (by linarith) h' hs')
      have hl := A.speed 0 (by simp) 1 (by simp)
      simpa [he,he'] using (show dist (q 0) (q 1) ≤ T by simpa using
        (hl.trans (show (s-0)*dist (0:ℝ) 1 ≤ T by simpa using hs')))
    obtain ⟨q,u,A,he,he',-⟩ := arc_of_way F.continuous (hw s 0 hs h' hT.le)
    have hl := A.speed 1 (by simp) 0 (by simp)
    rw [he,he'] at hl
    exact hl.trans (by simp; linarith)
  have hc : (H ∘ p) (-T) + (H ∘ p) T ≤ 2*(H ∘ p) 0 + K*T^2 := by
    apply propagate _ (show 0 < (1:ℝ)/4/M by positivity) hT
    intro t d hd hl hr he
    rw [lt_div_iff₀ hM] at he
    refine h (p (t-d)) (p t) (p (t+d)) (hb _ hl (by linarith))
      (hb _ (by linarith) (by linarith)) (hb _ (by linarith) hr) d hd ?_ ?_ ?_
    · have h₃ := hw (t-d) t hl (by linarith) (by linarith)
      rw [sub_sub_cancel] at h₃
      exact calibrated_short hg ht hM h₃ (by linarith)
    · have h₃ := hw t (t+d) (by linarith) (by linarith) hr
      rw [add_sub_cancel_left] at h₃
      exact calibrated_short hg ht hM h₃ (by linarith)
    have h₃ := hw (t-d) (t+d) hl (by linarith) hr
    rw [show t+d-(t-d) = 2*d by ring] at h₃
    exact calibrated_short hg ht hM h₃ (by linarith)
  simpa [hp,hy,hz,hx] using hc

end StationaryEnds.RiemannianAppendix.Cut.Calibration
