module

public import StationaryEnds.RiemannianAppendix.CalibrationRay

/-!
# A two-arm variational problem for the optimal phase

Prescribe the endpoints and total lift increment, and allow the
midpoint to move against a bounded potential. A nearly calibrated
competitor controls the defect of the minimizing arms independently
of their lengths.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {F : C(P,Circle)} {M T L δ d e : ℝ}
  {p q : ℝ → P} {u v : ℝ → ℝ} {φ : P → ℝ}

/-- Two paths, both traversed outward from their common basepoint. -/
structure Fork (F : C(P,Circle)) (d e : ℝ) (p q : ℝ → P) (u v : ℝ → ℝ) : Prop where
  left : Arc F d p u
  right : Arc F e q v
  joint : p 0 = q 0

def minimizing (F : C(P,Circle)) (φ : P → ℝ) (d e : ℝ) (p q : ℝ → P) (u v : ℝ → ℝ) :=
  ∀ ⦃x d' e' r s⦄, Way F x (p 1) d' r → Way F x (q 1) e' s →
    s-r = (v 1-v 0)-(u 1-u 0) →
    d^2 + e^2 - φ (p 0) ≤ d'^2 + e'^2 - φ x

def shortPairs (F : C(P,Circle)) (y z : P) (r L : ℝ) :=
  {t : P × (ℝ × ℝ) × (ℝ × ℝ) |
    (t.2.1.1 ≤ 3*L ∧ Way F t.1 y t.2.1.1 t.2.1.2) ∧
    (t.2.2.1 ≤ 3*L ∧ Way F t.1 z t.2.2.1 t.2.2.2) ∧
    t.2.2.2 - t.2.1.2 = r}

theorem shortPairs_compact [CompactSpace P] (h : Tight F M) (hM : 0 ≤ M)
    (y z : P) (r L : ℝ) : IsCompact (shortPairs F y z r L) := by
  have hc : IsClosed (shortPairs F y z r L) := by
    unfold shortPairs
    simp only [ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const))
    · rw [← ofPred_and]
      exact closed_way h hM continuous_fst continuous_const (by fun_prop) (by fun_prop) _
    · rw [← ofPred_and]
      exact closed_way h hM continuous_fst continuous_const (by fun_prop) (by fun_prop) _
  let box := Icc 0 (3*L) ×ˢ Icc (-(M*(3*L))) (M*(3*L))
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  refine (isCompact_univ.prod (hb.prod hb)).of_isClosed_subset hc ?_
  rintro ⟨x,⟨d,a⟩,⟨e,b⟩⟩ ⟨⟨hd,ha⟩,⟨he,hb⟩,-⟩
  exact ⟨trivial,⟨⟨ha.1,hd⟩,abs_le.mp ((h ha).trans (mul_le_mul_of_nonneg_left hd hM))⟩,
    ⟨⟨hb.1,he⟩,abs_le.mp ((h hb).trans (mul_le_mul_of_nonneg_left he hM))⟩⟩

theorem fork_minimum [CompactSpace P] (h : Tight F M) (hM : 0 ≤ M)
    (hφ : Continuous φ) (hφ' : ∀ x, φ x ∈ Icc 0 (L^2)) (hL : 0 < L)
    {r : ℝ} (hp : Arc F (L+L) p u) (hr : u 1-u 0 = r) :
    ∃ d e p q u v, Fork F d e p q u v ∧ minimizing F φ d e p q u v ∧
      (v 1-v 0)-(u 1-u 0) = r ∧ d^2 + e^2 - φ (p 0) ≤ 2*L^2 := by
  let E := fun t : P × (ℝ × ℝ) × (ℝ × ℝ) => t.2.1.1^2 + t.2.2.1^2 - φ t.1
  have hc : Continuous E := by unfold E; fun_prop
  have h₁ := (hp.part_way (a := 0) le_rfl (b := 1/2) (by norm_num) (by norm_num)).symm
  have h₂ := hp.part_way (a := 1/2) (by norm_num) (b := 1) (by norm_num) le_rfl
  rw [show (L+L)*(1/2-0) = L by ring] at h₁
  rw [show (L+L)*(1-1/2) = L by ring] at h₂
  let t₀ := (p (1/2), (L,-(u (1/2)-u 0)), (L,u 1-u (1/2)))
  have ht : t₀ ∈ shortPairs F (p 0) (p 1) r L :=
    ⟨⟨show L ≤ 3*L by linarith,h₁⟩,⟨show L ≤ 3*L by linarith,h₂⟩,
      show (u 1-u (1/2))- -(u (1/2)-u 0) = r by linarith⟩
  obtain ⟨⟨x,⟨d,a⟩,⟨e,b⟩⟩,⟨⟨_,ha⟩,⟨_,hb⟩,hr'⟩,hm⟩ :=
    (shortPairs_compact h hM _ _ _ _).exists_isMinOn ⟨t₀,ht⟩ hc.continuousOn
  change Way F x (p 0) d a at ha
  change Way F x (p 1) e b at hb
  change b-a = r at hr'
  have he : d^2 + e^2 - φ x ≤ 2*L^2 := by
    have hle : d^2 + e^2 - φ x ≤ L^2 + L^2 - φ (p (1/2)) := hm ht
    linarith [(hφ' (p (1/2))).1]
  obtain ⟨p',u',A,hx,hy,hu⟩ := arc_of_way F.continuous ha
  obtain ⟨q',v',B,hx',hz,hv⟩ := arc_of_way F.continuous hb
  refine ⟨_,_,_,_,_,_,⟨A,B,hx.trans hx'.symm⟩,?_,by rw [hu,hv,hr'],by rwa [hx]⟩
  intro w d' e' r' s' h₃ h₄ h₅
  rw [hy] at h₃
  rw [hz] at h₄
  rw [hu,hv,hr'] at h₅
  rw [hx]
  by_cases h₆ : d' ≤ 3*L ∧ e' ≤ 3*L
  · exact hm (show (w,(d',r'),(e',s')) ∈ shortPairs F (p 0) (p 1) r L from
      ⟨⟨h₆.1,h₃⟩,⟨h₆.2,h₄⟩,h₅⟩)
  push Not at h₆
  rcases le_or_gt d' (3*L) with h₇ | h₇
  · nlinarith [h₆ h₇,(hφ' w).2,sq_nonneg d']
  · nlinarith [(hφ' w).2,sq_nonneg e']

private theorem control {L δ d e : ℝ} (hδ : 0 < δ) (hL : 20*δ ≤ L)
    (h₀ : 2*L-δ ≤ d+e) (h₁ : d^2+e^2 ≤ 2*L^2 + δ*L) :
    L/2 ≤ d ∧ L/2 ≤ e ∧ d+e ≤ 2*L + δ := by
  have h : 0 < L := by linarith
  have hu (a : ℝ) (ha : a^2 ≤ 2*L^2 + δ*L) : a ≤ (29/20)*L := by
    by_contra! hc
    have hs : ((29/20)*L)^2 < a^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hL h.le]
  have he := hu e (by nlinarith [sq_nonneg d])
  have hd := hu d (by nlinarith [sq_nonneg e])
  refine ⟨by linarith,by linarith,?_⟩
  by_contra! hc
  have hs : (2*L+δ)^2 < (d+e)^2 := by gcongr
  nlinarith [sq_nonneg (d-e)]

theorem fork_exists [CompactSpace P] (F : C(P,Circle)) (w : C(P,ℝ)) (o : P)
    (h : Tight (adjusted F w) (optimum F)) (hM : 0 < optimum F)
    (hδ : 0 < δ) (hT : 10*δ ≤ T)
    (hφ : Continuous φ) (hφ' : ∀ x, φ x ∈ Icc 0 (δ*T)) :
    ∃ d e p q u v, Fork (adjusted F w) d e p q u v ∧ minimizing (adjusted F w) φ d e p q u v ∧
      T ≤ d ∧ T ≤ e ∧ optimum F * (d+e) - ((v 1-v 0)-(u 1-u 0)) ≤ 2 * optimum F * δ := by
  have hT' : 0 < T := by linarith
  obtain ⟨b,a,c,hb,A,hg⟩ := long_arc F w o (show 0 < 4*T by positivity) (mul_pos hM hδ)
  let L := b/2
  have hL : 2*T ≤ L := by unfold L; linarith [hb.1]
  have hl : 0 < L := by linarith
  have hb' : b = L+L := by unfold L; ring
  rw [hb'] at A hg
  have hφ'' (x : P) : φ x ∈ Icc 0 (L^2) :=
    ⟨(hφ' x).1,(hφ' x).2.trans (by rw [sq]; gcongr <;> linarith)⟩
  obtain ⟨d,e,p,q,u,v,H,H',hr,he⟩ := fork_minimum h hM.le hφ hφ'' hl A rfl
  have h₀ : 2*L-δ ≤ d+e := by
    apply le_of_mul_le_mul_left _ hM
    linarith [abs_le.mp (h H.left.way),abs_le.mp (h H.right.way)]
  have h₁ : d^2 + e^2 ≤ 2*L^2 + δ*L := by
    linarith [(hφ' (p 0)).2,mul_le_mul_of_nonneg_left (show T ≤ L by linarith) hδ.le]
  obtain ⟨hd,he',hs⟩ := control hδ (by linarith) h₀ h₁
  refine ⟨_,_,_,_,_,_,H,H',by linarith,by linarith,?_⟩
  rw [hr]
  linarith [mul_le_mul_of_nonneg_left hs hM.le]

end StationaryEnds.RiemannianAppendix.Cut.Calibration
