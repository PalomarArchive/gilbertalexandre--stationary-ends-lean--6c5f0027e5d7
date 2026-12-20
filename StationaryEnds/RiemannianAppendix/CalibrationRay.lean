module

public import StationaryEnds.RiemannianAppendix.CalibrationEnvelope

/-!
# Long trajectories of arbitrarily small absolute defect

Iterating a near-extremal loop and then selecting one of its two
halves repeatedly provides a prescribed observation scale. The error
can be taken arbitrarily small in absolute units at that scale.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {F : C(P,Circle)} {M T d r : ℝ}

theorem repeat_loop {x : P} (h : Way F x x d r) (hd : 0 < d) (hr : M*d < r)
    (T : ℝ) : ∃ d' r', T ≤ d' ∧ Way F x x d' r' ∧ M*d' < r' := by
  obtain ⟨k,hk⟩ := exists_nat_gt (T/d)
  have he (n : ℕ) : Way F x x (d + n*d) (r + n*r) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul,← add_assoc]
      exact ih.trans h
  refine ⟨_,_,?_,he k,?_⟩
  · linarith [(div_lt_iff₀ hd).mp hk]
  have ht := mul_lt_mul_of_pos_left hr
    (show 0 < (1:ℝ)+k by positivity)
  linarith

theorem select_half {p : ℝ → P} {u : ℝ → ℝ} (A : Arc F d p u)
    (ha : M*d < u 1-u 0) (hT : 0 < T) (hd : T ≤ d) :
    ∃ d' p' u', d' ∈ Icc T (2*T) ∧ Arc F d' p' u' ∧ M*d' < u' 1 - u' 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/T) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hT] at hn
  induction n generalizing p u d with
  | zero => rw [pow_zero,one_mul] at hn; exact False.elim (hn.not_ge hd)
  | succ n ih =>
    by_cases h : d ≤ 2*T
    · exact ⟨d,p,u,⟨hd,h⟩,A,ha⟩
    rw [pow_succ] at hn
    by_cases hb : M*(d/2) < u (1/2)-u 0
    · exact ih A.left (by simpa using hb) (by linarith) (by linarith)
    · apply ih A.right _ (by linarith) (by linarith)
      rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num,zero_div,add_zero]
      linarith

theorem long_arc [CompactSpace P] (F : C(P,Circle)) (w : C(P,ℝ)) (o : P)
    {ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ d p u, d ∈ Icc T (2*T) ∧ Arc (adjusted F w) d p u ∧
      optimum F * d - (u 1-u 0) < ε := by
  let m := optimum F - ε/(2*T)
  have hm : m < optimum F := sub_lt_self _ (by positivity)
  obtain ⟨_,⟨x,b,r,hb,hr,rfl⟩,he⟩ := exists_lt_of_lt_csSup
    (show (rates F).Nonempty from ⟨_,rates_zero _ o⟩) hm
  obtain ⟨d,r',hd,hw,hg⟩ := repeat_loop hr hb ((lt_div_iff₀ hb).mp he) T
  obtain ⟨_,p,u,hp,hx,hy,hl,hu,rfl⟩ := hw
  have hw' : Way (adjusted F w) x x d (u 1-u 0) :=
    ⟨(hT.trans_le hd).le,p,_,hp,hx,hy,hl,adjusted_lift hu hp w,by rw [hx,hy]; ring⟩
  obtain ⟨q,v,A,-,-,he⟩ := arc_of_way (adjusted F w).continuous hw'
  obtain ⟨d',p',u',hd',A',hg'⟩ := select_half A (hg.trans_eq he.symm) hT hd
  refine ⟨_,_,_,hd',A',?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hd'.2 (show 0 ≤ ε/(2*T) by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h₁
  unfold m at hg'
  linarith

def window (M D : ℝ) := Icc (-(1 + M*D)) (1 + M*D)

instance (M D : ℝ) : CompactSpace (window M D) := isCompact_iff_compactSpace.mp isCompact_Icc

def record (F : C(P,Circle)) (M D : ℝ) (x y : P) (d r : ℝ)
    (w : (ℝ → P) × (ℝ → window M D)) : Prop :=
  d ≤ D ∧ 0 ≤ d ∧ w.1 0 = x ∧ w.1 1 = y ∧ (w.2 1).val - (w.2 0).val = r ∧
    (∀ t ∈ Icc (0:ℝ) 1, ((w.2 t).val : Circle) = F (w.1 t)) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      dist (w.1 s) (w.1 t) ≤ d * dist s t ∧
      dist (w.2 s).val (w.2 t).val ≤ M * d * dist s t

theorem record_iff (h : Tight F M) (hM : 0 ≤ M) {x y : P} {D : ℝ} :
    (∃ w, record F M D x y d r w) ↔ d ≤ D ∧ Way F x y d r := by
  constructor
  · rintro ⟨⟨p,z⟩,hd,hd₀,rfl,rfl,rfl,hc,h₁⟩
    let u := fun t => (z t).val
    have hl : LipschitzOnWith (M*d).toNNReal u (Icc 0 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul,Real.coe_toNNReal _ (by positivity)]
      exact fun s hs t ht => (h₁ s hs t ht).2
    have A : Arc F d p u := ⟨hd₀,fun s hs t ht => (h₁ s hs t ht).1,hl.continuousOn,hc⟩
    exact ⟨hd,A.way⟩
  rintro ⟨hd,hw⟩
  obtain ⟨p,u,A,rfl,rfl,rfl⟩ := arc_of_way F.continuous hw
  let c := -(⌊u 0⌋ : ℝ)
  have hc : (c : Circle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff _).2
    exact ⟨-⌊u 0⌋,by simp [c]⟩
  have h₀ : 0 ≤ u 0 + c := by unfold c; linarith [Int.floor_le (u 0)]
  have h₁ : u 0 + c ≤ 1 := by unfold c; linarith [Int.lt_floor_add_one (u 0)]
  have hb (s : ℝ) (hs : s ∈ Icc 0 1) : u s + c ∈ window M D := by
    have he := h.lift_bound A hs (left_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hs.1] at he
    have h' := abs_le.mp (he.trans ((mul_le_of_le_one_right
      (mul_nonneg hM A.nonneg) hs.2).trans (mul_le_mul_of_nonneg_left hd hM)))
    constructor <;> linarith
  let z : ℝ → window M D := fun s => if hs : s ∈ Icc 0 1 then
    ⟨u s+c,hb _ hs⟩ else ⟨u 0+c,hb _ (by simp)⟩
  have hz (s : ℝ) (hs : s ∈ Icc 0 1) : (z s).val = u s+c := by simp only [z,hs,↓reduceDIte]
  refine ⟨(p,z),hd,A.nonneg,rfl,rfl,?_,fun t ht => ?_,fun s hs t ht => ⟨A.speed s hs t ht,?_⟩⟩
  · simp only [hz 1 (by simp),hz 0 (by simp),add_sub_add_right_eq_sub]
  · rw [hz _ ht]
    exact (A.lift.shift hc).coe t ht
  · rw [hz _ hs,hz _ ht,dist_add_right]
    exact h.lift_bound A hs ht

theorem closed_way [CompactSpace P] (h : Tight F M) (hM : 0 ≤ M)
    {Z : Type*} [TopologicalSpace Z] {x y : Z → P} {d r : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hd : Continuous d) (hr : Continuous r)
    (D : ℝ) : IsClosed {z | d z ≤ D ∧ Way F (x z) (y z) (d z) (r z)} := by
  let B := {t : Z × ((ℝ → P) × (ℝ → window M D)) | record F M D (x t.1) (y t.1) (d t.1) (r t.1) t.2}
  have he : {z | d z ≤ D ∧ Way F (x z) (y z) (d z) (r z)} = Prod.fst '' B := by
    ext z
    rw [mem_ofPred_eq,← record_iff h hM]
    exact ⟨fun ⟨w,hw⟩ => ⟨(z,w),hw,rfl⟩,fun ⟨t,ht,he⟩ => he ▸ ⟨t.2,ht⟩⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace B
  unfold B record
  simp only [ofPred_and,ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  refine (isClosed_le continuous_const (by fun_prop)).inter ?_
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (coe_cont.comp (by fun_prop)) (F.continuous.comp (by fun_prop))) ?_
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

end StationaryEnds.RiemannianAppendix.Cut.Calibration
