module

public import StationaryEnds.RiemannianAppendix.CalibrationTrial
public import StationaryEnds.RiemannianAppendix.CalibrationBarrier

/-!
# Long nearly calibrated arcs meet the boundary

The perturbation has Laplacian strictly larger than the sum of
the two energy comparison bounds. If both arms remained in the
interior up to their halfway points, the common endpoint variation
would violate the second derivative test.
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
    [ProperSpace X] [CompactSpace P] {Φ : E3 ≃ₜ X} {μ : Measure X} {g : E3 → Bil3}
    {F : C(P,Circle)} {p q : ℝ → P} {u v : ℝ → ℝ} {d e M T δ : ℝ}
    (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)

namespace Domain

variable (B : Domain P X)

abbrev interior_arm (p : ℝ → P) :=
  ∀ t ∈ Icc (0:ℝ) (1/2), B.i (p t) ∈ interior (range B.i)

def pull (φ : E3 → ℝ) (Φ : E3 ≃ₜ X) (x : P) := φ (Φ.symm (B.i x))

include h ha

theorem contact (hr : ∀ z, Φ z ∈ range B.i → ∀ w, 0 ≤ C.ricci z w)
    {φ : E3 → ℝ} (hf : ContDiff ℝ ∞ φ) (hl : ∀ x, Φ x ∈ range B.i → 24 < C.laplace φ x)
    (ht : Tight F M) (hM : 0 < M) (hd : 0 < d) (he : 0 < e)
    (a : Fork F d e p q u v) (hm : minimizing F (B.pull φ Φ) d e p q u v)
    (hp : B.interior_arm p) (hq : B.interior_arm q) : False := by
  obtain ⟨G,hG,hG'⟩ := B.arm C h ha (hm.left a) hM ht hd hp
  obtain ⟨H,hH,hH'⟩ := B.arm C h ha (hm.right a) hM ht he hq
  have hi (t : ℝ) (ht' : t ∈ Icc 0 1) : Φ (G.q t) ∈ interior (range B.i) := by
    rw [hG _ ht']
    exact hp _ ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
  have hj (t : ℝ) (ht' : t ∈ Icc 0 1) : Φ (H.q t) ∈ interior (range B.i) := by
    rw [hH _ ht']
    exact hq _ ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
  have hg : Φ (G.q 1) = B.i (p 0) := by simpa using hG 1 (by simp)
  have hh : H.q 1 = G.q 1 := by
    apply Φ.injective
    rw [hg,a.joint]; simpa using hH 1 (by simp)
  let z := G.q 1
  have hGz : G.potential z = (d/2)^2 := G.value.trans (hG' 1)
  have hHz : H.potential z = (e/2)^2 := by
    unfold z
    rw [← hh,H.value,hH' 1]
  let V := φ - (2:ℝ) • G.potential - (2:ℝ) • H.potential
  have hmax : IsLocalMax V z := by
    have h₂ := B.trial_way h a.right hH hj
    rw [hh] at h₂
    have heq : ∀ᶠ y in 𝓝 (G.q 1), Φ y ∈ range B.i :=
      Φ.continuous.continuousAt (mem_interior_iff_mem_nhds.mp (hi _ (by simp)))
    filter_upwards [B.trial_way h a.left hG hi,h₂,heq] with y h₁ h₂ hyy
    obtain ⟨d',hd',hd''⟩ := h₁
    obtain ⟨e',he',he''⟩ := h₂
    have hw := hm hd' he' (by rw [a.joint]; ring)
    rw [pull,pull,B.inv hyy,Φ.symm_apply_apply,← hg,Φ.symm_apply_apply] at hw
    simp only [V,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hGz,hHz]
    unfold z
    linarith only [hd'',he'',hw]
  have hs : ContDiff ℝ ∞ ((2:ℝ) • G.potential) := contDiff_const.smul G.smooth_potential
  have hs' : ContDiff ℝ ∞ ((2:ℝ) • H.potential) := contDiff_const.smul H.smooth_potential
  have hn := C.laplace_nonpos (((hf.sub hs).sub hs').contDiffAt) hmax
  change C.laplace (φ - (2:ℝ) • G.potential - (2:ℝ) • H.potential) z ≤ 0 at hn
  rw [laplace_sub (f := φ-(2:ℝ) • G.potential) C (hf.sub hs) hs',laplace_sub C hf hs,
    laplace_smul C G.smooth_potential,laplace_smul C H.smooth_potential] at hn
  have h₁ := G.laplace_le (fun t ht' => hr _ (interior_subset (hi t ht')) _)
  have h₂ := H.laplace_le (fun t ht' => hr _ (interior_subset (hj t ht')) _)
  rw [hh] at h₂
  unfold z at hn
  linarith [hl _ (interior_subset (hi 1 (by simp)))]

omit ha h [CompactSpace P] in
theorem left_split {x y : P} {r : ℝ} (hW : Way F x y d r)
    (ht : Tight F M) (hT : 0 < T) (hd : T ≤ d) :
    ∃ z s, Way F x z T s ∧ |r-s| ≤ M * (d-T) := by
  obtain ⟨p,u,A,rfl,-,rfl⟩ := arc_of_way F.continuous hW
  have hp : 0 < d := hT.trans_le hd
  have he : T/d ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hd⟩
  have h₁ := A.part_way le_rfl he.1 he.2
  have h₂ := ht (A.part_way he.1 he.2 le_rfl)
  rw [sub_zero,mul_div_cancel₀ _ hp.ne'] at h₁
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne'] at h₂
  exact ⟨_,_,h₁,by simpa using h₂⟩

omit ha h [CompactSpace P] in
theorem short_pair {x y z : P} {r s : ℝ}
    (h₁ : Way F x y d r) (h₂ : Way F x z e s)
    (ht : Tight F M) (hT : 0 < T) (hd : T ≤ d) (he : T ≤ e)
    (herr : M * (d+e) - (s-r) ≤ 2*M*δ) :
    ∃ y z r s, Way F x y T r ∧ Way F x z T s ∧ M*(2*T) - (s-r) ≤ 2*M*δ := by
  obtain ⟨a,R,hR,hR'⟩ := left_split h₁ ht hT hd
  obtain ⟨b,S,hS,hS'⟩ := left_split h₂ ht hT he
  exact ⟨a,b,R,S,hR,hS,by linarith [abs_le.mp hR',abs_le.mp hS']⟩

theorem near_contact (hr : ∀ z, Φ z ∈ range B.i → ∀ w, 0 ≤ C.ricci z w)
    (F : C(P,Circle)) (w : C(P,ℝ)) (o : P) (ht : Tight (adjusted F w) (optimum F))
    (hM : 0 < optimum F) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ x y z r s, B.i x ∈ frontier (range B.i) ∧ Way (adjusted F w) x y T r ∧
      Way (adjusted F w) x z T s ∧ optimum F*(2*T) - (s-r) ≤ 2*optimum F*δ := by
  obtain ⟨φ,hf,hp,hl⟩ := strict_barrier C
    (isCompact_range (Φ.symm.continuous.comp B.cont)) ⟨_,mem_range_self o⟩
  have hφ : Continuous (B.pull φ Φ) := hf.continuous.comp (Φ.symm.continuous.comp B.cont)
  have hl' (x : E3) (hx : Φ x ∈ range B.i) : 24 < C.laplace φ x := by
    obtain ⟨y,hy⟩ := hx
    exact hl _ ⟨y,by simp [hy]⟩
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  let L := max (2*T) (max (10*δ) (K/δ))
  have hL : 2*T ≤ L := le_max_left _ _
  have hL' : 10*δ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL'' : K/δ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hφ' (x : P) : B.pull φ Φ x ∈ Icc (0:ℝ) (δ*L) := by
    have hle := (div_le_iff₀ hδ).mp hL''
    rw [mul_comm] at hle
    exact ⟨hp _,(le_abs_self _).trans ((hK x trivial).trans hle)⟩
  obtain ⟨d,e,p,q,u,v,A,H,hd,he,herr⟩ := fork_exists F w o ht hM hδ hL' hφ hφ'
  have hnot := B.contact C h ha hr hf hl' ht hM (by linarith) (by linarith) A H
  have hf' (x : P) (hx : B.i x ∉ interior (range B.i)) : B.i x ∈ frontier (range B.i) :=
    ⟨subset_closure (mem_range_self _),hx⟩
  by_cases hs : B.interior_arm p
  · have hn : ¬ B.interior_arm q := hnot hs
    unfold interior_arm at hn
    push Not at hn
    obtain ⟨t,ht',hn⟩ := hn
    have h₁ := (A.right.part_way le_rfl ht'.1 (by linarith [ht'.2])).symm
    rw [← A.joint] at h₁
    have h₂ := A.right.part_way ht'.1 (by linarith [ht'.2]) le_rfl
    refine ⟨q t,?_⟩
    obtain ⟨y,z,r,s,h₁',h₂',he'⟩ := short_pair (δ := δ)
      (h₁.trans A.left.way) h₂ ht hT (by nlinarith [ht'.1]) (by nlinarith [ht'.2]) (by linarith)
    exact ⟨y,z,r,s,hf' _ hn,h₁',h₂',he'⟩
  unfold interior_arm at hs
  push Not at hs
  obtain ⟨t,ht',hn⟩ := hs
  have h₁ := A.left.part_way ht'.1 (by linarith [ht'.2]) le_rfl
  have h₂ := (A.left.part_way le_rfl ht'.1 (by linarith [ht'.2])).symm
  rw [A.joint] at h₂
  obtain ⟨y,z,r,s,h₁',h₂',he'⟩ := short_pair (δ := δ)
    h₁ (h₂.trans A.right.way) ht hT (by nlinarith [ht'.2]) (by nlinarith [ht'.1]) (by linarith)
  exact ⟨p t,y,z,r,s,hf' _ hn,h₁',h₂',he'⟩

def touching (F : C(P,Circle)) (T : ℝ) :=
  {t : P × (P × ℝ) × (P × ℝ) |
    B.i t.1 ∈ frontier (range B.i) ∧
    (Way F t.1 t.2.1.1 T t.2.1.2) ∧ (Way F t.1 t.2.2.1 T t.2.2.2)}

omit h ha [ProperSpace X] [MeasurableSpace X] in
theorem touching_compact (ht : Tight F M) (hm : 0 ≤ M) (T : ℝ) :
    IsCompact (B.touching F T) := by
  have hc : IsClosed (B.touching F T) := by
    unfold touching
    simp only [ofPred_and]
    refine IsClosed.inter (isClosed_frontier.preimage (B.cont.comp continuous_fst))
      (IsClosed.inter ?_ ?_)
    · simpa only [le_refl,true_and] using (closed_way ht hm
        (x := fun t : P × (P × ℝ) × (P × ℝ) => t.1) (y := fun t => t.2.1.1)
        (d := fun _ => T) (r := fun t => t.2.1.2) continuous_fst
        (by fun_prop) continuous_const (by fun_prop) T)
    simpa only [le_refl,true_and] using (closed_way ht hm
      (x := fun t : P × (P × ℝ) × (P × ℝ) => t.1) (y := fun t => t.2.2.1)
      (d := fun _ => T) (r := fun t => t.2.2.2) continuous_fst
      (by fun_prop) continuous_const (by fun_prop) T)
  have hb : IsCompact ((univ : Set P) ×ˢ Icc (-(M*T)) (M*T)) :=
    isCompact_univ.prod isCompact_Icc
  refine (isCompact_univ.prod (hb.prod hb)).of_isClosed_subset hc ?_
  rintro ⟨x,⟨y,r⟩,⟨z,s⟩⟩ ⟨-,hy,hz⟩
  exact ⟨trivial,⟨trivial,abs_le.mp (ht hy)⟩,⟨trivial,abs_le.mp (ht hz)⟩⟩

theorem calibrated (hr : ∀ z, Φ z ∈ range B.i → ∀ w, 0 ≤ C.ricci z w)
    (F : C(P,Circle)) (w : C(P,ℝ)) (o : P) (ht : Tight (adjusted F w) (optimum F))
    (hM : 0 < optimum F) (hT : 0 < T) :
    ∃ x y z, B.i x ∈ frontier (range B.i) ∧
      Way (adjusted F w) x y T (-(optimum F*T)) ∧
      Way (adjusted F w) x z T (optimum F*T) := by
  have hs (δ : ℝ) := B.near_contact (δ := δ) C h ha hr F w o ht hM hT
  obtain ⟨x,y,z,r,s,hx,hy,hz,-⟩ := hs 1 one_pos
  have he : (B.touching (adjusted F w) T).Nonempty :=
    ⟨(x,(y,r),(z,s)),hx,hy,hz⟩
  let E := fun t : P × (P × ℝ) × (P × ℝ) => optimum F*(2*T) - (t.2.2.2 - t.2.1.2)
  obtain ⟨t,⟨ha,hb,hc⟩,hmin⟩ := (B.touching_compact ht hM.le T).exists_isMinOn he
    (show ContinuousOn E _ by unfold E; fun_prop)
  have hle : E t ≤ 0 := by
    by_contra! hh
    obtain ⟨x',y',z',r',s',hx',hy',hz',h'⟩ := hs _
      (show 0 < E t / (4*optimum F) by positivity)
    have hh' : E t ≤ optimum F*(2*T)-(s'-r') := hmin
      (show (x',(y',r'),(z',s')) ∈ B.touching (adjusted F w) T from ⟨hx',hy',hz'⟩)
    rw [show 2 * optimum F * (E t / (4 * optimum F)) = E t/2 by field_simp; norm_num] at h'
    linarith
  unfold E at hle
  have hb' := abs_le.mp (ht hb)
  have hc' := abs_le.mp (ht hc)
  rw [show t.2.1.2 = -(optimum F*T) by linarith] at hb
  rw [show t.2.2.2 = optimum F*T by linarith] at hc
  exact ⟨_,_,_,ha,hb,hc⟩
end Domain

end StationaryEnds.RiemannianAppendix.Cut.Calibration
