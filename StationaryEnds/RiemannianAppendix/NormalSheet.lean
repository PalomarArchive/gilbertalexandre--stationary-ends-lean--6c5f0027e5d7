module

public import StationaryEnds.RiemannianAppendix.RibbonGluing
public import StationaryEnds.RiemannianAppendix.CompactLength

/-!
# A normal sheet over a compact region

The projection is a normal coordinate map followed by a collar
retraction. Only the compact subset lying over the region itself is
used to lift paths. The projection of a chord between different lifts
may pass through the collar.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric
open scoped NNReal

/-- A normal parametrization at a point of a compact piece. The
transition maps identify different sheets over the same basepoint. -/
structure NormalSheet (P : Type) [MetricSpace P] (K : ℝ) (p : P) where
  proj : E3 → P
  lip : LipschitzOnWith K.toNNReal proj (ball 0 1)
  origin : proj 0 = p
  core : Set E3
  compact : IsCompact core
  small : core ⊆ closedBall 0 (1/10)
  start : (0:E3) ∈ core
  branch : ∀ u ∈ core, ‖u‖ < 1/10 → ∃ U ∈ 𝓝 (proj u), ∃ σ : P → E3,
    ContinuousOn σ U ∧ σ (proj u) = u ∧ ∀ q ∈ U,
      σ q ∈ core ∧ proj (σ q) = q ∧ dist (σ q) u ≤ K * dist q (proj u)
  cover : ∀ q, dist q p < 1/K → ∃ z : E3, ‖z‖ ≤ 1/10 ∧ proj z = q
  transition : ∀ u ∈ core, proj u = p → ∃ T : E3 → E3, T 0 = u ∧ LipschitzWith 4 T ∧
    ∀ z, ‖z‖ ≤ 1/10 → proj (T z) = proj z

structure SheetAtlas (P : Type) [MetricSpace P] (K : ℝ) where
  sheets : ∀ p, NormalSheet P K p
  diameter : ∀ p q : P, dist p q ≤ K

namespace NormalSheet

variable {P : Type} [MetricSpace P] {K : ℝ} {p : P} (B : NormalSheet P K p)

theorem core_norm {u : E3} (hu : u ∈ B.core) : ‖u‖ ≤ 1/10 := by
  simpa only [mem_closedBall,dist_zero_right] using B.small hu

theorem core_subset : B.core ⊆ ball 0 1 := by
  intro u hu
  rw [mem_ball,dist_zero_right]
  linarith [B.core_norm hu]

theorem circle_lift (f : C(P,Circle)) :
    ∃ F : E3 → ℝ, Continuous F ∧ ∀ z, ‖z‖ ≤ 1/2 → (F z : Circle) = f (B.proj z) := by
  let c := fun z : E3 => (max 1 (2*‖z‖))⁻¹ • z
  have hn (z : E3) : 0 < max 1 (2*‖z‖) := by positivity
  have hc : Continuous c := by
    unfold c
    exact Continuous.smul (Continuous.inv₀ (by fun_prop) (fun z => (hn z).ne')) continuous_id
  have hm (z : E3) : c z ∈ ball (0:E3) 1 := by
    unfold c
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hn z)),inv_mul_lt_iff₀ (hn z)]
    linarith [le_max_right (1:ℝ) (2*‖z‖),le_max_left (1:ℝ) (2*‖z‖)]
  let g : C(E3,Circle) := ⟨_,f.continuous.comp (B.lip.continuousOn.comp_continuous hc hm)⟩
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F,⟨_,he⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g 0 a ha
  refine ⟨F,F.continuous,fun z hz => ?_⟩
  have hz' : c z = z := by simp [c,max_eq_left (show 2*‖z‖ ≤ 1 by linarith)]
  exact (congrFun he z).trans (congrArg (f ∘ B.proj) hz')

def angle (f : C(P,Circle)) : E3 → ℝ := (B.circle_lift f).choose

theorem angle_cont (f : C(P,Circle)) : Continuous (B.angle f) :=
  (B.circle_lift f).choose_spec.1

theorem angle_eq (f : C(P,Circle)) {z : E3} (hz : ‖z‖ ≤ 1/2) :
    (B.angle f z : Circle) = f (B.proj z) :=
  (B.circle_lift f).choose_spec.2 _ hz

variable (γ : RectLoop P)

/-- Lift one turn of a short loop starting at any nearby preimage.
Reachable times are tested using all circle maps at once. -/
theorem lift_once (hK : 0 < K) {x : E3} (hx : x ∈ B.core)
    (he : B.proj x = γ.path 0) (hsmall : ‖x‖ + K * γ.length < 1/10) :
    ∃ y ∈ B.core, B.proj y = γ.path 0 ∧ ‖y‖ ≤ ‖x‖ + K * γ.length ∧
      ∀ f : C(P,Circle), B.angle f y - B.angle f x = winding f γ := by
  choose w hw using fun f : C(P,Circle) => Lift.exists_lift γ.continuous f.continuous
  let T := Icc (0:ℝ) 1 ×ˢ B.core
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod B.compact)
  let time := fun a : T => a.val.1
  let place := fun a : T => a.val.2
  have ht : Continuous time := continuous_fst.comp continuous_subtype_val
  have hp : Continuous place := continuous_snd.comp continuous_subtype_val
  let R := {a : T | B.proj (place a) = γ.path (time a)} ∩
    {a | ‖place a‖ ≤ ‖x‖ + K * γ.travel (time a)} ∩
    ⋂ f : C(P,Circle), {a | B.angle f (place a) - B.angle f x = w f (time a) - w f 0}
  have hR : IsCompact R := by
    apply IsClosed.isCompact
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_iInter fun f => ?_)
    · exact isClosed_eq (B.lip.continuousOn.comp_continuous hp (fun a => B.core_subset a.property.2))
        (γ.continuous.comp_continuous ht fun a => a.property.1)
    · exact isClosed_le hp.norm (continuous_const.add (continuous_const.mul
        (γ.travel_cont.comp_continuous ht fun a => a.property.1)))
    exact isClosed_eq (((B.angle_cont f).comp hp).sub continuous_const)
      (((hw f).cont.comp_continuous ht fun a => a.property.1).sub continuous_const)
  have hn : R.Nonempty := by
    refine ⟨⟨(0,x),left_mem_Icc.mpr zero_le_one,hx⟩,⟨he,?_⟩,mem_iInter.mpr fun f => ?_⟩
    · change ‖x‖ ≤ ‖x‖ + K * γ.travel 0
      simp [γ.travel_zero]
    change B.angle f x - B.angle f x = w f 0 - w f 0
    simp
  obtain ⟨a,⟨⟨ha,hnorm⟩,hw'⟩,hmax⟩ := hR.exists_isMaxOn hn ht.continuousOn
  let t := time a
  let y := place a
  have ht' : t ∈ Icc (0:ℝ) 1 := a.property.1
  have hy : y ∈ B.core := a.property.2
  have hw₁ (f) : B.angle f y - B.angle f x = w f t - w f 0 := mem_iInter.mp hw' f
  change B.proj y = γ.path t at ha
  change ‖y‖ ≤ ‖x‖ + K * γ.travel t at hnorm
  by_cases ht₁ : t = 1
  · rw [ht₁,←γ.closed] at ha
    rw [ht₁,γ.travel_one] at hnorm
    exact ⟨y,hy,ha,hnorm,fun f => by rw [hw₁,ht₁,winding_eq f γ (hw f)]⟩
  have hlt := lt_of_le_of_ne ht'.2 ht₁
  have hy' : ‖y‖ < 1/10 := by
    have hv := γ.travel_mono ht' (right_mem_Icc.mpr zero_le_one) ht'.2
    rw [γ.travel_one] at hv
    exact (hnorm.trans (by gcongr)).trans_lt hsmall
  obtain ⟨U,hU,σ,hσ,hs,hb⟩ := B.branch y hy hy'
  rw [ha] at hU hs hb
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhdsWithin_iff.mp
    ((γ.continuous t ht').preimage_mem_nhdsWithin hU)
  let u := min 1 (t + η/2)
  have htu : t < u := lt_min hlt (by linarith)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨ht'.1.trans htu.le,min_le_left _ _⟩
  have hm : MapsTo γ.path (Icc t u) U := by
    intro b h
    apply hη'
    refine ⟨?_,⟨ht'.1.trans h.1,h.2.trans hu.2⟩⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2,show u ≤ t + η/2 from min_le_right _ _]
  obtain ⟨hz,hz',hbound⟩ := hb (γ.path u) (hm (right_mem_Icc.mpr htu.le))
  let b : T := ⟨(u,σ (γ.path u)),hu,hz⟩
  have hu' : ‖σ (γ.path u)‖ ≤ ‖x‖ + K * γ.travel u := by
    have hc := γ.travel_le hu ht'
    rw [abs_of_nonneg (sub_nonneg.mpr (γ.travel_mono ht' hu htu.le))] at hc
    rw [dist_eq_norm] at hbound
    linarith [norm_le_norm_sub_add (σ (γ.path u)) y,mul_le_mul_of_nonneg_left hc hK.le]
  have hb' : b ∈ R := by
    refine ⟨⟨hz',hu'⟩,mem_iInter.mpr fun f => ?_⟩
    have hf : Lift γ.path f (B.angle f ∘ σ ∘ γ.path) t u := by
      refine ⟨(B.angle_cont f).comp_continuousOn (hσ.comp
        (γ.continuous.mono (Icc_subset_Icc ht'.1 hu.2)) hm),fun c hc => ?_⟩
      obtain ⟨h₁,h₂,_⟩ := hb _ (hm hc)
      change (B.angle f (σ (γ.path c)) : Circle) = f (γ.path c)
      rw [B.angle_eq f (by linarith [B.core_norm h₁]),h₂]
    have ht₂ := hf.diff_eq ((hw f).restrict ht'.1 hu.2) htu.le
    simp only [Function.comp_apply,hs] at ht₂
    change B.angle f (σ (γ.path u)) - B.angle f x = w f u - w f 0
    linarith [hw₁ f]
  exact (htu.not_ge (hmax hb')).elim

theorem lift_turns (hK : 0 < K) (he : γ.path 0 = p) {n : ℕ}
    (hsmall : (n:ℝ) * (K * γ.length) < 1/10) :
    ∃ y ∈ B.core, B.proj y = p ∧ ‖y‖ ≤ (n:ℝ) * (K * γ.length) ∧
      ∀ f : C(P,Circle), B.angle f y - B.angle f 0 = (n:ℝ) * winding f γ := by
  induction n with
  | zero =>
    refine ⟨0,B.start,B.origin,by simp,fun f => by simp⟩
  | succ n ih =>
    push_cast at hsmall
    obtain ⟨x,hx,hp,hx',hw⟩ := ih (by linarith [mul_nonneg hK.le γ.length_nonneg])
    obtain ⟨y,hy,hq,hy',hv⟩ := B.lift_once γ hK hx (hp.trans he.symm) (by linarith)
    refine ⟨y,hy,hq.trans he,?_,fun f => ?_⟩
    · push_cast
      linarith
    push_cast
    linarith [hw f,hv f]

theorem move (hK : 0 < K) (he : γ.path 0 = p) {n : ℕ}
    (hsmall : (n:ℝ) * (K * γ.length) < 1/10) :
    ∃ T : E3 → E3, LipschitzWith 4 T ∧
      ∀ z, ‖z‖ ≤ 1/10 → ‖T z‖ ≤ 1/2 ∧ B.proj (T z) = B.proj z ∧
        ∀ f : C(P,Circle), B.angle f (T z) - B.angle f z = (n:ℝ) * winding f γ := by
  obtain ⟨y,hy,hp,hy',hw⟩ := B.lift_turns γ hK he hsmall
  obtain ⟨T,hT,hl,ht⟩ := B.transition y hy hp
  have hm (z : E3) (hz : ‖z‖ ≤ 1/10) : ‖T z‖ ≤ 1/2 := by
    have h := hl.dist_le_mul z 0
    rw [hT,dist_zero_right,dist_eq_norm] at h
    norm_num at h
    linarith [norm_le_norm_sub_add (T z) y]
  refine ⟨T,hl,fun z hz => ⟨hm z hz,ht z hz,fun f => ?_⟩⟩
  let a := fun t : ℝ => t • z
  have ha : Continuous a := by unfold a; fun_prop
  have ha' (t : ℝ) (h : t ∈ Icc 0 1) : ‖a t‖ ≤ 1/10 := by
    rw [show a t = t • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    nlinarith [h.2,norm_nonneg z]
  have h₁ : Lift (B.proj ∘ a) f (B.angle f ∘ a) 0 1 :=
    ⟨((B.angle_cont f).comp ha).continuousOn,fun t h => B.angle_eq f (by linarith [ha' t h])⟩
  have h₂ : Lift (B.proj ∘ a) f (B.angle f ∘ T ∘ a) 0 1 :=
    ⟨((B.angle_cont f).comp (hl.continuous.comp ha)).continuousOn,
      fun t h => (B.angle_eq f (hm _ (ha' t h))).trans (congrArg f (ht _ (ha' t h)))⟩
  have hh := h₂.diff_eq h₁ zero_le_one
  simp only [Function.comp_apply,a,one_smul,zero_smul,hT] at hh
  linarith [hw f]

end NormalSheet
end StationaryEnds.RiemannianAppendix.Cut
