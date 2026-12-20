module

public import StationaryEnds.Completeness.CompactRadius

/-!
# Unit-speed metric arcs from finite interpolation

Impose the distance equations at finitely many times, choosing the
latest point first and then interpolating backward. Compactness gives
the simultaneous solution even on a half-open interval ending at a
noncompact radius. A descending Lipschitz function records either the
distance to the required endpoint or the radius of compactness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


variable {X : Type*} [MetricSpace X] {x : X} {F : X → ℝ} {S : Set ℝ}

namespace Interpolation

def Conditions (x : X) (F : X → ℝ) (S : Set ℝ) (q : ℝ → X) : Prop :=
  (∀ t ∈ S, dist (q t) x = t ∧ F (q t) = F x - t) ∧
    ∀ s ∈ S, ∀ t ∈ S, dist (q s) (q t) = |s-t|

variable (hi : IntermediatePoints X)
  (hc : ∀ t ∈ S, 0 ≤ t ∧ IsCompact (closedBall x t))
  (hf : ∀ x y, F x ≤ F y + dist y x)

include hi hc hf in
lemma finite (T : Finset ℝ) (hs : ↑T ⊆ S)
    (y : X) (hy : F y = F x - dist y x) (hd : ∀ t ∈ T, t ≤ dist y x) :
    ∃ q : ℝ → X, Conditions x F T q ∧ ∀ t ∈ T, dist (q t) y = dist y x - t := by
  induction T using Finset.induction_on_max generalizing y with
  | empty => exact ⟨fun _ => x,by simp [Conditions]⟩
  | insert a T ha ih =>
    have h₁ := hd a (Finset.mem_insert_self _ _)
    obtain ⟨h₀,hc'⟩ := hc a (hs (Finset.mem_insert_self _ _))
    obtain ⟨z,hz,hzy⟩ := compact_between hi hc' (y := y) ⟨h₀,h₁.trans_eq (dist_comm _ _)⟩
    rw [dist_comm x y] at hzy
    have he : F z = F x - dist z x := by linarith [hf z y,hf x z]
    obtain ⟨q,hq,hq'⟩ := ih (fun t ht => hs (Finset.mem_insert_of_mem ht))
      z he (fun t ht => (ha t ht).le.trans_eq hz.symm)
    let p := Function.update q a z
    have hp : p a = z := Function.update_self ..
    have hi' (t : ℝ) (ht : t ∈ T) : p t = q t := Function.update_of_ne (ha t ht).ne ..
    have hl (t : ℝ) (ht : t ∈ T) : dist (p t) (p a) = |t-a| := by
      rw [hp,hi' t ht,hq' t ht,hz,abs_of_nonpos (sub_nonpos.mpr (ha t ht).le)]
      ring
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · rw [hp]
        exact ⟨hz,by rwa [← hz]⟩
      rw [hi' _ ht]
      exact hq.1 t ht
    · intro s hs t ht
      rcases Finset.mem_insert.mp hs with hsa|hs' <;>
        rcases Finset.mem_insert.mp ht with hta|ht'
      · simp [hsa,hta]
      · rw [hsa,dist_comm,abs_sub_comm]
        exact hl _ ht'
      · rw [hta]
        exact hl _ hs'
      rw [hi' _ hs',hi' _ ht']
      exact hq.2 _ hs' _ ht'
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · rw [hp,dist_comm]
        linarith
      rw [hi' _ ht]
      have hh := (hq.1 t ht).1
      linarith [hq' t ht,dist_comm z y,dist_comm y (q t),dist_triangle y (q t) x,
        dist_triangle (q t) z y]

lemma conditions_closed (x : X) (hf : Continuous F) (S : Set ℝ) :
    IsClosed {q | Conditions x F S q} := by
  simp only [Conditions,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => ?_)
  · exact (isClosed_eq ((continuous_apply t).dist continuous_const) continuous_const).inter
      (isClosed_eq (hf.comp (continuous_apply t)) continuous_const)
  exact isClosed_eq ((continuous_apply s).dist (continuous_apply t)) continuous_const

lemma Conditions.mono {q : ℝ → X} {T : Set ℝ} (h : Conditions x F S q) (ht : T ⊆ S) :
    Conditions x F T q :=
  ⟨fun _ h₁ => h.1 _ (ht h₁),fun _ h₁ _ h₂ => h.2 _ (ht h₁) _ (ht h₂)⟩

include hi hc hf in
theorem interpolate (hcf : Continuous F)
    (h : ∀ t ∈ S, ∃ y, dist y x = t ∧ F y = F x - t) :
    ∃ q : ℝ → X, Conditions x F S q := by
  classical
  let B := fun t => if t ∈ S then closedBall x t else {x}
  have hb : IsCompact (univ.pi B) := by
    refine isCompact_univ_pi fun t => ?_
    by_cases ht : t ∈ S
    · simpa [B,ht] using (hc t ht).2
    simp [B,ht]
  have hx (t : ℝ) : x ∈ B t := by
    by_cases ht : t ∈ S
    · simpa [B,ht] using (hc t ht).1
    simp [B,ht]
  let K (T : Finset ℝ) := univ.pi B ∩ {q | Conditions x F (↑T ∩ S) q}
  have hm (T T' : Finset ℝ) (hh : T ⊆ T') : K T' ⊆ K T :=
    fun _ h => ⟨h.1,h.2.mono (fun _ hu => ⟨hh hu.1,hu.2⟩)⟩
  have hd : Directed (· ⊇ ·) K := fun T T' =>
    ⟨_,hm _ _ (Finset.subset_union_left (s₁ := T) (s₂ := T')),
      hm _ _ Finset.subset_union_right⟩
  have hk (T : Finset ℝ) : IsCompact (K T) := hb.inter_right (conditions_closed x hcf _)
  have hn (T : Finset ℝ) : (K T).Nonempty := by
    let U := T.filter (· ∈ S)
    have hu : (↑U : Set ℝ) = ↑T ∩ S := by ext; simp [U]
    have hs : ↑U ⊆ S := hu.subset.trans inter_subset_right
    by_cases hn : U.Nonempty
    · have ht := U.max'_mem hn
      obtain ⟨y,hy,hF⟩ := h _ (hs ht)
      obtain ⟨q,hq,_⟩ := finite hi hc hf U hs y (by rwa [hy])
        (fun _ h => (Finset.le_max' _ _ h).trans_eq hy.symm)
      let p := fun t => if t ∈ U then q t else x
      have hp (t : ℝ) (h : t ∈ U) : p t = q t := by simp [p,h]
      refine ⟨p,?_,?_⟩
      · intro t _
        by_cases h : t ∈ U
        · rw [hp _ h]
          simp [B,hs h,(hq.1 t h).1]
        simpa [p,h] using hx t
      · change Conditions x F (↑T ∩ S) p
        rw [← hu]
        exact ⟨fun t h => by rw [hp _ h]; exact hq.1 _ h,
          fun s h t h' => by rw [hp _ h,hp _ h']; exact hq.2 _ h _ h'⟩
    refine ⟨fun _ => x,fun t _ => hx t,?_⟩
    change Conditions x F (↑T ∩ S) _
    simp [← hu,Finset.not_nonempty_iff_eq_empty.mp hn,Conditions]
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn hk (fun T => (hk T).isClosed)
  refine ⟨q,fun t ht => ?_,fun s hs t ht => ?_⟩
  · exact (mem_iInter.mp hq {t}).2.1 t ⟨by simp,ht⟩
  exact (mem_iInter.mp hq {s,t}).2.2 s ⟨by simp,hs⟩ t ⟨by simp,ht⟩

end Interpolation

def UnitArc (q : ℝ → X) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, dist (q s) (q t) = |s-t|

lemma UnitArc.mono {q : ℝ → X} {T : Set ℝ} (h : UnitArc q S) (hs : T ⊆ S) : UnitArc q T :=
  fun s hs' t ht => h s (hs hs') t (hs ht)

lemma UnitArc.continuous {q : ℝ → X} (h : UnitArc q S) : ContinuousOn q S := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [h _ hs _ ht,Real.dist_eq,NNReal.coe_one,one_mul]

theorem unit_arc [ProperSpace X] (hi : IntermediatePoints X) (x y : X) :
    ∃ q : ℝ → X, UnitArc q (Icc 0 (dist x y)) ∧ q 0 = x ∧ q (dist x y) = y := by
  let S := Icc 0 (dist x y)
  let F := fun z => dist z y
  have hf (u v : X) : F u ≤ F v + dist v u := by
    rw [dist_comm v u,add_comm]
    exact dist_triangle _ _ _
  have hs (t : ℝ) (ht : t ∈ S) : ∃ z, dist z x = t ∧ F z = F x - t := by
    obtain ⟨z,hz,he⟩ := compact_between hi (isCompact_closedBall _ _) ht
    exact ⟨z,hz,by unfold F; rw [dist_comm z y]; linarith⟩
  obtain ⟨q,hq,hq'⟩ := Interpolation.interpolate (S := S) (x := x) hi (fun _ ht => ⟨ht.1,isCompact_closedBall _ _⟩)
    hf (continuous_id.dist continuous_const) hs
  have h₀ := (hq 0 (left_mem_Icc.mpr dist_nonneg)).1
  have h₁ := (hq _ (right_mem_Icc.mpr dist_nonneg)).2
  unfold F at h₁
  rw [sub_self] at h₁
  exact ⟨q,hq',dist_eq_zero.mp h₀,dist_eq_zero.mp h₁⟩

theorem incomplete_arc [WeaklyLocallyCompactSpace X] (hi : IntermediatePoints X) (x : X)
    (hn : ¬ ProperSpace X) :
    ∃ (b : ℝ) (q : ℝ → X), 0 < b ∧ UnitArc q (Ioc 0 b) ∧
      (∀ t ∈ Ioc 0 b, q t ≠ x) ∧ Tendsto q (𝓝[>] 0) (cocompact X) := by
  let ρ := reachRadius x
  have hh : 0 < ρ := radius_pos hn x
  have hs (t : ℝ) (ht : t ∈ Ico 0 ρ) : ∃ z, dist z x = t ∧ reachRadius z = ρ - t :=
    radius_target hn hi ht.1 ht.2
  obtain ⟨p,hp,hp'⟩ := Interpolation.interpolate (x := x) (S := Ico 0 ρ) hi
    (fun _ ht => ⟨ht.1,radius_compact ht.2⟩) (radius_le hn) (radius_continuous hn) hs
  let q := fun t => p (ρ-t)
  have hu (t : ℝ) (ht : t ∈ Ioc 0 (ρ/2)) : ρ-t ∈ Ico 0 ρ :=
    ⟨by linarith [ht.2],sub_lt_self _ ht.1⟩
  refine ⟨ρ/2,q,half_pos hh,?_,?_,radius_escape hn ?_⟩
  · intro s hs t ht
    unfold q
    rw [hp' _ (hu _ hs) _ (hu _ ht),show ρ-s-(ρ-t) = -(s-t) by ring,abs_neg]
  · intro t ht
    have hd : dist (q t) x = ρ-t := (hp _ (hu t ht)).1
    exact dist_pos.mp (by rw [hd]; linarith [ht.2])
  have he : (fun t => reachRadius (q t)) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hh)] with t ht
    exact ((hp _ (hu _ ht)).2).trans (sub_sub_cancel _ _)
  exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.congr' he.symm

end StationaryEnds.Completeness.Full
