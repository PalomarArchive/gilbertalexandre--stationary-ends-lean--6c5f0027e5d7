module

public import StationaryEnds.Completeness.ReachDirections

/-!
# An escaping minimizing geodesic of finite length

In a nonproper physical chart choose the common minimizing direction
from compact exhaustion. Agreement of geodesic solutions on overlapping
time intervals gives a genuine geodesic, parametrized by its remaining
length. Its radius of compactness equals that remaining length.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


structure Terminal (C : MetricConnection g) (Φ : E3 ≃ₜ X) (q u : ℝ → E3) (b : ℝ) : Prop where
  positive : 0 < b
  unit : ∀ a ∈ Ioc 0 b, C.UnitArc a b q u
  distance : ∀ a d : ℝ, 0 < a → a ≤ d → d ≤ b → dist (Φ (q d)) (Φ (q a)) = d-a
  escapes : Tendsto q (𝓝[>] 0) (cocompact E3)

variable {x : X} {B : Frame}

omit [MeasurableSpace X] in
lemma reverse_arc {R S : ℝ} (A : Radial C Φ x B R) {v : E3} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : S-t ∈ Icc 0 R) :
    let Q := fun r => A.F ((S-r) • v)
    let U := fun r => -(fderiv ℝ A.F ((S-r) • v) v)
    HasDerivAt Q (U t) t ∧ HasDerivAt U (-(C.Γ (Q t) (U t) (U t))) t ∧
      g (Q t) (U t) (U t) = 1 := by
  have hu := A.unit _ hv
  have hd := (hasDerivAt_id' t).const_sub S
  constructor
  · simpa only [Function.comp_def,neg_one_smul] using (hu.tangent _ ht).scomp t hd
  constructor
  · simpa only [Function.comp_def,neg_one_smul,neg_neg,map_neg,neg_apply] using
      ((hu.motion _ ht).scomp t hd).fun_neg
  simpa only [map_neg,neg_apply,neg_neg] using hu.unit _ ht

lemma ray_patching (h : Physical μ Φ g) (hn : ¬ ProperSpace X) (hp : 0 < reachRadius x)
    (A : ∀ r : Ioo 0 (reachRadius x), Radial C Φ x B r.val) {v : E3} (hv : ‖v‖ = 1)
    (hd : ∀ r, v ∈ (A r).towards) :
    ∃ q u : ℝ → E3, ∀ t ∈ Ioo 0 (reachRadius x),
      HasDerivAt q (u t) t ∧ HasDerivAt u (-(C.Γ (q t) (u t) (u t))) t ∧
      g (q t) (u t) (u t) = 1 ∧ reachRadius (Φ (q t)) = t := by
  let S := reachRadius x
  have ex (t : ℝ) : ∃ r : Ioo 0 S, t ∈ Ioo 0 S → S-t < r.val := by
    by_cases h : t ∈ Ioo 0 S
    · exact ⟨⟨S-t/2,by linarith [h.1,h.2],by linarith [h.1]⟩,fun _ => by
        change S-t < S-t/2
        linarith [h.1]⟩
    exact ⟨⟨_,half_pos hp,half_lt_self hp⟩, fun ht => (h ht).elim⟩
  choose r hr using ex
  let q := fun t : ℝ => (A (r t)).F ((S-t) • v)
  let u := fun t : ℝ => -(fderiv ℝ (A (r t)).F ((S-t) • v) v)
  refine ⟨q,u,?_⟩
  intro t ht
  have hi : S-t ∈ Icc 0 (r t).val := ⟨sub_nonneg.mpr ht.2.le,(hr t ht).le⟩
  have hj : ∀ᶠ y in 𝓝 t, S-y < (r t).val :=
    (continuous_const.sub continuous_id).continuousAt.eventually (gt_mem_nhds (hr t ht))
  let Q := fun y : ℝ => (A (r t)).F ((S-y) • v)
  let U := fun y : ℝ => -(fderiv ℝ (A (r t)).F ((S-y) • v) v)
  have he : ∀ᶠ y in 𝓝 t, q y = Q y ∧ u y = U y := by
    filter_upwards [hj,isOpen_Ioo.mem_nhds ht] with y hy hy'
    have hm := (A (r y)).agrees (A (r t)) hv (sub_nonneg.mpr hy'.2.le) (hr y hy').le hy.le
    exact ⟨hm.1,congrArg Neg.neg hm.2⟩
  obtain ⟨hQ,hU,hs⟩ := reverse_arc (A (r t)) hv hi
  refine ⟨hQ.congr_of_eventuallyEq (he.mono fun _ h => h.1),
    hU.congr_of_eventuallyEq (he.mono fun _ h => h.2),hs,?_⟩
  change reachRadius (Φ ((A (r t)).F ((S-t) • v))) = t
  exact (Radial.towards_restrict hn h (A (r t)) (hd (r t)) hi).2.trans
    (show S - (S-t) = t by ring)

theorem escaping_segment [BorelSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (hn : ¬ ProperSpace X) :
    ∃ (q u : ℝ → E3) (b : ℝ), Terminal C Φ q u b := by
  let x := Φ 0
  have := chart_local Φ
  have hp := radius_pos hn x
  obtain ⟨B,hB⟩ := C.exists_orthonormal (Φ.symm x)
  let A := fun r : Ioo 0 (reachRadius x) =>
    Classical.choice (radial_exists h ha C hB r.2.1.le (radius_compact r.2.2))
  obtain ⟨v,hv,hd⟩ := Radial.shared_direction hn h ha A
  obtain ⟨q,u,he⟩ := ray_patching h hn hp A hv hd
  let b := reachRadius x / 2
  have hb : 0 < b := half_pos hp
  have hi (t : ℝ) (ht : t ∈ Ioc 0 b) := he t ⟨ht.1,ht.2.trans_lt (half_lt_self hp)⟩
  have hu (a : ℝ) (ha : a ∈ Ioc 0 b) : C.UnitArc a b q u := by
    have hs : Icc a b ⊆ Ioc 0 b := fun _ ht => ⟨ha.1.trans_le ht.1,ht.2⟩
    exact ⟨⟨fun t ht => (hi t (hs ht)).1,fun t ht => (hi t (hs ht)).2.1⟩,
      fun t ht => (hi t (hs ht)).2.2.1⟩
  refine ⟨q,u,b,hb,hu,?_,?_⟩
  · intro a d h₀ h₁ h₂
    have ha' : a ∈ Ioc 0 b := ⟨h₀,h₁.trans h₂⟩
    have hd' : d ∈ Ioc 0 b := ⟨h₀.trans_le h₁,h₂⟩
    refine le_antisymm (arc_distance h (unit_subarc (hu a ha') le_rfl h₂) h₁) ?_
    have hr := radius_le hn (Φ (q d)) (Φ (q a))
    rw [(hi d hd').2.2.2,(hi a ha').2.2.2,dist_comm] at hr
    linarith
  have hm : Tendsto (fun t => reachRadius (Φ (q t))) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hb] with t ht
    exact (hi t ht).2.2.2.symm
  have ht := Φ.symm.isClosedEmbedding.tendsto_cocompact.comp
    (radius_escape hn (f := fun t => Φ (q t)) hm)
  simpa only [Function.comp_def, Φ.symm_apply_apply] using ht

end StationaryEnds.Completeness
