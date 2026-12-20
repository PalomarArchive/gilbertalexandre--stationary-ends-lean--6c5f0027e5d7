module

public import StationaryEnds.RiemannianAppendix.AppendixAnnuli

/-!
# Intrinsic distance estimates for maps on ends

The speed estimate is used on segments avoiding a fixed compact set.
When a minimizing segment meets that set, the radial inequalities give
the same estimate up to a bounded additive error.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open ADM (infinity)
open Completion

namespace Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
    {g : E3 → Bil3}

theorem euclidean_segments : UnitSegments (Homeomorph.refl E3) (fun _ => flatMetric) := by
  intro x y hxy
  let v := (dist x y)⁻¹ • (y-x)
  have hd := dist_pos.mpr hxy
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul_of_nonneg (by positivity),← dist_eq_norm,dist_comm y x,
      inv_mul_cancel₀ hd.ne']
  refine ⟨fun t => x + t • v,by fun_prop,by simp,?_,?_⟩
  · change x + dist x y • v = y
    unfold v
    rw [smul_inv_smul₀ hd.ne']
    abel
  intro t _
  refine ⟨v,?_,?_⟩
  · simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
  rw [flatMetric_apply,real_inner_self_eq_norm_sq,hv,one_pow]

theorem Physical.subsegment (h : Physical μ Φ g) {T a b : ℝ} {γ : ℝ → E3}
    (hc : Continuous γ)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt γ v t ∧ g (γ t) v v = 1)
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b) :
    dist (Φ (γ b)) (Φ (γ a)) ≤ b-a := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  have ht : 0 < b-a := by linarith
  have hγ (t : ℝ) (ht : t ∈ Ioo 0 (b-a)) :
      ∃ v, HasDerivAt (fun u => γ (u+a)) v t ∧ g (γ (t+a)) v v ≤ 1^2 := by
    obtain ⟨v,hv,hg⟩ := hd (t+a) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨v,?_,by rw [hg,one_pow]⟩
    simpa only [one_smul,Function.comp_def] using
      hv.scomp t ((hasDerivAt_id' t).add_const a)
  have hh := h.distance_of_speed (γ := fun u => γ (u+a))
    (by fun_prop) ht zero_le_one hγ
  simpa only [sub_add_cancel,zero_add,one_mul] using hh

theorem Physical.segment_avoids (h : Physical μ Φ g) {x y : E3} {o : X} {R : ℝ}
    {γ : ℝ → E3} (hc : Continuous γ) (h₀ : γ 0 = x)
    (h₁ : γ (dist (Φ x) (Φ y)) = y)
    (hd : ∀ t ∈ Ioo 0 (dist (Φ x) (Φ y)), ∃ v, HasDerivAt γ v t ∧ g (γ t) v v = 1)
    (hxy : dist (Φ x) (Φ y) + 2*R < dist (Φ x) o + dist (Φ y) o)
    {t : ℝ} (ht : t ∈ Icc 0 (dist (Φ x) (Φ y))) : R < dist (Φ (γ t)) o := by
  have hl := h.subsegment hc hd le_rfl ht.2 ht.1
  have hu := h.subsegment hc hd ht.1 le_rfl ht.2
  rw [h₀,dist_comm] at hl
  rw [h₁] at hu
  linarith [dist_triangle (Φ x) (Φ (γ t)) o,dist_triangle (Φ y) (Φ (γ t)) o]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y} {Ψ : E3 ≃ₜ Y}
    {g' : E3 → Bil3} [ProperSpace X] [ProperSpace Y]
    {o : X} {p : Y} {F G : E3 → E3} {C : ℝ}

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem radial_bound_at_infinity (hC : 1 < C)
    (hG : Tendsto G infinity infinity)
    (hinv : ∀ x, G (F x) = x ∨ Ψ (F x) = p)
    (hrad : Tendsto (fun x => dist (Ψ (F x)) p / dist (Φ x) o) infinity (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, dist (Ψ (F x)) p ≤ C * dist (Φ x) o + K := by
  obtain ⟨R,hr,hR⟩ := (((at_infinity_iff Φ o).mp (hrad.eventually (gt_mem_nhds hC))).and
    (eventually_ge_atTop 0)).exists
  have ht : Tendsto (fun x => dist (Φ x) o) infinity atTop := by
    rw [infinity_eq_cocompact]
    exact (tendsto_dist_right_cocompact_atTop o).comp Φ.isClosedEmbedding.tendsto_cocompact
  obtain ⟨K,hk,hK⟩ := (((at_infinity_iff Ψ p).mp
    ((ht.comp hG).eventually (eventually_gt_atTop R))).and (eventually_gt_atTop 0)).exists
  refine ⟨K,hK,fun x => ?_⟩
  by_cases hl : K < dist (Ψ (F x)) p
  · have h' : G (F x) = x := (hinv x).resolve_right (fun he => by
      rw [he,dist_self] at hl; exact (lt_asymm hl hK))
    have hx : R < dist (Φ (G (F x))) o := hk _ hl
    rw [h'] at hx
    exact ((div_lt_iff₀ (hR.trans_lt hx)).mp (hr x hx)).le.trans (le_add_of_nonneg_right hK.le)
  exact (not_lt.mp hl).trans (le_add_of_nonneg_left
    (mul_nonneg (by linarith) dist_nonneg))

theorem compare_distance_at_infinity (h : Physical μ Φ g) (h' : Physical ν Ψ g')
    (hγ : UnitSegments Φ g) (hC : 1 < C)
    (hG : Tendsto G infinity infinity)
    (hinv : ∀ x, G (F x) = x ∨ Ψ (F x) = p)
    (hrad : Tendsto (fun x => dist (Ψ (F x)) p / dist (Φ x) o) infinity (𝓝 1))
    (hd : ∀ᶠ x in infinity, DifferentiableAt ℝ F x ∧
      ∀ v, g' (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) ≤ C^2 * g x v v) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, dist (Ψ (F x)) (Ψ (F y)) ≤ C * dist (Φ x) (Φ y) + D := by
  obtain ⟨K,hK,hb⟩ := radial_bound_at_infinity hC hG hinv hrad
  obtain ⟨R,hr,hR⟩ := (((at_infinity_iff Φ o).mp hd).and (eventually_gt_atTop 0)).exists
  have hc : 0 < C := by linarith
  let D := 2*C*R + 2*K
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun x y => ?_⟩
  by_cases hl : dist (Φ x) (Φ y) + 2*R < dist (Φ x) o + dist (Φ y) o
  · by_cases he : x = y
    · simpa [he] using hD.le
    obtain ⟨γ,hγ,h₀,h₁,hs⟩ := hγ x y he
    have hpath := fun t ht => hr _ (h.segment_avoids hγ h₀ h₁ hs hl (t:=t) ht)
    have hcont : ContinuousOn (F ∘ γ) (Icc 0 (dist (Φ x) (Φ y))) :=
      fun t ht => (hpath t ht).1.continuousAt.comp_continuousWithinAt
        (hγ.continuousAt.continuousWithinAt)
    have ht := dist_pos.mpr (Φ.injective.ne he)
    have hlen : dist (Ψ ((F ∘ γ) (dist (Φ x) (Φ y)))) (Ψ ((F ∘ γ) 0)) ≤
        C * dist (Φ x) (Φ y) := by
      refine h'.distance_of_speed hcont ht hc.le ?_
      intro t ht
      obtain ⟨v,hv,hg⟩ := hs t ht
      obtain ⟨hf,hm⟩ := hpath t (Ioo_subset_Icc_self ht)
      refine ⟨_,hf.hasFDerivAt.comp_hasDerivAt t hv,?_⟩
      simpa only [hg,mul_one,Function.comp_apply] using hm v
    rw [Function.comp_apply,Function.comp_apply,h₁,h₀,dist_comm] at hlen
    exact hlen.trans (le_add_of_nonneg_right hD.le)
  unfold D
  linarith [dist_triangle_right (Ψ (F x)) (Ψ (F y)) p,hb x,hb y,
    mul_le_mul_of_nonneg_left (not_lt.mp hl) hc.le]

end Blowdown

end StationaryEnds.RiemannianAppendix
