module

public import StationaryEnds.Completeness.CompactRadius
public import StationaryEnds.Completeness.CoerciveExponential

/-!
# Normal neighborhoods without a completeness assumption

The auxiliary metric agrees with the physical metric near the
basepoint. Nearly minimizing curves with sufficiently close endpoints
stay in this neighborhood. The Gauss lemma there identifies small
distances in the original metric with the norms of initial vectors.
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

variable {x y : X} {g' : E3 → Bil3} {D : MetricConnection g'} {ν : Measure X}

theorem normal_ball (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (h' : Physical ν Φ g') (A : D.Exponential Φ x)
    (he : g' =ᶠ[𝓝 (Φ.symm x)] g) :
    ∃ R > (0 : ℝ), ∀ y : X, dist y x < R → ∃ v, Φ (A.F v) = y ∧ dist y x = ‖v‖ := by
  obtain ⟨B,hb,hi⟩ := A.normal_near
  have hh : ∀ᶠ y in 𝓝 x, g' (Φ.symm y) = g (Φ.symm y) ∧
      DifferentiableAt ℝ B (Φ.symm y) ∧ A.F ∘ B =ᶠ[𝓝 (Φ.symm y)] id := by
    have hx : Φ.symm x = A.F 0 := Φ.symm_apply_eq.mpr A.base.symm
    rw [← hx] at hi
    exact Φ.symm.continuous.continuousAt.eventually (he.and hi)
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨R,hR,fun y hy => ?_⟩
  let v := B (Φ.symm y)
  have hev : A.F v = Φ.symm y := (hr hy).2.2.self_of_nhds
  have hend : Φ (A.F v) = y := by rw [hev,Φ.apply_symm_apply]
  refine ⟨v,hend,le_antisymm ?_ ?_⟩
  · simpa only [hend,zero_smul,A.base,sub_zero,one_mul] using A.length h' v 0 zero_le_one
  rw [dist_comm]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd := lt_min (show dist x y < R from (dist_comm _ _).trans_lt hy)
    (lt_add_of_pos_right (dist x y) hε)
  obtain ⟨q,u,hq,hx,hy',hl⟩ := ha x y _ hd
  have h₀ : q 0 = A.F 0 := Φ.injective (hx.trans A.base.symm)
  have h₁ : B (q 1) = v := by simp [v,← hy']
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g' (q t) = g (q t) ∧ DifferentiableAt ℝ B (q t) ∧ A.F ∘ B =ᶠ[𝓝 (q t)] id := by
    have hlt := ((split_length h hq ht).trans_lt hl).trans_le (min_le_left _ _)
    have hx' : dist (Φ (q t)) x < R := by
      rw [← hx]
      exact lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) hlt
    simpa only [Φ.symm_apply_apply] using hr hx'
  rw [← h₁]
  refine (A.lifted_length hq (by rw [h₀,hb]) (fun t ht => (hs t ht).2)).trans ?_
  refine le_trans ?_ (hl.le.trans (min_le_right _ _))
  apply le_of_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [(hs t ht).1]

theorem normal_step (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (h' : Physical ν Φ g') (A : D.Exponential Φ x)
    (he : g' =ᶠ[𝓝 (Φ.symm x)] g) (hy : x ≠ y) :
    ∃ v : E3, 0 < ‖v‖ ∧ ‖v‖ + dist y (Φ (A.F v)) = dist x y := by
  have := chart_local Φ
  obtain ⟨R,hR,hreach⟩ := normal_ball h ha h' A he
  obtain ⟨S,hS,hc⟩ := Metric.exists_isCompact_closedBall x
  let r := min (min (R/2) S) (dist x y)
  have hr : 0 < r := lt_min (lt_min (half_pos hR) hS) (dist_pos.mpr hy)
  have hs : r ≤ S := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : IsCompact (closedBall x r) :=
    hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hs)
  obtain ⟨w,hw,hd⟩ := compact_between (chart_intermediate h ha) hc'
    (show r ∈ Icc 0 (dist x y) from ⟨hr.le,min_le_right _ _⟩)
  have hlt : r < R := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  obtain ⟨v,he,hv⟩ := hreach w (hw.trans_lt hlt)
  rw [hw] at hv
  exact ⟨v,hv ▸ hr,by rw [he,← hv,hd]⟩

theorem reaches_to (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (h' : Physical ν Φ g') (hc : Coercive g') (A : D.Exponential Φ x)
    (he : ∀ z ∈ closedBall x (dist y x), g' =ᶠ[𝓝 (Φ.symm z)] g) :
    ∃ v : E3, Φ (A.F v) = y ∧ ‖v‖ = dist y x := by
  by_cases hxy : x = y
  · exact ⟨0, A.base.trans hxy, by simp [hxy]⟩
  let T := {v : E3 | ‖v‖ + dist y (Φ (A.F v)) = dist x y}
  have hk : IsCompact T := by
    have ht : IsClosed T := isClosed_eq (continuous_norm.add
      (continuous_const.dist (Φ.continuous.comp A.smooth.continuous))) continuous_const
    refine (isCompact_closedBall (0:E3) (dist x y)).of_isClosed_subset ht ?_
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_right dist_nonneg).trans_eq hv
  obtain ⟨a,ha',hat⟩ := normal_step h ha h' A (he x (mem_closedBall_self dist_nonneg)) hxy
  obtain ⟨v,hv,hm⟩ := hk.exists_isMaxOn ⟨a,hat⟩ continuous_norm.continuousOn
  have hpos : 0 < ‖v‖ := ha'.trans_le (hm hat)
  let z := Φ (A.F v)
  change ‖v‖ + dist y z = dist x y at hv
  by_cases hz : z = y
  · exact ⟨v,hz,by rw [dist_comm,← hv,hz,dist_self,add_zero]⟩
  have hx : dist z x ≤ ‖v‖ := by simpa [z,A.base] using A.length h' v 0 zero_le_one
  have hzx : z ∈ closedBall x (dist y x) := by
    rw [mem_closedBall,dist_comm y x,← hv]
    exact hx.trans (le_add_of_nonneg_right dist_nonneg)
  obtain ⟨L,hL⟩ := D.exists_orthonormal (Φ.symm z)
  obtain ⟨B,_⟩ := coercive_exponential D hc Φ z hL
  obtain ⟨p,hp,hq⟩ := normal_step h ha h' B (he z hzx) hz
  let w := Φ (B.F p)
  have hw : dist w z ≤ ‖p‖ := by simpa [w,B.base] using B.length h' p 0 zero_le_one
  change ‖p‖ + dist y w = dist z y at hq
  rw [dist_comm z y] at hq
  have hd : dist w x = ‖v‖ + ‖p‖ := by
    refine le_antisymm (by linarith [dist_triangle w z x]) ?_
    linarith [dist_triangle y w x,dist_comm y x]
  obtain ⟨u,hu,hu'⟩ := A.extend_join h' B hpos hp rfl rfl hd
  have hut : u ∈ T := by
    change ‖u‖ + dist y (Φ (A.F u)) = dist x y
    rw [hu,hu',add_assoc,hq,hv]
  have := show ‖u‖ ≤ ‖v‖ from hm hut
  linarith

end StationaryEnds.Completeness
