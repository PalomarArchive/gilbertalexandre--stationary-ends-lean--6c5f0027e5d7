module

public import StationaryEnds.RiemannianAppendix.IntrinsicDistance

/-!
# Radius of compactness in a locally compact length space

When some closed ball fails to be compact, the supremal radius of
compact closed balls is finite and positive at every point. On each
smaller sphere there is a point where this radius has decreased by
exactly the distance travelled. Otherwise finitely many larger compact
balls centered on that sphere would extend compactness past the supremum.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


variable {X : Type*} [MetricSpace X] {x y : X} {r : ℝ}

def radii (x : X) : Set ℝ := {s : ℝ | IsCompact (closedBall x s)}

def reachRadius (x : X) : ℝ := sSup (radii x)

lemma nested_ball {r s : ℝ} (h : r + dist y x ≤ s) :
    closedBall y r ⊆ closedBall x s := by
  intro z hz
  exact mem_closedBall.mpr ((dist_triangle _ _ _).trans
    ((add_le_add_left (mem_closedBall.mp hz) _).trans h))

lemma smaller_compact {s : ℝ} (h : r + dist y x ≤ s) (hc : IsCompact (closedBall x s)) :
    IsCompact (closedBall y r) :=
  hc.of_isClosed_subset isClosed_closedBall (nested_ball h)

lemma radii_nonempty (x : X) : (radii x).Nonempty :=
  ⟨0,by simp [radii]⟩

variable (hn : ¬ ProperSpace X)

include hn in
lemma radii_bounded (x : X) : BddAbove (radii x) := by
  by_contra h
  apply hn
  constructor
  intro y r
  obtain ⟨s,hs,hlt⟩ := not_bddAbove_iff.mp h (r + dist y x)
  exact smaller_compact hlt.le hs

lemma radius_compact (hr : r < reachRadius x) : IsCompact (closedBall x r) := by
  obtain ⟨s,hs,hlt⟩ := exists_lt_of_lt_csSup (radii_nonempty x) hr
  exact smaller_compact (by simpa using hlt.le : r + dist x x ≤ s) hs

include hn in
lemma radius_le (x y : X) : reachRadius x ≤ reachRadius y + dist y x := by
  apply csSup_le (radii_nonempty x)
  intro s hs
  apply sub_le_iff_le_add.mp
  exact le_csSup (radii_bounded hn y) (show s - dist y x ∈ radii y from
    smaller_compact (sub_add_cancel _ _).le hs)

include hn in
lemma radius_continuous : Continuous (reachRadius : X → ℝ) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor <;> linarith [radius_le hn x y,radius_le hn y x,dist_comm x y]

include hn in
lemma radius_pos [WeaklyLocallyCompactSpace X] (x : X) : 0 < reachRadius x := by
  obtain ⟨r,hr,hc⟩ := Metric.exists_isCompact_closedBall x
  exact hr.trans_le (le_csSup (radii_bounded hn x) hc)

/-- Metric intermediate points along curves of arbitrarily small excess. -/
def IntermediatePoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r ∈ Icc 0 (dist x y), ∀ d : ℝ, dist x y < d →
    ∃ z, dist z x = r ∧ r + dist y z < d

lemma chart_intermediate {g : E3 → RiemannianAppendix.Bil3}
    [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
    (h : RiemannianAppendix.Blowdown.Physical μ Φ g)
    (ha : RiemannianAppendix.Blowdown.LengthApprox Φ g) : IntermediatePoints X :=
  fun _ _ _ hr _ hd => RiemannianAppendix.Blowdown.almost_between h ha hr hd

lemma compact_between (h : IntermediatePoints X) (hc : IsCompact (closedBall x r))
    (hr : r ∈ Icc 0 (dist x y)) :
    ∃ z, dist z x = r ∧ r + dist y z = dist x y := by
  have hs := hc.of_isClosed_subset isClosed_sphere (sphere_subset_closedBall (x := x) (ε := r))
  obtain ⟨z,hz,_⟩ := h x y r hr _ (lt_add_one _)
  obtain ⟨w,hw,hm⟩ := hs.exists_isMinOn ⟨z,hz⟩
    (f := fun a => dist y a) (continuous_const.dist continuous_id).continuousOn
  change dist w x = r at hw
  refine ⟨w,hw,le_antisymm ?_ ?_⟩
  · by_contra! hn
    obtain ⟨v,hv,hlt⟩ := h x y r hr _ hn
    exact (not_lt.mpr (add_le_add_right (show dist y w ≤ dist y v from hm hv) r)) hlt
  rw [← hw,dist_comm w x,dist_comm y w]
  exact dist_triangle _ _ _

lemma chart_local (Φ : E3 ≃ₜ X) : WeaklyLocallyCompactSpace X := by
  constructor
  intro y
  let B := closedBall (Φ.symm y) 1
  refine ⟨Φ '' B,(isCompact_closedBall _ _).image Φ.continuous, ?_⟩
  have hh : B ∈ 𝓝 (Φ.symm y) := closedBall_mem_nhds _ one_pos
  simpa using Φ.isOpenMap.image_mem_nhds hh

include hn in
lemma radius_target (h : IntermediatePoints X) (hr : 0 ≤ r) (ht : r < reachRadius x) :
    ∃ z, dist z x = r ∧ reachRadius z = reachRadius x - r := by
  have hc := radius_compact ht
  have hs := hc.of_isClosed_subset isClosed_sphere (sphere_subset_closedBall (x := x) (ε := r))
  have hne : (sphere x r).Nonempty := by
    by_contra hn'
    have he : closedBall x r = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_contra hy
      have hd : r < dist x y := by
        rw [dist_comm]
        exact lt_of_not_ge hy
      obtain ⟨z,hz,_⟩ := compact_between h hc ⟨hr,hd.le⟩
      exact hn' ⟨z,hz⟩
    rw [he] at hc
    exact hn ⟨fun _ _ => hc.of_isClosed_subset isClosed_closedBall (subset_univ _)⟩
  obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hne (radius_continuous hn).continuousOn
  change dist z x = r at hz
  have he := radius_le hn x z
  refine ⟨z,hz,le_antisymm ?_ (by linarith)⟩
  by_contra! hlt
  let ε := (reachRadius z - (reachRadius x - r)) / 3
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨U,hu,hf,hcover⟩ := hs.finite_cover_balls hp
  let R := reachRadius x - r + 2*ε
  have hK : IsCompact (⋃ y ∈ U, closedBall y R) := by
    refine hf.isCompact_biUnion fun y hy => radius_compact ?_
    have hzy : reachRadius z ≤ reachRadius y := hm (hu hy)
    unfold R ε
    linarith
  have hd : IsCompact (closedBall x (reachRadius x + ε)) := by
    refine (hc.union hK).of_isClosed_subset isClosed_closedBall ?_
    intro y hy
    by_cases hxy : dist y x ≤ r
    · exact Or.inl hxy
    right
    have hd : r < dist x y := by rw [dist_comm]; exact lt_of_not_ge hxy
    obtain ⟨w,hw,hw'⟩ := compact_between h hc ⟨hr,hd.le⟩
    obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp (hcover (show w ∈ sphere x r from hw))
    refine mem_iUnion₂.mpr ⟨v,hv,mem_closedBall.mpr ?_⟩
    unfold R
    linarith [mem_ball.mp hv',mem_closedBall.mp hy,dist_comm x y,dist_triangle y w v]
  exact (not_lt_of_ge (le_csSup (radii_bounded hn x) hd)) (lt_add_of_pos_right _ hp)

include hn in
lemma radius_escape [WeaklyLocallyCompactSpace X] {α : Type*} {l : Filter α}
    {f : α → X} (hf : Tendsto (fun t => reachRadius (f t)) l (𝓝 0)) :
    Tendsto f l (cocompact X) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  rcases K.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨x,_,hm⟩ := hK.exists_isMinOn hne (radius_continuous hn).continuousOn
  filter_upwards [hf.eventually (gt_mem_nhds (radius_pos hn x))] with t ht
  exact fun h => not_lt_of_ge (hm h) ht

end StationaryEnds.Completeness
