module

public import StationaryEnds.RiemannianAppendix.FlatAtlasGerm

/-!
# The development covering over the Euclidean annulus

Compactness of every closed slab gives a common target radius for
the charts meeting it. Over a ball with much smaller radius every
germ extends to a branch on the whole ball. Uniqueness on that ball
then separates the sheets of the covering.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric
open Point

variable {Z : Type} [MetricSpace Z] {s : Z → ℝ} (A : FlatAtlas s)
  {f g : E3 → Z} {x : E3} {U : Set E3}

theorem uniform_radius [CompactSpace Z] (hs : Continuous s) (hx : x ∈ model) :
    ∃ r > (0:ℝ), ball x r ⊆ model ∧ ∀ w, dist (s w) ‖x‖ < r →
      ∃ z, s z ∈ band ∧ w ∈ (A.chart z).source ∧
        ball (A.chart z w) (2*r) ⊆ (A.chart z).target := by
  obtain ⟨a,ha,ha'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (band_open.mem_nhds (show ‖x‖ ∈ band from hx))
  let W := s ⁻¹' closedBall ‖x‖ a
  have hc : IsCompact W := (isClosed_closedBall.preimage hs).isCompact
  have hh (z : W) := A.center z (ha' z.property)
  choose d hd hball using fun z : W => Metric.mem_nhds_iff.mp
    ((A.chart z).open_target.mem_nhds ((A.chart z).map_source (hh z)))
  let V (z : W) := (A.chart z).source ∩
    A.chart z ⁻¹' ball (A.chart z z) (d z / 2)
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover V
    (fun z => (A.chart z).isOpen_inter_preimage isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hh _,mem_ball_self (half_pos (hd _))⟩)
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ I, r < d i / 4 :=
    (eventually_all_finset I).mpr fun i _ => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by have := hd i; positivity))
  obtain ⟨r,hr,hr',ht'⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)).and ht)).exists
  change 0 < r at hr
  refine ⟨r,hr,?_,fun w hw => ?_⟩
  · intro y hy
    apply ha'
    rw [mem_closedBall,Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).ge.trans
      ((mem_ball.mp hy).le.trans hr'.le))
  obtain ⟨z,hz,hsrc,hb⟩ := mem_iUnion₂.mp (hI (show w ∈ W from
    mem_closedBall.mpr (hw.le.trans hr'.le)))
  refine ⟨z,ha' z.property,hsrc,fun v hv => hball z ?_⟩
  rw [mem_ball]
  have hb' : dist (A.chart z w) (A.chart z z) < d z / 2 := hb
  linarith [mem_ball.mp hv,dist_triangle v (A.chart z w) (A.chart z z),ht' z hz]

theorem extension [CompactSpace Z] (hs : Continuous s) (hx : x ∈ model) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ IsPreconnected U ∧ ∀ a : Point A, a.base ∈ U →
      ∃ f ∈ a.family, ∀ y ∈ U, A.Develops f y := by
  obtain ⟨r,hr,hU,hh⟩ := A.uniform_radius hs hx
  refine ⟨ball x r,ball_mem_nhds _ hr,isOpen_ball,(convex_ball _ _).isPreconnected,?_⟩
  intro a ha
  obtain ⟨f,hf⟩ := a.representative
  have hd := a.develops hf
  obtain ⟨z,hz,hsrc,hb⟩ := hh (f a.base) (by
    rw [hd.radius,Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_lt ((dist_eq_norm _ _).symm.trans_lt (mem_ball.mp ha)))
  obtain ⟨Q,hQ,hq⟩ := hd.recenter hz hsrc
  let b := fun y => (A.chart z).symm (Q y)
  have hq' := hq.self_of_nhds
  have he : A.chart z (f a.base) = Q a.base := by rw [hq'.1,(A.chart z).right_inv hq'.2]
  have hm (y) (hy : y ∈ ball x r) : Q y ∈ (A.chart z).target := by
    apply hb
    rw [mem_ball,he,Q.isometry.dist_eq]
    linarith [mem_ball.mp hy,mem_ball.mp ha,dist_triangle_right y a.base x]
  refine ⟨b,?_,fun y hy => ⟨hU hy,z,hz,Q,hQ,?_⟩⟩
  · rw [a.family_eq hf]
    exact hq.mono (fun _ h => h.1)
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun t ht => ⟨rfl,hm t ht⟩

theorem covering [CompactSpace Z] (hs : Continuous s) :
    IsCoveringMapOn (Point.base (A := A)) model := by
  intro x hx
  obtain ⟨V,hV,hVo,hVc,he⟩ := A.extension hs hx
  have hxV := mem_of_mem_nhds hV
  let I := {a : Point A // a.base = x}
  by_cases hI : Nonempty I
  · let _ : Nonempty (E3 → Point A) := ⟨fun _ => (Classical.choice hI).val⟩
    let _ : TopologicalSpace I := ⊥
    let _ : DiscreteTopology I := ⟨rfl⟩
    choose B hB hb using fun i : I => he i.val (i.property.symm ▸ hxV)
    let U := fun i => graph A (B i) V
    have hd : Pairwise (Function.onFun Disjoint U) := by
      intro i j hij
      apply disjoint_left.mpr
      intro a ha ha'
      have hj := continue_on hVc (hb i) (hb j) ha.1 (a.agree ha.2 ha'.2) hxV
      apply hij
      apply Subtype.ext
      apply i.val.same (hB i) _ (i.property.trans j.property.symm)
      rw [j.val.family_eq (hB j),j.property]
      exact hj.symm
    have hU : (Point.base (A := A)) ⁻¹' V ⊆ ⋃ i, U i := by
      intro a ha
      obtain ⟨f,hf,hf'⟩ := he a ha
      let i : I := ⟨of (hf' x hxV),rfl⟩
      have h₁ : f =ᶠ[𝓝 x] B i := hB i
      have h₂ := continue_on hVc hf' (hb i) hxV h₁ (show a.base ∈ V from ha)
      refine mem_iUnion.mpr ⟨i,ha,?_⟩
      rw [a.family_eq hf]
      exact h₂
    let t := hVo.trivializationDiscrete (f := Point.base (A := A)) U V
      (fun i _ h => base_graph_open hVo (hb i) h) (fun i => graph_inj A (B i) V)
      (fun i => graph_onto (hb i)) hd hU
    exact (IsEvenlyCovered.of_trivialization (t := t) hxV).to_isEvenlyCovered_preimage
  have hbad : (Point.base (A := A)) ⁻¹' V = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨f,_,hf⟩ := he a ha
    exact hI ⟨⟨of (hf x hxV),rfl⟩⟩
  exact (IsEvenlyCovered.of_preimage_eq_empty Empty hV hbad).to_isEvenlyCovered_preimage

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
