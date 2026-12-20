module

public import StationaryEnds.Completeness.RadialComparison
public import StationaryEnds.Completeness.CompactRadius

/-!
# The length space obtained by collapsing the compact core

The projection is continuous and proper and has a continuous inverse
off the collapsed point. The resulting metric space has intermediate
points with arbitrarily small prescribed excess.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


@[ext]
structure Point (G : Riemannian A) (D : Core A) where
  val : X
  selected : val ∉ D.carrier ∨ val = D.center

variable {D : Core A}

def base (G : Riemannian A) (D : Core A) : Point G D := ⟨D.center,Or.inr rfl⟩

def project (G : Riemannian A) (D : Core A) (x : X) : Point G D :=
  open scoped Classical in if h : x ∈ D.carrier then base G D else ⟨x,Or.inl h⟩

lemma project_core (G : Riemannian A) (h : x ∈ D.carrier) :
    project G D x = base G D := by simp [project,h]

lemma project_outside (G : Riemannian A) (h : x ∉ D.carrier) :
    (project G D x).val = x := by simp [project,h]

lemma outside_iff (p : Point G D) : p.val ∉ D.carrier ↔ p ≠ base G D := by
  constructor
  · rintro h rfl
    exact h D.contains
  intro hp
  exact p.selected.resolve_right fun h => hp (Point.ext h)

@[simp] lemma project_val (p : Point G D) : project G D p.val = p := by
  by_cases h : p = base G D
  · subst p
    exact project_core G D.contains
  exact Point.ext (project_outside G ((outside_iff p).mpr h))

lemma project_surjective (G : Riemannian A) (D : Core A) : Function.Surjective (project G D) :=
  fun p => ⟨p.val,project_val p⟩

variable [T2Space X] [PreconnectedSpace X]

instance : MetricSpace (Point G D) where
  dist p q := G.distance D p.val q.val
  dist_self p := G.distance_self _ _
  dist_comm p q := G.distance_comm _ _ _
  dist_triangle p q r := G.triangle _ _ _ _
  eq_of_dist_eq_zero := by
    intro p q h
    change G.distance D p.val q.val = 0 at h
    rcases p.selected with hx|hx
    · exact Point.ext (G.separates hx h)
    rcases q.selected with hy|hy
    · rw [G.distance_comm] at h
      exact (Point.ext (G.separates hy h)).symm
    exact Point.ext (hx.trans hy.symm)

lemma dist_val (p q : Point G D) : dist p q = G.distance D p.val q.val := rfl

omit [T2Space X] in
lemma project_distance (G : Riemannian A) (D : Core A) (x : X) :
    G.distance D (project G D x).val x = 0 := by
  by_cases hx : x ∈ D.carrier
  · rw [project_core G hx]
    exact G.core_distance D.contains hx
  rw [project_outside G hx,G.distance_self]

lemma dist_project (G : Riemannian A) (D : Core A) (x y : X) :
    dist (project G D x) (project G D y) = G.distance D x y := by
  rw [dist_val,Riemannian.congr_right (project_distance G D y),G.distance_comm,
    Riemannian.congr_right (project_distance G D x),G.distance_comm]

lemma continuous_project (G : Riemannian A) (D : Core A) : Continuous (project G D) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [distance_small G D x hε] with y hy
  rwa [dist_comm,dist_project]

lemma continuous_val {p : Point G D} (h : p ≠ base G D) : ContinuousAt Point.val p := by
  intro N hN
  obtain ⟨r,hr,h⟩ := G.detects ((outside_iff p).mpr h) hN
  change Point.val ⁻¹' N ∈ 𝓝 p
  filter_upwards [ball_mem_nhds p hr] with q hq
  exact h q.val (show dist p q < r from by rw [dist_comm]; exact mem_ball.mp hq)

lemma intermediate (G : Riemannian A) (D : Core A) : IntermediatePoints (Point G D) := by
  intro p q r hr d hd
  let f := fun x : X => G.distance D x p.val
  have hk (x : X) (hx : x ∈ D.carrier) (y : X) (hy : y ∈ D.carrier) : f x = f y := by
    unfold f
    rw [G.distance_comm,G.distance_comm D y]
    exact Riemannian.congr_right (G.core_distance hx hy) _
  have hr' : r ∈ uIcc (f p.val) (f q.val) := by
    unfold f
    rw [G.distance_self,G.distance_comm,uIcc_of_le (G.nonneg _ _ _)]
    exact hr
  obtain ⟨l,hl,hd'⟩ := Riemannian.approximate (show G.distance D p.val q.val < d from hd)
  obtain ⟨z,a,b,ha,hb,he,hs⟩ := hl.crossing hk (continuous_distance G D p.val) hr'
  have h₁ : dist (project G D z) p = r := by
    rw [← project_val p,dist_project]
    exact he
  have h₂ : dist q (project G D z) ≤ b := by
    rw [← project_val q,dist_comm,dist_project]
    exact Riemannian.distance_le hb
  refine ⟨_,h₁,lt_of_le_of_lt (add_le_add ?_ h₂) (hs.trans_lt hd')⟩
  rw [← he]
  exact Riemannian.distance_le ha.rev

variable [LocallyCompactSpace X]

lemma compact_base (G : Riemannian A) (D : Core A) :
    ∃ K : Set X, IsCompact K ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, G.distance D D.center x < r → x ∈ K := by
  obtain ⟨K,hK,hs⟩ := exists_compact_superset D.compact
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isCompact D.compact
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hs)
  let S := K ∩ f ⁻¹' {(1/2 : ℝ)}
  have hc : IsCompact S := hK.inter_right (isClosed_singleton.preimage f.continuous)
  have hp (x : X) (hx : x ∉ K) : f x = 1 := h₁ (fun h => hx (interior_subset h))
  have hi : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ G.distance D x D.center := by
    by_cases h : S.Nonempty
    · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn h (continuous_distance G D D.center).continuousOn
      have he : G.distance D z D.center ≠ 0 := by
        intro he
        have hv : f z = 1/2 := hz.2
        have hn : z ∉ D.carrier := by
          intro h
          have : f z = 0 := h₀ h
          linarith
        have hv' : f D.center = 0 := h₀ D.contains
        rw [G.separates hn he] at hv
        linarith
      exact ⟨_,lt_of_le_of_ne (G.nonneg _ _ _) he.symm,hm⟩
    exact ⟨1,zero_lt_one,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  obtain ⟨r,hr,hl⟩ := hi
  refine ⟨K,hK,r,hr,fun x hx => by_contra fun h => ?_⟩
  have ht : (1/2 : ℝ) ∈ uIcc (f D.center) (f x) := by
    rw [show f D.center = 0 from h₀ D.contains,hp x h,uIcc_of_le zero_le_one]
    constructor <;> norm_num
  obtain ⟨l,hh,hh'⟩ := Riemannian.approximate hx
  obtain ⟨z,a,b,ha,hb,hz,he⟩ := hh.crossing
    (fun _ hy _ hz => (h₀ hy).trans (h₀ hz).symm) f.continuous ht
  have hzk : z ∈ K := by
    by_contra hn
    linarith [hp z hn]
  have hm := (hl z ⟨hzk,hz⟩).trans (Riemannian.distance_le ha.rev)
  linarith [hb.nonneg]

lemma compact_preimage_near (p : Point G D) :
    ∃ K : Set X, IsCompact K ∧ ∃ U ∈ 𝓝 p, project G D ⁻¹' U ⊆ K := by
  by_cases hp : p = base G D
  · subst p
    obtain ⟨K,hK,r,hr,h⟩ := compact_base G D
    refine ⟨K,hK,_,ball_mem_nhds _ hr,fun x hx => h x ?_⟩
    change dist (project G D x) (base G D) < r at hx
    rwa [← project_core G D.contains,dist_comm,dist_project] at hx
  obtain ⟨K,hK,hn⟩ := exists_compact_mem_nhds p.val
  obtain ⟨r,hr,h⟩ := G.detects ((outside_iff p).mpr hp) hn
  refine ⟨K,hK,_,ball_mem_nhds _ hr,fun x hx => h x ?_⟩
  change dist (project G D x) p < r at hx
  rwa [← project_val p,dist_comm,dist_project] at hx

instance : WeaklyLocallyCompactSpace (Point G D) where
  exists_compact_mem_nhds p := by
    obtain ⟨K,hK,U,hU,hs⟩ := compact_preimage_near p
    refine ⟨_,hK.image (continuous_project G D),mem_of_superset hU ?_⟩
    intro q hq
    exact ⟨q.val,hs (show project G D q.val ∈ U by rwa [project_val]),project_val q⟩

lemma compact_preimage {K : Set (Point G D)} (hK : IsCompact K) :
    IsCompact (project G D ⁻¹' K) := by
  choose L hl U hu hs using (fun p : Point G D => compact_preimage_near p)
  obtain ⟨t,_,ht⟩ := hK.elim_nhds_subcover U (fun p _ => hu p)
  refine (t.isCompact_biUnion fun p _ => hl p).of_isClosed_subset
    (hK.isClosed.preimage (continuous_project G D)) ?_
  intro x hx
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨p,hp,hs p hx'⟩

lemma project_cocompact (G : Riemannian A) (D : Core A) :
    Tendsto (project G D) (cocompact X) (cocompact (Point G D)) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  exact (compact_preimage hK).compl_mem_cocompact

lemma complete_of_proper (D : Core A) [ProperSpace (Point G D)] : Complete G := by
  intro b hb q _ _ ht
  have hw := (project_cocompact G D).comp ht
  by_contra he
  have hc := isCompact_closedBall (project G D (q b)) (curveLength G q b).toReal
  obtain ⟨t,h₁,h₂⟩ := (eventually_mem_set.mpr (Ioc_mem_nhdsGT hb) |>.and
    (hw.eventually (eventually_mem_set.mpr hc.compl_mem_cocompact))).exists
  have hh := (distance_le_intrinsic G D (q t) (q b)).trans (length_dominates h₁)
  apply h₂
  rw [Function.comp_apply,mem_closedBall,dist_project]
  exact (ENNReal.ofReal_le_iff_le_toReal he).mp hh

end StationaryEnds.Completeness.Full
