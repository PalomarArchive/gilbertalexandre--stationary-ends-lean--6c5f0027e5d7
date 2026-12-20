module

public import StationaryEnds.Completeness.TravelProjection

/-!
# Trapping a geodesic near a spatial cluster point

In a compact spatial coordinate neighborhood the two first integrals
bound every component of velocity. Clipping a coordinate radius below
its minimum on the frontier gives a globally defined scalar with this
same Lipschitz bound along the trajectory. A cluster point is therefore
a limit even when it belongs to the boundary.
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


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

variable {K : Set X} {M : Model S x} {δ : ℝ}

lemma Geodesic.model_bounds (h : Geodesic S c b) (hp : Conserved S c b p)
    (M : Model S x) (hk : IsCompact K) (hs : K ⊆ M.region) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ioo (0:ℝ) b, (c t).2 ∈ K →
      ‖M.coord (c t).2‖ ≤ R ∧ ‖deriv (M.path c) t‖ ≤ R := by
  have hK := hk.image_of_continuousOn (M.continuous.mono hs)
  let B := fun w => Real.sqrt (p.2^2 + p.1 * M.lapse w)
  have hc : Continuous B :=
    (continuous_const.add (continuous_const.mul M.field.norm.continuous)).sqrt
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨R,hR,hr⟩ := M.field.compact_bounds hK |p.2| L
  refine ⟨R,hR,fun t ht hm => ?_⟩
  let z := state (M.path c) t
  have hz : z.1.2 ∈ M.coord '' K := mem_image_of_mem _ hm
  have he := ((h _ ht).hasConstants_iff M (hs hm)).mp (hp t ht)
  have he' : Spacetime.energy M.metric z = p.1 := congrArg Prod.fst he
  have hm' : momentum M.metric z = p.2 := congrArg Prod.snd he
  have ho : orbitSpeed M.g z = B z.1.2 := by
    change Real.sqrt (M.g z.1.2 z.2.2 z.2.2) = _
    unfold B
    rw [spatial_speed (A := M.form) M.field.lapse,← he',← hm']
    rfl
  exact hr z hz (ho.le.trans ((le_abs_self _).trans (hL _ hz))) (congrArg abs hm').le

open Classical in
def clip (M : Model S x) (K : Set X) (δ : ℝ) (y : X) :=
  if y ∈ K then min δ (dist (M.coord y) (M.coord x)) else δ

lemma clip_in (hy : y ∈ K) :
    clip M K δ y = min δ (dist (M.coord y) (M.coord x)) := by simp [clip,hy]

lemma clip_out (hy : y ∉ K) :
    clip M K δ y = δ := by simp [clip,hy]

lemma radius_frontier (M : Model S x) (hk : IsCompact K) (hs : K ⊆ M.region)
    (hx : x ∈ interior K) : ∃ δ > 0, ∀ y ∈ K, y ∉ interior K →
      δ < dist (M.coord y) (M.coord x) := by
  have hh := (hk.diff isOpen_interior).image_of_continuousOn (M.continuous.mono
    ((show K \ interior K ⊆ K from sdiff_subset).trans hs))
  have hn : M.coord x ∉ M.coord '' (K \ interior K) := by
    rintro ⟨y,⟨hy,hy'⟩,he⟩
    exact hy' ((M.inj (hs hy) M.contains he).symm ▸ hx)
  obtain ⟨r,hr,hs'⟩ := Metric.mem_nhds_iff.mp (hh.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨r/2,by linarith,fun y hy hz => ?_⟩
  have : r ≤ dist (M.coord y) (M.coord x) := by
    exact not_lt.mp (fun h' => hs' h' ⟨y,⟨hy,hz⟩,rfl⟩)
  linarith

lemma clip_single (h : y ∈ K) (h' : z ∈ K) :
    dist (clip M K δ y) (clip M K δ z) ≤ dist (M.coord y) (M.coord z) := by
  rw [Real.dist_eq,clip_in h,clip_in h']
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (abs_dist_sub_le _ _ _))
  simp

variable [T2Space X]

lemma clip_off (hk : IsCompact K) (hs : K ⊆ M.region)
    (hδ : ∀ y ∈ K, y ∉ interior K → δ < dist (M.coord y) (M.coord x)) (hy : y ∉ interior K) :
    ∀ᶠ z in 𝓝 y, clip M K δ z = δ := by
  by_cases h : y ∈ K
  · have hc := M.continuous.continuousAt (M.open_region.mem_nhds (hs h))
    filter_upwards [(hc.dist (continuousAt_const (y := M.coord x))).eventually
      (lt_mem_nhds (hδ y h hy))] with z hz
    by_cases hz' : z ∈ K
    · exact (clip_in hz').trans (min_eq_left (le_of_lt hz))
    exact clip_out hz'
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with z hz
  exact clip_out hz

lemma Geodesic.clipped_bound (h : Geodesic S c b)
    (hk : IsCompact K) (hs : K ⊆ M.region)
    (hδ : ∀ y ∈ K, y ∉ interior K → δ < dist (M.coord y) (M.coord x))
    {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ t ∈ Ioo (0:ℝ) b, (c t).2 ∈ K → ‖deriv (M.path c) t‖ ≤ R)
    (hs' : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t) :
    dist (clip M K δ (c s).2) (clip M K δ (c t).2) ≤ R * (t-s) := by
  refine segment_bound (f := fun r => clip M K δ (c r).2) ?_ hs' ht hst
  intro r h₀
  have hc := (h _ h₀).continuous.snd
  by_cases hi : (c r).2 ∈ interior K
  · refine ⟨{u | (c u).2 ∈ K},hc (mem_interior_iff_mem_nhds.mp hi),?_⟩
    intro u v hu hv huv hm
    have hd (w : ℝ) (hw : w ∈ Icc u v) :=
      ((h _ (segment_Ioo hu hv hw)).model M (hs (hm hw))).tangent
    have hle := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun _ hw => (hd _ hw).hasDerivWithinAt)
      (C := R) (fun w hw => hr _ (segment_Ioo hu hv (Ico_subset_Icc_self hw))
        (hm (Ico_subset_Icc_self hw))) v (right_mem_Icc.mpr huv)
    rw [← dist_eq_norm,dist_comm,Prod.dist_eq] at hle
    exact (clip_single (M := M) (δ := δ) (K := K) (y := (c u).2) (z := (c v).2)
      (hm (left_mem_Icc.mpr huv)) (hm (right_mem_Icc.mpr huv))).trans
      ((le_max_right _ _).trans hle)
  refine ⟨{u | clip M K δ (c u).2 = δ},hc.eventually (clip_off hk hs hδ hi),?_⟩
  intro u v _ _ huv hm
  have hu : clip M K δ (c u).2 = δ := hm (left_mem_Icc.mpr huv)
  have hv : clip M K δ (c v).2 = δ := hm (right_mem_Icc.mpr huv)
  rw [hu,hv,dist_self]
  exact mul_nonneg hR (sub_nonneg.mpr huv)

variable [LocallyCompactSpace X]

lemma Geodesic.spatial_limit (h : Geodesic S c b) (hp : Conserved S c b p)
    (M : Model S x) (hb : 0 < b) (hx : MapClusterPt x (𝓝[>] (0:ℝ)) (fun r => (c r).2)) :
    Tendsto (fun r => (c r).2) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  refine tendsto_def.mpr fun V hV => ?_
  obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp hV
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_subset (M.open_region.inter ho) ⟨M.contains,hw⟩
  have hs' : K ⊆ M.region := fun _ h' => (hs h').1
  obtain ⟨δ,hδ,hd⟩ := radius_frontier M hK hs' hi
  obtain ⟨R,hR,hr⟩ := h.model_bounds hp M hK hs'
  have he : ∀ᶠ y in 𝓝 x, clip M K δ y < δ/2 := by
    have hc := M.continuous.continuousAt (M.open_region.mem_nhds M.contains)
    filter_upwards [mem_interior_iff_mem_nhds.mp hi,hc (ball_mem_nhds _ (half_pos hδ))]
      with y hy hy'
    rw [clip_in hy]
    exact lt_of_le_of_lt (min_le_right _ _) hy'
  have he' : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) b ∧ R*r < δ/2 := by
    have hh : ContinuousAt (fun r : ℝ => R*r) 0 := continuousAt_const.mul continuousAt_id
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
      ((hh.eventually (gt_mem_nhds (show R*0 < δ/2 by linarith))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,ht',ht''⟩ := ((hx.frequently he).and_eventually he').exists
  filter_upwards [Ioo_mem_nhdsGT ht'.1] with s hs₀
  have hs₁ : s ∈ Ioo (0:ℝ) b := ⟨hs₀.1,hs₀.2.trans ht'.2⟩
  have hle := h.clipped_bound hK hs' hd hR (fun t ht hm => (hr t ht hm).2) hs₁ ht' hs₀.2.le
  have hm : (c s).2 ∈ K := by
    by_contra hn
    rw [Real.dist_eq,clip_out hn] at hle
    linarith [le_abs_self (δ - clip M K δ (c t).2),mul_nonneg hR hs₀.1.le]
  exact hW (hs hm).2

end StationaryEnds.Completeness.Full
