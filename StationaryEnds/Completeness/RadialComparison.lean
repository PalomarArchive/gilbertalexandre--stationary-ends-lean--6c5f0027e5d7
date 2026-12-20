module

public import StationaryEnds.Completeness.ChartModel

/-!
# Radial comparison on a chart

Truncate the radial distance of a complete Euclidean extension strictly
inside a coordinate patch. It then extends as a constant across the edge
of the patch and the entire compact core. Along every chart arc its
increment is bounded by the true length, including when the arc changes
coordinates or passes the truncation level.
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


open Completion.Geometry

variable {g : E3 → Bil3} {C : MetricConnection g} {D : Core A}
  {p v w : E3} {U K : Set E3} {r : ℝ}

namespace Riemannian

def cutoff (A : Atlas I X) (i : I) (C : MetricConnection g) (v : E3) (r : ℝ) (x : X) :=
  open scoped Classical in
  if x ∈ (A.patch i).target then min (modelDist C ((A.patch i).symm x) v) r else r

lemma cutoff_eq (C : MetricConnection g) (v : E3) (r : ℝ) (hw : w ∈ (A.patch i).source) :
    cutoff A i C v r (A.patch i w) = min (modelDist C w v) r := by
  simp [cutoff,(A.patch i).map_source hw,(A.patch i).left_inv hw]

lemma cutoff_outside (h : ∀ w, modelDist C w v < r → w ∈ K)
    (hx : x ∉ A.patch i '' K) : cutoff A i C v r x = r := by
  unfold cutoff
  split
  · rename_i hi
    refine min_eq_right (le_of_not_gt fun h' => hx ?_)
    exact ⟨_,h _ h',(A.patch i).right_inv hi⟩
  rfl

lemma abs_cutoff (C : MetricConnection g) (v : E3) (r : ℝ)
    (hx : x ∈ (A.patch i).target) (hy : y ∈ (A.patch i).target) :
    |cutoff A i C v r x - cutoff A i C v r y| ≤
      modelDist C ((A.patch i).symm x) ((A.patch i).symm y) := by
  simp only [cutoff,hx,hy,ite_true]
  refine le_trans ?_ (abs_dist_sub_le (chart C ((A.patch i).symm x))
    (chart C ((A.patch i).symm y)) (chart C v))
  have ha (s t : ℝ) : |min s r - min t r| ≤ |s-t| := by
    have hb (s t : ℝ) : min s r - min t r ≤ |s-t| := by
      rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left s r).trans (sub_le_iff_le_add.mp (le_abs_self _)))
        ((min_le_right s r).trans (le_add_of_nonneg_left (abs_nonneg _)))
    exact abs_sub_le_iff.mpr ⟨hb _ _,by rw [abs_sub_comm]; exact hb _ _⟩
  exact ha _ _

lemma model_increment (C : MetricConnection g) (hU : U ⊆ (A.patch i).source)
    (he : EqOn g (G.form i) U) (h : Arc A j a b q u)
    (hm : MapsTo (A.patch j ∘ q) (Icc a b) (A.patch i '' U)) :
    modelDist C ((A.patch i).symm (A.patch j (q a))) ((A.patch i).symm (A.patch j (q b))) ≤
      G.length j a b q u := by
  have hm' : MapsTo (A.patch j ∘ q) (Icc a b) (A.patch i).target :=
    fun _ ht => (A.patch i).image_source_eq_target ▸ (image_mono hU (hm ht))
  have hp : MapsTo (A.change j i ∘ q) (Icc a b) U := by
    intro t ht
    obtain ⟨w,hw,hw'⟩ := hm ht
    change (A.patch i).symm ((A.patch j ∘ q) t) ∈ U
    rwa [← hw',(A.patch i).left_inv (hU hw)]
  rw [G.length_change h hm',modelDist_comm]
  refine ((physical C).segment_length h.ordered (h.change hm').regular).trans_eq ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.ordered]
  intro t ht
  simp only [speed,he (hp ht)]

lemma cutoff_bound [T2Space X] [PreconnectedSpace X] (G : Riemannian A)
    (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U) (hV : U ⊆ (A.patch i).source)
    (he : EqOn g (G.form i) U) (hk : ∀ x ∈ K, A.patch i x ∉ D.carrier)
    (h : ∀ w, modelDist C w v < r → w ∈ K) (x y : X) :
    |cutoff A i C v r x - cutoff A i C v r y| ≤ G.distance D x y := by
  have hi : A.patch i '' U ⊆ (A.patch i).target := by
    rintro _ ⟨w,hw,rfl⟩
    exact (A.patch i).map_source (hV hw)
  have ho (x : X) (hx : x ∈ D.carrier) : cutoff A i C v r x = r := by
    apply cutoff_outside h
    rintro ⟨w,hw,rfl⟩
    exact hk w hw hx
  refine le_distance fun _ hr => hr.absolute (fun x hx y hy => (ho x hx).trans (ho y hy).symm) ?_
  intro z
  by_cases hz : z ∈ A.patch i '' K
  · have hv := (A.patch i).isOpen_image_of_subset_source hU hV
    refine ⟨_,hv.mem_nhds (image_mono hs hz),?_⟩
    intro j a b q u ha hm
    exact (abs_cutoff C v r (hi (hm (left_mem_Icc.mpr ha.ordered)))
      (hi (hm (right_mem_Icc.mpr ha.ordered)))).trans (model_increment C hV he ha hm)
  have hc := hK.image_of_continuousOn ((A.patch i).continuousOn.mono (hs.trans hV))
  refine ⟨_,hc.isClosed.isOpen_compl.mem_nhds hz,?_⟩
  intro j a b q u ha hm
  rw [cutoff_outside (x := A.patch j (q a)) h (hm (left_mem_Icc.mpr ha.ordered)),
    cutoff_outside (x := A.patch j (q b)) h (hm (right_mem_Icc.mpr ha.ordered)),sub_self,abs_zero]
  exact G.length_nonneg ha.ordered

lemma comparison_region [T2Space X] (hp : p ∈ (A.patch i).source)
    (he : g =ᶠ[𝓝 p] G.form i) (hx : A.patch i p ∉ D.carrier) {N : Set X}
    (hn : N ∈ 𝓝 (A.patch i p)) :
    ∃ U K : Set E3, IsOpen U ∧ IsCompact K ∧ K ∈ 𝓝 p ∧ K ⊆ U ∧
      U ⊆ (A.patch i).source ∧ EqOn g (G.form i) U ∧
      (∀ v ∈ K, A.patch i v ∉ D.carrier) ∧ A.patch i '' K ⊆ N := by
  have hs : {v | v ∈ (A.patch i).source ∧ g v = G.form i v ∧
      A.patch i v ∉ D.carrier ∧ A.patch i v ∈ N} ∈ 𝓝 p := by
    exact inter_mem ((A.patch i).open_source.mem_nhds hp)
      (inter_mem he (inter_mem ((A.patch i).continuousAt hp
        (D.compact.isClosed.isOpen_compl.mem_nhds hx)) ((A.patch i).continuousAt hp hn)))
  obtain ⟨U,hU,ho,h⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr h)
  refine ⟨U,K,ho,hK,mem_interior_iff_mem_nhds.mp (h₁ rfl),h₂,
    fun _ hv => (hU hv).1,fun _ hv => (hU hv).2.1,fun _ hv => (hU (h₂ hv)).2.2.1,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (hU (h₂ hv)).2.2.2

variable [T2Space X] [PreconnectedSpace X]

lemma detects (G : Riemannian A) (hx : x ∉ D.carrier) {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, G.distance D x y < r → y ∈ N := by
  obtain ⟨i,hi⟩ := A.cover x (D.outside hx)
  let e := A.patch i
  let p := e.symm x
  have hp := e.map_target hi
  have hx' : e p = x := e.right_inv hi
  obtain ⟨g,C,_,he⟩ := G.model hp
  obtain ⟨U,K,hU,hK,hn',hs,hV,he',hk,hN⟩ := comparison_region hp he
    (D := D) (by rw [hx']; exact hx) (N := N) (by rwa [hx'])
  obtain ⟨r,hr,h⟩ := model_ball C hn'
  refine ⟨r,hr,fun y hy => by_contra fun h' => ?_⟩
  have hh := G.cutoff_bound hK hU hs hV he' hk h (A.patch i p) y
  rw [cutoff_eq C p r hp,cutoff_outside h (fun hy => h' (hN hy)),hx'] at hh
  rw [show modelDist C (e.symm x) p = 0 from dist_self _,min_eq_left hr.le,
    zero_sub,abs_neg,abs_of_pos hr] at hh
  exact hy.not_ge hh

lemma separates (G : Riemannian A) (hx : x ∉ D.carrier) (h : G.distance D x y = 0) : x = y := by
  by_contra he
  obtain ⟨r,hr,hs⟩ := G.detects hx (isClosed_singleton.isOpen_compl.mem_nhds
    (show x ∈ ({y} : Set X)ᶜ from he))
  exact hs y (h.trans_lt hr) rfl

lemma local_model (C : MetricConnection g) (hp : p ∈ (A.patch i).source)
    (he : g =ᶠ[𝓝 p] G.form i) (hx : A.patch i p ∉ D.carrier) :
    ∃ V ∈ 𝓝 p, ∀ v ∈ V, ∀ w ∈ V, G.distance D (A.patch i v) (A.patch i w) = modelDist C v w ∧
      intrinsic G (A.patch i v) (A.patch i w) = ENNReal.ofReal (modelDist C v w) := by
  obtain ⟨U,K,hU,hK,hn,hs,hV,he',hk,_⟩ := comparison_region hp he hx univ_mem
  obtain ⟨r,hr,h⟩ := model_ball C hn
  have hl : modelDist C p p < r/4 := by simp [modelDist]; positivity
  refine ⟨_,(modelDist_left C p).continuousAt.eventually (gt_mem_nhds hl),?_⟩
  intro v hv w hw
  change modelDist C v p < r / 4 at hv
  change modelDist C w p < r / 4 at hw
  have hb (z : E3) (hz : modelDist C z v < r/2) : z ∈ K :=
    h _ ((dist_triangle (chart C z) (chart C v) (chart C p)).trans_lt
      (show modelDist C z v + modelDist C v p < r by linarith))
  have h₀ : modelDist C v w < r/2 := by
    rw [modelDist_comm C w p] at hw
    exact (dist_triangle (chart C v) (chart C p) (chart C w)).trans_lt
      (show modelDist C v p + modelDist C p w < r/2 by linarith)
  have h₁ := G.cutoff_bound hK hU hs hV he' hk hb (A.patch i v) (A.patch i w)
  have hv' := hV (hs (h _ (show modelDist C v p < r by linarith)))
  have hw' := hV (hs (h _ (show modelDist C w p < r by linarith)))
  rw [cutoff_eq C v _ hv',cutoff_eq C v _ hw',modelDist_comm C w v,
    show modelDist C v v = 0 from dist_self _,min_eq_left (half_pos hr).le,
    min_eq_left h₀.le,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ modelDist C v w from dist_nonneg)] at h₁
  have h₂ := distance_le_intrinsic G D (A.patch i v) (A.patch i w)
  have h₃ := model_compare (G := G) (i := i)
    (fun z hz => ⟨hV (hs (hb _ hz)),he' (hs (hb _ hz))⟩) h₀
  exact ⟨le_antisymm ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (h₂.trans h₃)) h₁,
    h₃.antisymm ((ENNReal.ofReal_le_ofReal h₁).trans h₂)⟩

end Riemannian

end StationaryEnds.Completeness.Full
