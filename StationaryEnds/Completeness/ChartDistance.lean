module

public import StationaryEnds.Completeness.ManifoldAtlas

/-!
# Intrinsic distance from chartwise lengths

A route is a finite concatenation of regular arcs in arbitrary charts,
in either orientation. Setting the optional collapsed set to the empty
set gives ordinary length distance. Collapsing a compact neighborhood
of the boundary gives a finite pseudometric on all of a connected space.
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


inductive Route (G : Riemannian A) (K : Set X) : X → X → ℝ → Prop
  | stay (x : X) : Route G K x x 0
  | jump {x y : X} (hx : x ∈ K) (hy : y ∈ K) : Route G K x y 0
  | chart {i : I} {a b : ℝ} {q u : ℝ → E3} (h : Arc A i a b q u) :
      Route G K (A.patch i (q a)) (A.patch i (q b)) (G.length i a b q u)
  | rev {x y : X} {s : ℝ} (h : Route G K x y s) : Route G K y x s
  | join {x y z : X} {s t : ℝ} (h : Route G K x y s) (k : Route G K y z t) :
      Route G K x z (s+t)

namespace Route

variable {K L : Set X}

lemma nonneg (h : Route G K x y s) : 0 ≤ s := by
  induction h with
  | stay | jump => exact le_rfl
  | chart h => exact G.length_nonneg h.ordered
  | rev _ ih => exact ih
  | join _ _ ih ih' => exact add_nonneg ih ih'

lemma enlarge (h : Route G K x y s) (hKL : K ⊆ L) : Route G L x y s := by
  induction h with
  | stay => exact .stay _
  | jump hx hy => exact .jump (hKL hx) (hKL hy)
  | chart h => exact .chart h
  | rev _ ih => exact ih.rev
  | join _ _ ih ih' => exact ih.join ih'

lemma line {v w : E3} {r : ℝ} (hs : ball v r ⊆ (A.patch i).source)
    (hw : w ∈ ball v r) : ∃ t, Route G K (A.patch i v) (A.patch i w) t := by
  let q := fun t : ℝ => v + t • (w-v)
  have hq : Arc A i 0 1 q (fun _ => w-v) := by
    refine ⟨zero_le_one,⟨fun t _ => ?_,continuousOn_const⟩,fun t ht => hs ?_⟩
    · simpa [q] using ((hasDerivAt_id' t).smul_const (w-v)).const_add v
    · have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hw)
      have he : q t = AffineMap.lineMap v w t := by
        rw [AffineMap.lineMap_apply_module']
        exact add_comm _ _
      rw [he]
      exact (convex_ball v r).lineMap_mem (mem_ball_self hr) hw ht
  have hh := Route.chart (G := G) (K := K) hq
  rw [show q 0 = v by simp [q],show q 1 = w by simp [q]] at hh
  exact ⟨_,hh⟩

lemma near (G : Riemannian A) (D : Core A) (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ t, Route G D.carrier x y t := by
  by_cases h : x ∈ A.boundary
  · filter_upwards [mem_interior_iff_mem_nhds.mp (D.neighborhood h)] with y hy
    exact ⟨0,.jump (interior_subset (D.neighborhood h)) hy⟩
  obtain ⟨i,hi⟩ := A.cover x h
  let e := A.patch i
  have hm := e.map_target hi
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hm)
  filter_upwards [e.open_target.mem_nhds hi,e.continuousAt_symm hi (ball_mem_nhds _ hr)] with y hy hw
  have h' := line (G := G) (K := D.carrier) hs hw
  rwa [e.right_inv hi,e.right_inv hy] at h'

lemma exists_between [PreconnectedSpace X] (G : Riemannian A) (D : Core A) (x y : X) :
    ∃ t, Route G D.carrier x y t := by
  let C := {z | ∃ t, Route G D.carrier x z t}
  have hc : IsClopen C := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
      filter_upwards [near G D z] with w hw
      obtain ⟨_,h⟩ := hw
      rintro ⟨_,hh⟩
      exact hz ⟨_,hh.join h.rev⟩
    · refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
      obtain ⟨_,h⟩ := hz
      filter_upwards [near G D z] with w hw
      obtain ⟨_,hh⟩ := hw
      exact ⟨_,h.join hh⟩
  have he := (isClopen_iff.mp hc).resolve_left
    (show C.Nonempty from ⟨x,0,.stay _⟩).ne_empty
  change y ∈ C
  rw [he]
  trivial

end Route

namespace Riemannian

def distance (G : Riemannian A) (D : Core A) (x y : X) : ℝ :=
  sInf {s : ℝ | Route G D.carrier x y s}

variable {D : Core A}

lemma distance_le (h : Route G D.carrier x y s) : G.distance D x y ≤ s :=
  csInf_le (show BddBelow {s | Route G D.carrier x y s} from
    ⟨0,fun _ h => h.nonneg⟩) h

lemma length_upper (D : Core A) (h : Arc A i a b q u) :
    G.distance D (A.patch i (q a)) (A.patch i (q b)) ≤ G.length i a b q u :=
  distance_le (.chart h)

section
variable [PreconnectedSpace X]

lemma le_distance (h : ∀ l, Route G D.carrier x y l → s ≤ l) :
    s ≤ G.distance D x y :=
  le_csInf (Route.exists_between G D x y) h

lemma approximate (h : G.distance D x y < s) :
    ∃ l, Route G D.carrier x y l ∧ l < s :=
  exists_lt_of_csInf_lt (s := {t | Route G D.carrier x y t}) (Route.exists_between G D x y) h

lemma nonneg (G : Riemannian A) (D : Core A) (x y : X) : 0 ≤ G.distance D x y :=
  le_distance fun _ h => h.nonneg

@[simp]
lemma distance_self (G : Riemannian A) (D : Core A) (x : X) : G.distance D x x = 0 :=
  (distance_le (.stay x)).antisymm (G.nonneg _ _ _)

lemma core_distance (G : Riemannian A) (hx : x ∈ D.carrier) (hy : y ∈ D.carrier) :
    G.distance D x y = 0 :=
  (distance_le (.jump hx hy)).antisymm (G.nonneg _ _ _)

lemma distance_comm (G : Riemannian A) (D : Core A) (x y : X) :
    G.distance D x y = G.distance D y x :=
  le_antisymm (le_distance fun _ h => distance_le h.rev)
    (le_distance fun _ h => distance_le h.rev)

lemma triangle (G : Riemannian A) (D : Core A) (x y z : X) :
    G.distance D x z ≤ G.distance D x y + G.distance D y z := by
  refine sub_le_iff_le_add.mp (le_distance fun l hl => ?_)
  rw [sub_le_iff_le_add, add_comm]
  refine sub_le_iff_le_add.mp (le_distance fun k hk => ?_)
  rw [sub_le_iff_le_add,add_comm]
  exact distance_le (hl.join hk)

lemma abs_sub_le (G : Riemannian A) (D : Core A) (x y z : X) :
    |G.distance D x z - G.distance D y z| ≤ G.distance D x y := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (G.triangle _ _ _ _),?_⟩
  rw [G.distance_comm D x y]
  exact sub_le_iff_le_add.mpr (G.triangle _ _ _ _)

lemma congr_right (h : G.distance D y z = 0) (x : X) :
    G.distance D x y = G.distance D x z := by
  rw [G.distance_comm D x y,G.distance_comm D x z]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((G.abs_sub_le D y z x).trans_eq h))

end
end Riemannian

def intrinsic (G : Riemannian A) (x y : X) : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : Route G ∅ x y s), ENNReal.ofReal s

lemma intrinsic_le {s : ℝ} (h : Route G ∅ x y s) : intrinsic G x y ≤ ENNReal.ofReal s :=
  iInf_le_of_le s (iInf_le_of_le h le_rfl)

lemma distance_le_intrinsic (G : Riemannian A) (D : Core A) (x y : X) :
    ENNReal.ofReal (G.distance D x y) ≤ intrinsic G x y :=
  le_iInf fun _ => le_iInf fun h => ENNReal.ofReal_le_ofReal
    (Riemannian.distance_le (h.enlarge (empty_subset _)))

def curveLength (G : Riemannian A) (q : ℝ → X) (b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Division b n t),
    ∑ i ∈ Finset.range n, intrinsic G (q (t i)) (q (t (i+1)))

def Complete (G : Riemannian A) : Prop :=
  ∀ (b : ℝ), 0 < b → ∀ q : ℝ → X, ContinuousOn q (Ioc 0 b) →
    MapsTo q (Ioc 0 b) A.boundaryᶜ → Tendsto q (𝓝[>] 0) (cocompact X) →
    curveLength G q b = ⊤

lemma length_dominates {q : ℝ → X} (ha : a ∈ Ioc 0 b) :
    intrinsic G (q a) (q b) ≤ curveLength G q b := by
  let t : ℕ → ℝ := fun i => if i = 0 then a else b
  have hd : Division b 1 t := by
    constructor
    · intro i _
      dsimp [t]
      split
      · exact ha
      exact ⟨ha.1.trans_le ha.2,le_rfl⟩
    intro i hi
    have : i = 0 := by omega
    simpa [this,t] using ha.2
  refine le_iSup_of_le 1 (le_iSup_of_le t (le_iSup_of_le hd ?_))
  simp [t]


end StationaryEnds.Completeness.Full
