module

public import StationaryEnds.RiemannianAppendix.Truncation
public import StationaryEnds.RiemannianAppendix.ProjectedSegments

/-!
# The ambient projection onto a compact truncation

Outside the piece, flow normally onto the unique face met by
a short path from the piece. The width and Lipschitz constant are
uniform. At a crossing of the boundary the two definitions agree.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

theorem Segment.near_finish {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}
    {g : E3 → Bil3} {x y : X} (p : Segment Φ g x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (Φ (p.γ t)) y ≤ dist x y := by
  have h := p.lip t 1
  rw [p.finish,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  exact h.trans (mul_le_of_le_one_right dist_nonneg (by linarith [ht.1]))

namespace Truncation

open GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}

theorem compact : IsCompact J.S := J.E.piece_compact _ _

theorem connected : IsConnected J.S := J.E.piece_connected _ _

theorem regular : J.S ⊆ closure (interior J.S) := by
  intro z hz
  have hi : J.P.U ∩ interior (J.E.K (J.k+1)) ⊆ interior J.S :=
    interior_maximal (inter_subset_inter subset_closure interior_subset)
      ((J.P.isOpen (J.E.closed J.k)).inter isOpen_interior)
  refine closure_mono hi (mem_closure_iff.mpr fun V hv hV => ?_)
  by_cases hz' : z ∈ J.E.K J.k
  · obtain ⟨x,⟨hx,he⟩,hp⟩ := mem_closure_iff.mp hz.1 _
      (hv.inter isOpen_interior) ⟨hV,J.E.nested J.k hz'⟩
    exact ⟨x,hx,hp,he⟩
  have hp := J.P.closure_out (J.E.closed J.k) ⟨hz.1,hz'⟩
  obtain ⟨x,⟨hx,he⟩,hi⟩ := mem_closure_iff.mp (J.E.regular (J.k+1) hz.2) _
    (hv.inter (J.P.isOpen (J.E.closed J.k))) ⟨hV,hp⟩
  exact ⟨x,hx,he,hi⟩

def phase (i : J.Index) (x : X) :=
  (A.T (J.level i)).f o x - (A.T (J.level i)).t

def foot (i : J.Index) := (J.face i).F.foot

theorem zone_iff : x ∈ J.zone i ↔
    |J.phase i x| ≤ width w ∧ J.foot i x ∈ J.surface i :=
  (J.face i).F.tube_iff (decade_pos _ _) hw

theorem fixed (hx : x ∈ J.surface i) : J.foot i x = x :=
  (J.face i).F.fixed (decade_pos _ _) hx

theorem surface_subset (i : J.Index) : J.surface i ⊆ J.S :=
  (J.parts.subset i).trans J.compact.isClosed.frontier_subset

theorem foot_mem (hx : x ∈ J.zone i) : J.foot i x ∈ J.S :=
  J.surface_subset i (J.zone_iff.mp hx).2

theorem on_face (hx : x ∈ J.surface i) : x ∈ J.zone i := by
  rw [J.zone_iff,J.fixed hx,phase,(A.T (J.level i)).boundary (decade_pos _ _)
    ((J.side i).frontier_subset ((A.T (J.level i)).closed (decade_pos _ _)) hx),
    sub_self,abs_zero]
  exact ⟨(width_pos hw).le,hx⟩

def narrow (i : J.Index) := {x | x ∈ J.zone i ∧ |J.phase i x| ≤ width w / 2}

open Classical in
def project (x : X) := if x ∈ J.S then x else
  if h : ∃ i, x ∈ J.zone i then J.foot h.choose x else x

theorem project_of_mem (hx : x ∈ J.S) : J.project x = x := by
  simp [project,hx]

theorem project_of_outer (hx : x ∉ J.S) (hz : x ∈ J.zone i) : J.project x = J.foot i x := by
  have he : ∃ j, x ∈ J.zone j := ⟨i,hz⟩
  have hi : he.choose = i := by
    by_contra hn
    exact disjoint_left.mp (J.apart hn) he.choose_spec hz
  rw [project,ite_eq_right hx,dite_eq_left he,hi]

variable (hD : 0 < D) (hL : 0 < L) (ha : LengthApprox Φ g)

def thickness (w L : ℝ) := reach w L / 4

theorem thickness_pos (hw : 0 < w) (hL : 0 < L) : 0 < thickness w L :=
  div_pos (reach_pos hw hL) (by norm_num)

include hL

theorem reach_ge (i : J.Index) :
    2 * (thickness w L * decade n J.k) ≤ reach w L * decade n (J.level i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (J.scale_bound i).1 (reach_pos hw hL).le)
  unfold thickness
  nlinarith [mul_pos (reach_pos hw hL) (decade_pos n J.k)]

include ha

theorem from_boundary (hx : x ∈ J.surface i)
    (hd : dist x y ≤ 2 * (thickness w L * decade n J.k)) : y ∈ J.narrow i := by
  obtain ⟨p⟩ := Segment.exists_of_length C h ha x y
  obtain ⟨hl,hs⟩ := (J.face i).F.from_face (decade_pos _ _) hw hL (A.bounds _)
    p hx (hd.trans (J.reach_ge hL i))
  exact ⟨J.zone_iff.mpr ⟨hl.trans (by linarith [width_pos hw]),hs⟩,hl⟩

def vicinity := {x | ∃ z ∈ J.S, dist z x ≤ thickness w L * decade n J.k}

omit ha hL in
theorem self_vicinity (hL : 0 < L) (hx : x ∈ J.S) : x ∈ J.vicinity :=
  ⟨x,hx,by rw [dist_self]; exact (mul_pos (thickness_pos hw hL) (decade_pos _ _)).le⟩

theorem near_outer (hx : x ∉ J.S) (hz : x ∈ J.vicinity)
    (hd : dist x y ≤ thickness w L * decade n J.k) :
    ∃ i, x ∈ J.narrow i ∧ y ∈ J.narrow i := by
  obtain ⟨z,hs,hzx⟩ := hz
  obtain ⟨p⟩ := Segment.exists_of_length C h ha z x
  obtain ⟨t,ht,he⟩ := p.crosses hs hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (J.parts.union.symm.subset he)
  have hx' := (p.near_finish ht).trans hzx
  exact ⟨i,J.from_boundary hL ha hi (by linarith [dist_nonneg (x := x) (y := y)]),
    J.from_boundary hL ha hi ((dist_triangle _ x _).trans (by linarith))⟩

theorem project_mem (hx : x ∈ J.vicinity) : J.project x ∈ J.S := by
  by_cases hs : x ∈ J.S
  · rwa [J.project_of_mem hs]
  obtain ⟨i,hi,_⟩ := J.near_outer hL ha hs hx
    (y := x) (by rw [dist_self]; exact (mul_pos (thickness_pos hw hL) (decade_pos _ _)).le)
  rw [J.project_of_outer hs hi.1]
  exact J.foot_mem hi.1

include hD

theorem projection_estimate (hx : x ∈ J.narrow i)
    (hd : dist x y ≤ 2 * (thickness w L * decade n J.k)) :
    dist (J.foot i x) (J.foot i y) ≤ stretchFactor D w L * dist x y := by
  obtain ⟨p⟩ := Segment.exists_of_length C h ha x y
  exact (J.face i).F.foot_lipschitz (decade_pos _ _) hD hw hL (A.bounds _) h p
    hx.2 (J.zone_iff.mp hx.1).2 (hd.trans (J.reach_ge hL i))

def distortion (D w L : ℝ) := stretchFactor D w L + 1

omit hD hL ha in
theorem distortion_ge (hw : 0 < w) (hL : 0 < L) (D : ℝ) : 1 ≤ distortion D w L := by
  unfold distortion
  linarith [stretchFactor_ge hw hL D]

theorem mixed (hx : x ∈ J.S) (hy : y ∉ J.S)
    (hd : dist x y ≤ thickness w L * decade n J.k) :
    dist (J.project x) (J.project y) ≤ distortion D w L * dist x y := by
  obtain ⟨p⟩ := Segment.exists_of_length C h ha x y
  obtain ⟨t,ht,he⟩ := p.crosses hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (J.parts.union.symm.subset he)
  have h₀ := p.near_finish ht
  have h₁ := p.near ht
  have h₂ : dist (Φ (p.γ t)) y ≤ 2 * (thickness w L * decade n J.k) :=
    h₀.trans (by linarith [dist_nonneg (x := x) (y := y)])
  have hz := J.from_boundary hL ha hi h₂
  have hh := J.projection_estimate hD hL ha hz (y := Φ (p.γ t)) (by rwa [dist_comm])
  rw [J.fixed hi,dist_comm y] at hh
  rw [J.project_of_mem hx,J.project_of_outer hy hz.1,dist_comm,distortion,add_mul,one_mul]
  exact (dist_triangle _ _ _).trans (add_le_add
    (hh.trans (mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans (stretchFactor_ge hw hL D)))) h₁)

theorem project_lip (hx : x ∈ J.vicinity)
    (hd : dist x y ≤ thickness w L * decade n J.k) :
    dist (J.project x) (J.project y) ≤ distortion D w L * dist x y := by
  by_cases hx' : x ∈ J.S
  · by_cases hy : y ∈ J.S
    · rw [J.project_of_mem hx',J.project_of_mem hy]
      exact le_mul_of_one_le_left dist_nonneg (distortion_ge hw hL D)
    exact J.mixed hD hL ha hx' hy hd
  by_cases hy : y ∈ J.S
  · rw [dist_comm,dist_comm x]
    exact J.mixed hD hL ha hy hx' (by rwa [dist_comm])
  obtain ⟨i,hi,hj⟩ := J.near_outer hL ha hx' hx hd
  rw [J.project_of_outer hx' hi.1,J.project_of_outer hy hj.1]
  exact (J.projection_estimate hD hL ha hi (by linarith [dist_nonneg (x := x) (y := y)])).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end Truncation
end Cut

end StationaryEnds.RiemannianAppendix
