module

public import StationaryEnds.RiemannianAppendix.MetricGeometry
public import StationaryEnds.RiemannianAppendix.OrientedFace
public import StationaryEnds.RiemannianAppendix.FlowSides

/-!
# Physical collars on the pieces between successive cuts

The flow coordinates from both endpoints are compatible with the
actual compact set. Their tubes are disjoint even before restricting
to the piece, and their time parameters have opposite normal signs.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

structure Truncation (A : MetricSequence C Φ o σ n a D w L) (h : Physical μ Φ g)
    (hw : 0 < w) (G : ExteriorNormals μ o r₀) where
  k : ℕ
  P : Side (A.T k).core

namespace Truncation

variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

abbrev E (_J : Truncation A h hw G) := (A.toCuts h hw).exhaustion Φ G hw

abbrev S := J.E.piece J.k J.P

abbrev Child := J.E.Child J.k J.P

abbrev Index := Option J.Child

instance finite : Finite J.Index := by
  let := J.E.finite (J.k+1)
  unfold Index Child Exhaustion.Child
  infer_instance

def level : J.Index → ℕ
  | none => J.k
  | some _ => J.k+1

def side : ∀ i, Side (A.T (J.level i)).core
  | none => J.P
  | some Q => Q.val

def face (i : J.Index) : MetricFace C Φ μ (J.side i) :=
  ⟨A.F (J.level i),h,decade_pos _ _,hw⟩

def zone (i : J.Index) := (J.face i).F.toFlow.tube (J.side i)

def surface (i : J.Index) := frontier (J.side i).U

theorem parts : Parts (frontier J.S) J.surface := by
  have he : J.surface = J.E.part J.k J.P := by
    funext i
    cases i <;> rfl
  rw [he]
  exact J.E.parts J.k J.P

theorem inner_zone (i : J.Index) {x : X} (hx : x ∈ J.zone i) :
    decade n (J.level i) < dist x o :=
  (J.face i).F.toFlow.tube_inner hw (decade_pos _ _) _ hx

theorem outer_zone (i : J.Index) {x : X} (hx : x ∈ J.zone i) :
    dist x o < 2 * decade n (J.level i) :=
  (J.face i).F.toFlow.tube_outer hw (decade_pos _ _) _ hx

theorem separated (Q : J.Child) : Disjoint (J.zone none) (J.zone (some Q)) := by
  refine disjoint_left.mpr fun x h₁ h₂ => ?_
  have hi : decade n (J.k+1) < dist x o := J.inner_zone (some Q) h₂
  have ho : dist x o < 2 * decade n J.k := J.outer_zone none h₁
  linarith [decade_pos n J.k,decade_succ n J.k]

theorem apart : Pairwise fun i j => Disjoint (J.zone i) (J.zone j) := by
  rintro (_|Q) (_|U) hn
  · exact False.elim (hn rfl)
  · exact J.separated U
  · exact (J.separated Q).symm
  exact (A.F (J.k+1)).toFlow.tube_disjoint hw (decade_pos _ _) Q.val U.val
    (fun he => hn (congrArg some (Subtype.ext he)))

theorem inner_part : J.zone none ⊆ interior (J.E.K (J.k+1)) := by
  intro x hx
  apply (A.T (J.k+1)).contains G (decade_pos _ _)
  rw [mem_closedBall,decade_succ]
  have ho : dist x o < 2 * decade n J.k := J.outer_zone none hx
  linarith [decade_pos n J.k]

theorem outer_part (Q : J.Child) : J.zone (some Q) ⊆ J.P.U := by
  let F := (A.F (J.k+1)).toFlow
  let I := Icc (-width w) (width w)
  rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
  have hc := isPreconnected_Icc.image (s := I) _ (F.along x).continuousOn
  have hw' := (width_pos hw).le
  have hp : x ∈ J.P.U := by
    rw [← Q.property]
    exact J.E.closure_in_parent J.k Q.val hx.1
  refine J.P.maximal hc ?_ ⟨x,⟨0,⟨neg_nonpos.mpr hw',hw'⟩,F.zero x⟩,hp⟩ (mem_image_of_mem _ hs)
  rintro _ ⟨t,ht,rfl⟩ hn
  have ho := mem_ball.mp ((A.T J.k).outer (decade_pos _ _) hn)
  have hi : decade n (J.k+1) < dist (F.H t x) o :=
    J.inner_zone (some Q) ⟨(t,x),⟨ht,hx⟩,rfl⟩
  linarith [decade_pos n J.k,decade_succ n J.k]

def direction : J.Index → ℝ
  | none => -1
  | some _ => 1

theorem signed (i : J.Index) {x : X} (hx : x ∈ J.surface i) {s : ℝ} (hs : |s| ≤ width w) :
    (J.face i).F.toFlow.H s x ∈ J.S ↔ J.direction i * s ≤ 0 := by
  have hz : (J.face i).F.toFlow.H s x ∈ J.zone i := ⟨(s,x),⟨abs_le.mp hs,hx⟩,rfl⟩
  change (J.face i).F.toFlow.H s x ∈ closure J.P.U ∩ J.E.K (J.k+1) ↔ _
  cases i with
  | none =>
    rw [mem_inter_iff,and_iff_left (interior_subset (J.inner_part hz)),
      direction,neg_one_mul,neg_nonpos]
    exact (J.face none).F.toFlow.signed_side hw (decade_pos _ _) hx hs
  | some Q =>
    rw [mem_inter_iff,and_iff_right (subset_closure (J.outer_part Q hz)),
      direction,one_mul]
    exact (J.face (some Q)).F.toFlow.signed_core hw (decade_pos _ _)
      (Q.val.frontier_subset (J.E.closed _) hx) hs

theorem factor (i : J.Index) : |J.direction i| = 1 := by
  cases i <;> simp [direction]

theorem direction_sq (i : J.Index) : J.direction i * J.direction i = 1 := by
  cases i <;> simp [direction]

theorem scale_bound (i : J.Index) : decade n (J.level i) ∈ Icc (decade n J.k) (10 * decade n J.k) := by
  cases i <;> simp only [level,decade_succ,mem_Icc] <;>
    constructor <;> linarith [decade_pos n J.k]

theorem radius (i : J.Index) : J.S ⊆ ball o (20 * decade n (J.level i)) := by
  intro x hx
  have hu := mem_ball.mp ((A.T (J.k+1)).outer (decade_pos _ _) hx.2)
  rw [mem_ball]
  linarith [decade_succ n J.k,decade_pos n J.k,(J.scale_bound i).1]

theorem away : Disjoint J.S (closedBall o (decade n J.k)) :=
  disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (J.E.avoids J.k J.P) hx.1 ((A.T J.k).contains G (decade_pos _ _) hy)

def speed (i : J.Index) := J.direction i * (width w / 8)

abbrev Orient (i : J.Index) := OrientedFace (J.face i) (J.speed i)

theorem orient (i : J.Index) (ha : Nonempty (Angles Φ (J.side i))) :
    Nonempty (J.Orient i) := by
  have he : |J.speed i| = width w / 8 := by
    rw [speed,abs_mul,J.factor,one_mul,abs_of_pos (div_pos (width_pos hw) (by norm_num))]
  apply OrientedFace.exists_of_angles _ ha
  · rw [← abs_pos,he]
    exact div_pos (width_pos hw) (by norm_num)
  rw [he]
  linarith [width_pos hw]

theorem oriented_sign (i : J.Index) (Y : J.Orient i) {x : E3} (hx : x ∈ Y.tube.zone) :
    Φ x ∈ J.S ↔ Y.tube.height x ≤ 0 := by
  obtain ⟨ht,he⟩ := Y.tube.properties hx
  conv_lhs => rw [← he,Y.slice_apply]
  have hv : J.direction i * J.speed i = width w / 8 := by
    rw [speed,← mul_assoc,J.direction_sq,one_mul]
  rw [J.signed i (Y.A.mem _) (Y.time_bound ht),← mul_assoc,hv,
    show (width w / 8) * Y.tube.height x ≤ 0 ↔ Y.tube.height x ≤ 0 from by
      constructor
      · intro hh
        exact le_of_not_gt (fun hp => hh.not_gt (mul_pos (div_pos (width_pos hw) (by norm_num)) hp))
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos (width_pos hw) (by norm_num)).le]

theorem oriented_cover (Y : ∀ i, J.Orient i) :
    (⋃ i, range ((Y i).tube.slice 0)) = frontier (Φ ⁻¹' J.S) := by
  apply Φ.injective.image_injective
  rw [image_iUnion,← Φ.preimage_frontier,image_preimage_eq _ Φ.surjective,← J.parts.union]
  exact iUnion_congr fun i => by rw [← range_comp,(Y i).central_face]; rfl

theorem oriented_apart (Y : ∀ i, J.Orient i) :
    Pairwise fun i j => Disjoint (Y i).tube.zone (Y j).tube.zone := by
  intro i j hij
  exact ((J.apart hij).preimage Φ).mono (Y i).zone_subset (Y j).zone_subset

end Truncation
end Cut

end StationaryEnds.RiemannianAppendix
