module

public import StationaryEnds.RiemannianAppendix.PieceInclusion

/-!
# The actual deformation retraction on each face collar

On both kinds of boundary component, multiplying the signed
flow parameter by a number between zero and one keeps the whole
trajectory inside the physical region. At the final time the
trajectory lands on the specified central torus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Truncation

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
variable (Q : Controls g Φ D L)
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)

def deform (i : J.Index) (t : ℝ) (x : X) :=
  (J.face i).F.toFlow.H (-t * J.phase i x) x

theorem deform_continuous (i : J.Index) : Continuous fun z : ℝ × X => J.deform i z.1 z.2 :=
  (J.face i).F.toFlow.cont.comp
    ((continuous_fst.neg.mul (((A.T (J.level i)).cont.comp continuous_snd).sub
      continuous_const)).prodMk continuous_snd)

theorem deform_start (i : J.Index) (x : X) : J.deform i 0 x = x := by
  rw [deform,neg_zero,zero_mul,(J.face i).F.toFlow.zero]

theorem deform_end (i : J.Index) (x : X) : J.deform i 1 x = J.foot i x := by
  rw [deform,neg_one_mul,phase,neg_sub]
  rfl

theorem deform_mem (hx : x ∈ J.zone i) (hs : x ∈ J.S) {t : ℝ} (ht : t ∈ Icc 0 1) :
    J.deform i t x ∈ J.S := by
  obtain ⟨⟨s,y⟩,⟨hu,hy⟩,rfl⟩ := hx
  have he : |s| ≤ width w := abs_le.mpr hu
  have h := (J.signed i hy he).mp hs
  have hp : J.phase i ((J.face i).F.toFlow.H s y) = s := by
    unfold phase
    rw [(J.face i).F.toFlow.face_level hw (decade_pos _ _)
      ((J.side i).frontier_subset ((A.T (J.level i)).closed (decade_pos _ _)) hy) he,add_sub_cancel_left]
  have hv := sub_nonneg.mpr ht.2
  have hle : |(1-t)*s| ≤ width w := by
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans he
  change J.deform i t ((J.face i).F.toFlow.H s y) ∈ J.S
  rw [deform,hp,(J.face i).F.toFlow.add,show -t * s + s = (1-t)*s by ring,
    J.signed i hy hle,mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos hv h

def track (i : J.Index) (z : ℝ × J.Point Q) :=
  J.retract Q (J.deform i z.1 ((J.domain Q).e z.2))

theorem track_eq {p : J.Point Q} (hp : p ∈ J.band Q i) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (J.domain Q).e (J.track Q i (t,p)) = J.deform i t ((J.domain Q).e p) := by
  have hs := J.deform_mem (x := (J.domain Q).e p) (i := i) hp.1 p.mem ht
  exact (J.retract_eq Q (J.self_vicinity Q.L_pos hs)).trans (J.project_of_mem hs)

theorem track_continuous (i : J.Index) :
    ContinuousOn (J.track Q i) (Icc (0:ℝ) 1 ×ˢ J.band Q i) := by
  apply (J.domain Q).to_point_continuous
  have hc := (J.deform_continuous i).comp
    (continuous_fst.prodMk ((J.domain Q).continuous.comp continuous_snd))
  exact hc.continuousOn.congr (fun z hz => J.track_eq Q hz.2 hz.1)

theorem track_start (i : J.Index) (p : J.Point Q) : J.track Q i (0,p) = p := by
  simp only [track,J.deform_start,J.retract_center]

theorem track_end {p : J.Point Q} (hp : p ∈ J.band Q i) :
    J.track Q i (1,p) = J.inc Q (J.ontoFace Q i p) := by
  apply (J.domain Q).inj
  rw [J.track_eq Q hp (right_mem_Icc.mpr zero_le_one),J.deform_end,
    J.inc_apply,J.onto_apply Q hp]

def torusFace (Y : J.Orient i) := Y.A.surface (J.face i)

def collar (Y : J.Orient i) : Collar (J.Point Q) (J.torusFace Y).torus K where
  ι := J.inc Q
  lip := J.inc_lip Q U H i
  U := J.band Q i
  tube := J.band_ball Q H
  r := J.ontoFace Q i
  retract := J.onto_inc Q
  bound := J.onto_lip Q U H i
  H := J.track Q i
  cont := J.track_continuous Q i
  start p _ := J.track_start Q i p
  finish _ := J.track_end Q

theorem central_parameter (Y : J.Orient i) (z : Plane) :
    Φ (Y.tube.slice 0 z) =
      (J.domain Q).e (((J.torusFace Y).parameter (J.collar Q U H Y)).φ z) := by
  rw [Y.center]
  exact (Y.A.ambient_chart (J.face i) z).symm.trans (J.inc_apply Q (i := i) _).symm

theorem parameter_area (Y : J.Orient i) {V : Set X} (hv : MeasurableSet V) :
    let b := (J.torusFace Y).parameter (J.collar Q U H Y)
    (∫ z in square ∩ (((J.domain Q).e ∘ b.φ) ⁻¹' V), b.density z) =
      (A.measured h hw G).area (J.level i) (J.side i) V := by
  dsimp only
  have he : (J.domain Q).e ∘ ((J.torusFace Y).parameter (J.collar Q U H Y)).φ =
      Φ ∘ Y.A.u := by
    funext z
    exact (J.central_parameter Q U H Y z).symm.trans (congrArg Φ (Y.center z))
  rw [he,A.measured_area h hw G]
  exact (Y.A.angular_area (A.A _ _) (J.face i) hv).symm

theorem parameter_metric (Y : J.Orient i) (p q : (J.torusFace Y).torus.T) :
    dist p q = (A.measured h hw G).distance (J.level i)
      ((J.domain Q).e ((J.collar Q U H Y).ι p)) ((J.domain Q).e ((J.collar Q U H Y).ι q)) := by
  exact (congrArg₂ ((A.measured h hw G).distance (J.level i))
    (J.inc_apply Q (i := i) p) (J.inc_apply Q (i := i) q)).symm

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
