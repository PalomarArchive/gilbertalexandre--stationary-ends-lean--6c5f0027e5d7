module

public import StationaryEnds.RiemannianAppendix.Flattening

/-!
# The regular level determines the side of each truncated piece
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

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

open Kernel Straighten

def defining (i : J.Index) (x : X) := J.direction i * (10 * J.phase i x)

lemma vanishes (hx : x ∈ J.surface i) : J.phase i x = 0 := by
  rw [phase,(A.T (J.level i)).boundary (decade_pos _ _)
    ((J.side i).frontier_subset ((A.T (J.level i)).closed (decade_pos _ _)) hx),sub_self]

lemma defining_zero (hx : x ∈ J.surface i) : J.defining i x = 0 := by
  rw [defining,J.vanishes hx,mul_zero,mul_zero]

lemma side_iff (hx : x ∈ J.zone i) : x ∈ J.S ↔ J.defining i x ≤ 0 := by
  obtain ⟨⟨s,z⟩,⟨hs,hz⟩,rfl⟩ := hx
  let T := A.T (J.level i)
  change (J.face i).F.toFlow.H s z ∈ J.S ↔
    J.direction i * (10 * (T.f o ((J.face i).F.toFlow.H s z) - T.t)) ≤ 0
  rw [J.signed i hz (abs_le.mpr hs),
    (J.face i).F.toFlow.face_level hw (decade_pos _ _)
      ((J.side i).frontier_subset (T.closed (decade_pos _ _)) hz) (abs_le.mpr hs),
    add_sub_cancel_left]
  constructor <;> intro ht <;> linarith

lemma face_iff (hx : x ∈ J.zone i) : x ∈ J.surface i ↔ J.defining i x = 0 := by
  refine ⟨J.defining_zero,fun hz => ?_⟩
  have hf : J.phase i x = 0 := by
    unfold defining at hz
    have hd : J.direction i ≠ 0 := abs_ne_zero.mp (by rw [J.factor]; norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)).resolve_left (by norm_num)
  have hv := (J.zone_iff.mp hx).2
  have he : J.foot i x = x := by
    rw [foot,GradientFlow.foot,← neg_sub,show _ - _ = _ from hf,neg_zero,
      (J.face i).F.toFlow.zero]
  rwa [he] at hv

lemma narrow_strip {z : E3} (hz : Φ z ∈ J.narrow i) :
    z ∈ (A.T (J.level i)).strip Φ := by
  change |J.phase i (Φ z)| ≤ w/20
  exact hz.2.trans (by linarith [show width w ≤ w/100 from min_le_left _ _])

lemma surface_strip (hx : x ∈ J.surface i) :
    Φ.symm x ∈ (A.T (J.level i)).strip Φ := by
  apply J.narrow_strip
  rw [Φ.apply_symm_apply]
  exact ⟨J.on_face hx,by rw [J.vanishes hx,abs_zero]; linarith [width_pos hw]⟩

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
