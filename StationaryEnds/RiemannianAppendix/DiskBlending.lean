module

public import StationaryEnds.RiemannianAppendix.DiskRealization
public import StationaryEnds.RiemannianAppendix.GluedDisks

/-!
# Blending the prelimit chart maps

Insert each new chart in its own coordinates using a smooth cutoff.
On the transition annulus both realizations tend smoothly to the
same local parameter. Outside the annulus the blend retains the
previous realization or uses the new chart exactly.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g)

def blendBump : ContDiffBump (0:E3) := ⟨5,6,by norm_num,by norm_num⟩

def blendParam (i : Fin D.m) (U : ℕ → P.Z → E3) (n : ℕ) (x : E3) :=
  x - (1 - blendBump x) • (x - D.representation U n i x)

open scoped Classical in
def blend (i : Fin D.m) (U : ℕ → P.Z → E3) (n : ℕ) (z : P.Z) : E3 :=
  if z ∈ D.f i '' closedBall 0 6 then D.F n i (D.blendParam i U n (D.coord i z)) else U n z

variable {D} {U : ℕ → P.Z → E3} {i : Fin D.m} {x : E3} {z : P.Z}

lemma blendParam_limit (h : D.Realized U i x) (hx : x ∈ ball 0 8) :
    JetGerm (D.blendParam i U) id x := by
  have ha := (h.coordinates hx).1
  have hb := JetGerm.identity x
  have hc : JetGerm (fun _ y => 1 - blendBump y) (fun y => 1 - blendBump y) x :=
    JetGerm.fixed (Eventually.of_forall fun _ => contDiffAt_const.sub blendBump.contDiff.contDiffAt)
  apply (hb.sub (hc.smul (hb.sub ha))).congr (Eventually.of_forall fun _ => rfl)
  exact Eventually.of_forall fun y => by simp

lemma blend_insert (D : Disks P g) (i : Fin D.m) (U : ℕ → P.Z → E3)
    (hx : x ∈ ball 0 5) : D.Realized (D.blend i U) i x := by
  refine ⟨fun _ => id,JetGerm.identity x,?_⟩
  filter_upwards [tendsto_snd.eventually (isOpen_ball.eventually_mem hx)] with r hr
  have hb : blendBump r.2 = 1 := blendBump.one_of_mem_closedBall (ball_subset_closedBall hr)
  have hh : r.2 ∈ closedBall 0 6 := ball_subset_closedBall (ball_subset_ball (by norm_num) hr)
  have hh' : r.2 ∈ closedBall 0 8 := closedBall_subset_closedBall (by norm_num) hh
  have hm : D.f i r.2 ∈ D.f i '' closedBall 0 6 := mem_image_of_mem _ hh
  simp only [blend,ite_eq_left hm,D.coord_at i hh',blendParam,hb,sub_self,zero_smul,sub_zero,id_eq]

lemma blend_realized (h : D.Realized U i x) (hx : x ∈ ball 0 8) :
    D.Realized (D.blend i U) i x := by
  refine ⟨D.blendParam i U,blendParam_limit h hx,?_⟩
  filter_upwards [(h.coordinates hx).2,tendsto_snd.eventually (isOpen_ball.eventually_mem hx)]
    with r hr hy
  unfold blend
  split
  · rw [D.coord_at i (ball_subset_closedBall hy)]
  · rename_i hne
    have hb : blendBump r.2 = 0 := by
      apply blendBump.zero_of_le_dist
      change (6:ℝ) ≤ dist r.2 0
      exact le_of_not_ge fun hv => hne ⟨r.2,mem_closedBall.mpr hv,rfl⟩
    rw [blendParam,hb,sub_zero,one_smul,sub_sub_cancel]
    exact hr

lemma RealizedAt.blend_preserves (hr : D.RealizedAt U z)
    (C : MetricConnection g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i : Fin D.m) : D.RealizedAt (D.blend i U) z := by
  by_cases hz : z ∈ D.f i '' closedBall 0 6
  · obtain ⟨x,hx,rfl⟩ := hz
    have hx' : x ∈ ball 0 8 := closedBall_subset_ball (by norm_num) hx
    exact (blend_realized (hr i x hx' rfl) hx').all_charts C h hS hx'
  · have hc := ((isCompact_closedBall (0:E3) 6).image_of_continuousOn
      ((D.continuous i).mono (closedBall_subset_closedBall (by norm_num)))).isClosed
    apply hr.congr
    filter_upwards [hc.isOpen_compl.eventually_mem hz] with w hw
    intro n
    rw [blend,ite_eq_right (show w ∉ D.f i '' closedBall 0 6 from hw)]

variable (D) (C : MetricConnection g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)

include C h hS

theorem blend_finite (s : Finset (Fin D.m)) :
    ∃ U, ∀ i ∈ s, ∀ x ∈ ball 0 5, D.RealizedAt U (D.f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU⟩ := ih
    refine ⟨D.blend i U,?_⟩
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (D.blend_insert _ _ hx).all_charts C h hS (ball_subset_ball (by norm_num) hx)
    · exact (hU _ hj _ hx).blend_preserves C h hS i

theorem blend_all : ∃ U, ∀ i, ∀ x ∈ ball 0 5, D.Realized U i x := by
  obtain ⟨U,hU⟩ := D.blend_finite C h hS Finset.univ
  exact ⟨U,fun i x hx => hU i (Finset.mem_univ i) x hx i x (ball_subset_ball (by norm_num) hx) rfl⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
