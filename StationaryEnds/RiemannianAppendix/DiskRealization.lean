module

public import StationaryEnds.RiemannianAppendix.DiskTransitions
public import StationaryEnds.RiemannianAppendix.LocalJetLimit

/-!
# Smooth realization of a point on the limit

In a given chart the physical realization is the prelimit chart
composed with a parameter map converging smoothly to the identity.
This criterion is independent of the chosen chart.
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

def Realized (U : ℕ → P.Z → E3) (i : Fin D.m) (x : E3) : Prop :=
  ∃ a : ℕ → E3 → E3, JetGerm a id x ∧
    ∀ᶠ r in around x, U r.1 (D.f i r.2) = D.F r.1 i (a r.1 r.2)

def RealizedAt (U : ℕ → P.Z → E3) (z : P.Z) : Prop :=
  ∀ i, ∀ x ∈ ball 0 8, D.f i x = z → D.Realized U i x

def representation (U : ℕ → P.Z → E3) (n : ℕ) (i : Fin D.m) :=
  D.precoord n i ∘ U n ∘ D.f i

variable {D} {U V : ℕ → P.Z → E3} {i j : Fin D.m} {x : E3} {z : P.Z}

theorem Realized.coordinates (h : D.Realized U i x) (hx : x ∈ ball 0 8) :
    JetGerm (fun n => D.representation U n i) id x ∧
      ∀ᶠ r in around x, U r.1 (D.f i r.2) = D.F r.1 i (D.representation U r.1 i r.2) := by
  obtain ⟨a,ha,he⟩ := h
  have ht := ha.tendsto.eventually (isOpen_ball.eventually_mem hx)
  have hm : ∀ᶠ r in around x, D.representation U r.1 i r.2 = a r.1 r.2 := by
    filter_upwards [he,ht,tendsto_fst.eventually (D.precoord_at i)] with r hr hr' hn
    rw [representation,Function.comp_apply,Function.comp_apply,hr,hn _ (ball_subset_closedBall hr')]
  exact ⟨ha.congr hm EventuallyEq.rfl,(he.and hm).mono fun _ hr => by rw [hr.1,hr.2]⟩

theorem Realized.congr (h : D.Realized U i x)
    (he : ∀ᶠ r in around x, V r.1 (D.f i r.2) = U r.1 (D.f i r.2)) : D.Realized V i x := by
  obtain ⟨a,ha,h'⟩ := h
  exact ⟨a,ha,(he.and h').mono fun _ h' => h'.1.trans h'.2⟩

theorem RealizedAt.congr (h : D.RealizedAt U z)
    (he : ∀ᶠ w in 𝓝 z, ∀ n, V n w = U n w) : D.RealizedAt V z := by
  intro i x hx hz
  subst z
  apply (h i x hx rfl).congr
  exact (tendsto_snd.eventually ((D.continuous_at i hx).eventually he)).mono fun r hr => hr r.1

theorem Realized.all_charts (hr : D.Realized U i x) (C : MetricConnection g)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (hx : x ∈ ball 0 8) :
    D.RealizedAt U (D.f i x) := by
  intro j y hy he
  have ho : y ∈ D.overlap i j := ⟨hy,x,hx,he.symm⟩
  have hp : x ∈ D.overlap j i := ⟨hx,y,hy,he⟩
  let A := D.coord i ∘ D.f j
  have hay : A y = x := by rw [show A y = D.coord i (D.f j y) from rfl,he,
    D.coord_at i (ball_subset_closedBall hx)]
  have hA : JetGerm (fun _ => A) A y := by
    apply JetGerm.fixed
    filter_upwards [(D.overlap_open h hS i j).eventually_mem ho] with u hu
    exact D.transition_smooth C h hS i j hu.1 hu.2
  obtain ⟨a,ha,hae⟩ := hr
  have ha' : JetGerm a id (A y) := hay.symm ▸ ha
  have hc := ha'.comp hA
  have hb := (D.switch_limit C h hS j i).local_limit hp
  have ht := (show JetGerm (fun n => D.switchMap n j i)
    (D.coord j ∘ D.f i) ((id ∘ A) y) by simpa only [Function.comp_apply,id_eq,hay] using hb).comp hc

  refine ⟨fun n => D.switchMap n j i ∘ a n ∘ A,ht.congr (Eventually.of_forall fun _ => rfl) ?_,?_⟩
  · filter_upwards [(D.overlap_open h hS i j).eventually_mem ho] with v hv
    change v = D.coord j (D.f i (D.coord i (D.f j v)))
    rw [(D.coord_mem i hv.2).2,D.coord_at j (ball_subset_closedBall hv.1)]
  · have hv : Tendsto (fun p : ℕ × E3 => (p.1,A p.2)) (around y) (around x) :=
      hay ▸ (tendsto_fst.prodMk hA.tendsto)
    have hw : Tendsto (fun p : ℕ × E3 => (p.1,a p.1 (A p.2))) (around y) (around x) :=
      tendsto_fst.prodMk (ha.tendsto.comp hv)
    filter_upwards [hv.eventually hae,hw.eventually (D.switch_eventually h hS j i hp),
      tendsto_snd.eventually ((D.overlap_open h hS i j).eventually_mem ho)] with p hv' hw' hp'
    have hq : D.f i (A p.2) = D.f j p.2 := (D.coord_mem i hp'.2).2
    rw [← hq]
    exact hv'.trans hw'.2.1.symm

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
