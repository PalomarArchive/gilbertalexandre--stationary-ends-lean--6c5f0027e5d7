module

public import StationaryEnds.RiemannianAppendix.DiskConnection

/-!
# Smooth transitions of the limiting chart disks

A uniform first derivative bound and the Christoffel transformation
formula give every derivative bound by induction. The convergence of
local coordinates then determines all derivative limits.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open StationaryEnds.Completion (Jet Rate)

namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g) (C : MetricConnection g) (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)

include C h hS

theorem switch_jet (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) (k : ℕ) :
    Jet (around x) Prod.snd k false (fun r => fderiv ℝ (D.switchMap r.1 i j)) := by
  let T := fun r : ℕ × E3 => D.switchMap r.1 i j
  have hs : ∀ᶠ r in around x, ContDiffAt ℝ ∞ (T r) r.2 :=
    (D.switch_eventually h hS i j hx).mono fun _ h' => h'.2.2
  have hd : ∀ᶠ r in around x, ContDiffAt ℝ ∞ (fderiv ℝ (T r)) r.2 :=
    hs.mono fun _ h' => h'.fderiv_right (by simp)
  have hb : Rate (around x) false (fun r => fderiv ℝ (T r) r.2) :=
    Rate.of_bound (by norm_num) (D.switch_first h hS i j hx)
  induction k with
  | zero =>
    rw [Jet]
    exact ⟨hd.mono fun _ h' => h'.of_le (by simp),hb,trivial⟩
  | succ k ih =>
    refine Jet.of_smooth_succ (hd.mono fun _ h' => h'.of_le (by simp)) hb ?_
    have ht := D.switch_tendsto h hS i j hx
    have ht' : Tendsto (fun r : ℕ × E3 => (r.1,T r r.2)) (around x)
        (around ((D.coord i ∘ D.f j) x)) := tendsto_fst.prodMk ht
    have ha := (D.coord_mem i hx.2).1
    have hu : Jet (around x) Prod.snd (k+1) false T :=
      Jet.of_smooth_succ (hs.mono fun _ h' => h'.of_le (by simp)) (moving_rate ht) ih
    have hi := (D.jet C.smooth i).connection_moving ha
      (D.positive i (ball_subset_closedBall ha)) ht' k
    have hj := (D.jet C.smooth j).connection_moving hx.1
      (D.positive j (ball_subset_closedBall hx.1))
      (N := Prod.fst) (u := Prod.snd) (L := around x) tendsto_id k
    have hv := hi.comp (x := Prod.snd) (f := T) hu.lower
    refine Jet.test fun a => Jet.test fun b => ?_
    apply ((ih.clm_apply ((hj.eval a).eval b)).sub
      ((hv.clm_apply (ih.eval a)).clm_apply (ih.eval b))).congr
    exact around_germ (Q := fun n y =>
      fderiv ℝ (D.switchMap n i j) y (MetricConnection.christoffel (D.forms n j) y a b) -
      MetricConnection.christoffel (D.forms n i) (D.switchMap n i j y)
        (fderiv ℝ (D.switchMap n i j) y a) (fderiv ℝ (D.switchMap n i j) y b) =
      fderiv ℝ (fderiv ℝ (D.switchMap n i j)) y a b)
      ((D.switch_second C h hS i j hx a b).mono fun _ h' => h'.symm)

theorem switch_limit (i j : Fin D.m) :
    JetLimit (fun n => D.switchMap n i j) (D.coord i ∘ D.f j) (D.overlap i j) := by
  refine ⟨D.overlap_open h hS i j,fun x hx => ?_,
    fun x hx => (D.switch_tendsto h hS i j hx).comp (around_const x)⟩
  have hs := (D.switch_eventually h hS i j hx).mono fun _ h' => h'.2.2
  apply BoundedJets.of_moving hs
  intro k
  have hv : Jet (around x) Prod.snd (k+1) false (fun r => D.switchMap r.1 i j) :=
    Jet.of_smooth_succ (hs.mono fun _ h' => h'.of_le (by simp))
      (moving_rate (D.switch_tendsto h hS i j hx)) (D.switch_jet C h hS i j hx k)
  exact hv.lower

theorem transition_smooth (i j : Fin D.m) {x : E3} (hx : x ∈ ball 0 8)
    (hz : D.f j x ∈ D.f i '' ball 0 8) :
    ContDiffAt ℝ ∞ (D.coord i ∘ D.f j) x :=
  (D.switch_limit C h hS i j).smooth.contDiffAt
    ((D.overlap_open h hS i j).mem_nhds ⟨hx,hz⟩)

theorem transition_metric (i j : Fin D.m) {x : E3} (hx : x ∈ ball 0 8)
    (hz : D.f j x ∈ D.f i '' ball 0 8) (a b : E3) :
    D.H j x a b = D.H i (D.coord i (D.f j x)) (fderiv ℝ (D.coord i ∘ D.f j) x a)
      (fderiv ℝ (D.coord i ∘ D.f j) x b) := by
  have hx' : x ∈ D.overlap i j := ⟨hx,hz⟩
  have ht := D.switch_tendsto h hS i j hx'
  have hd := (D.switch_limit C h hS i j).deriv.tendsto hx'
  have hi := ((D.jet C.smooth i).tendsto (D.coord_mem i hz).1).comp (tendsto_fst.prodMk ht)
  have hj := (D.jet C.smooth j).tendsto hx
  have h₁ := apply_limit (apply_limit hj (tendsto_const_nhds (x := a)))
    (tendsto_const_nhds (x := b))
  have h₂ := apply_limit (apply_limit hi (apply_limit hd (tendsto_const_nhds (x := a))))
    (apply_limit hd (tendsto_const_nhds (x := b)))
  let _ : (around x).NeBot := by unfold around; infer_instance
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [D.switch_regular h hS i j hx'] with r hr
  exact Chart.pulled_metric_change hr.1 hr.2.2.1 hr.2.2.2 a b

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
