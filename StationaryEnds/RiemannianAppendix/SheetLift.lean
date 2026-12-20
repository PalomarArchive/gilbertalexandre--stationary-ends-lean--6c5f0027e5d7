module

public import StationaryEnds.RiemannianAppendix.LogarithmCenter
/-!
# Changes of sheet in a normal lift

At two lifts of the same point, matching the initial velocities of the
geodesics to a variable endpoint gives a continuous change of sheet.
It preserves the projection on a fixed ball. Two such changes agreeing
at one point agree there throughout, by local injectivity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection BoundaryEvolution
open Cut.Kernel
open scoped ContDiff NNReal

variable {g : E3 → Bil3} {C : MetricConnection g} {ε a R : ℝ} {ψ : E3 → E3}

theorem chart_local_inj (hs : ContDiff ℝ ∞ ψ) {x : E3}
    (hi : Function.Injective (fderiv ℝ ψ x)) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ InjOn ψ U := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt ψ (L : E3 →L[ℝ] E3) x :=
    (hs.differentiable (by simp) x).hasFDerivAt
  have hf := hs.contDiffAt.hasStrictFDerivAt hd (by simp)
  let e := hf.toOpenPartialHomeomorph ψ
  exact ⟨e.source,e.open_source,hf.mem_toOpenPartialHomeomorph_source,e.injOn⟩

theorem diagonal {H : E3 → Bil3} {he : Threshold ε} {h : Near H ε}
    (F : Family (imposed he h)) (x : E3) :
    F.log (x,x) = 0 :=
  F.log_self (force_smooth he h) (he.2.2 _ h)
    (fun y => by change force H (y,0) = 0; simp [force]) x

private theorem inverse_log_continuous {B : C(E3 × E3,E3)} (F : Family B)
    (u : E3) (T : E3 → E3)
    (hc : Continuous fun z => F.log (u,T z)) : Continuous T := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) (δ/2) (half_pos hδ)
  refine ⟨r,hr,?_⟩
  intro y hy
  have h₁ := hh hy
  rw [dist_eq_norm] at h₁ ⊢
  have h₂ := F.remainder_delta u (T y) (T z)
  have h₃ : F.remainder u (T y) - F.remainder u (T z) =
      F.log (u,T y) - F.log (u,T z) - (T y - T z) := by
    unfold Family.remainder
    abel
  rw [h₃,norm_sub_rev] at h₂
  linarith [norm_le_norm_sub_add (T y - T z) (F.log (u,T y) - F.log (u,T z))]

private theorem near_velocity (he : Threshold ε) (h : Near (scaledPullback g (a*R) ψ) ε)
    {x u v w : E3} (hx : x ∈ centers) (hu : u ∈ centers) (hψ : ψ x = ψ u)
    (hv : fderiv ℝ ψ u w = fderiv ℝ ψ x v) : ‖w‖ ≤ 2 * ‖v‖ := by
  have h₁ := h.lower he.2.1 (centers_inside hu) w
  have h₂ := (abs_le.mp (quad_estimate ((h _ (centers_inside hx)).value.trans he.2.1) v)).2
  rw [scaledPullback_apply,hv,←hψ] at h₁
  rw [scaledPullback_apply] at h₂
  nlinarith [norm_nonneg v]

private theorem small_center {v : E3} (hv : ‖v‖ ≤ 1) : v ∈ centers := by
  rw [mem_ball,dist_zero_right]
  linarith

theorem change_sheet (P : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h))
    {x u : E3} (hx : ‖x‖ ≤ 1/10) (hu : ‖u‖ ≤ 1/10) (hψ : ψ x = ψ u) :
    ∃ T : E3 → E3, T x = u ∧ Function.Injective T ∧ Continuous T ∧
      (∀ z, ‖T z‖ ≤ ‖u‖ + 4 * (‖z‖ + ‖x‖)) ∧
      (∀ z, fderiv ℝ ψ u (F.log (u,T z)) = fderiv ℝ ψ x (F.log (x,z))) ∧
      ∀ z, ‖z‖ ≤ 1/10 → ψ (T z) = ψ z := by
  have hx' := small_center (v := x) (by linarith)
  have hu' := small_center (v := u) (by linarith)
  have hi := near_full he h u hu'
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ u).toLinearMap hi).toContinuousLinearEquiv
  choose T ht _ using fun z => F.surjects u (L.symm (fderiv ℝ ψ x (F.log (x,z))))
  have hv (z) : fderiv ℝ ψ u (F.log (u,T z)) = fderiv ℝ ψ x (F.log (x,z)) := by
    rw [ht]
    exact L.apply_symm_apply _
  have hb (z) : ‖T z‖ ≤ ‖u‖ + 4 * (‖z‖ + ‖x‖) := by
    have h₁ := F.log_lower (diagonal F) u (T z)
    have h₂ := F.log_upper (diagonal F) x z
    have h₃ := near_velocity he h hx' hu' hψ (hv z)
    linarith [norm_le_norm_sub_add (T z) u,norm_sub_le z x,norm_nonneg z,norm_nonneg x]
  refine ⟨T,?_,?_,?_,hb,hv,?_⟩
  · apply F.injective u
    change F.log (u,T x) = F.log (u,u)
    rw [ht,diagonal F,diagonal F,map_zero,map_zero]
  · intro z w heq
    apply F.injective x
    apply near_full he h x hx'
    change fderiv ℝ ψ x (F.log (x,z)) = fderiv ℝ ψ x (F.log (x,w))
    rw [←hv,←hv,heq]
  · apply inverse_log_continuous F u
    simp_rw [ht]
    have hh := F.smooth_log.continuous
    fun_prop
  · intro z hz
    have ht' : T z ∈ region := by rw [mem_closedBall,dist_zero_right]; linarith [hb z]
    have hz' : z ∈ region := by rw [mem_closedBall,dist_zero_right]; linarith
    rw [←lifted_log_eq P hR ha hs he h F u hu' _ ht', hv, ←hψ]
    exact lifted_log_eq P hR ha hs he h F x hx' z hz'

/-- Two changes of sheet with different starting lifts remain
different at every point of the small ball. -/
theorem sheet_unique (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε)
    {T U : E3 → E3} (ht : Continuous T) (hu : Continuous U)
    (hb : ∀ z, ‖z‖ ≤ 1/10 → ‖T z‖ ≤ 1)
    (hq : ∀ z, ‖z‖ ≤ 1/10 → ψ (T z) = ψ (U z))
    {z : E3} (hz : ‖z‖ ≤ 1/10) (heq : T z = U z) {x : E3} (hx : ‖x‖ ≤ 1/10) :
    T x = U x := by
  let K := closedBall (0:E3) (1/10)
  have hm (p : E3) : p ∈ K ↔ ‖p‖ ≤ 1/10 := by simp [K,mem_closedBall]
  let S : Set K := {p : K | T p = U p}
  have h₁ : Continuous fun p : K => T p := ht.comp continuous_subtype_val
  have h₂ : Continuous fun p : K => U p := hu.comp continuous_subtype_val
  have hS : IsClopen S := by
    refine ⟨isClosed_eq h₁ h₂,isOpen_iff_mem_nhds.mpr ?_⟩
    intro p hp
    have hp' := (hm p).mp p.2
    obtain ⟨V,hV,hy,hi⟩ := chart_local_inj hs (near_full he h _ (small_center (hb p hp')))
    have hy' : U p ∈ V := (show T p = U p from hp) ▸ hy
    filter_upwards [h₁.continuousAt.preimage_mem_nhds (hV.mem_nhds hy),
      h₂.continuousAt.preimage_mem_nhds (hV.mem_nhds hy')] with q hqt hqu
    exact hi hqt hqu (hq q ((hm q).mp q.2))
  have : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  have hall := hS.eq_univ ⟨⟨z,(hm z).mpr hz⟩,heq⟩
  exact show (⟨x,(hm x).mpr hx⟩ : K) ∈ S from hall.symm ▸ mem_univ _

theorem lift_fiber (P : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h))
    {x z : E3} (hx : ‖x‖ ≤ 1/10) (hz : ‖z‖ ≤ 1/10)
    {s : Finset E3} (hb : ∀ u ∈ s, ‖u‖ ≤ 1/10) (hψ : ∀ u ∈ s, ψ x = ψ u) :
    ∃ W : s → E3, Function.Injective W ∧ ∀ u, ‖W u‖ ≤ 1 ∧ ψ (W u) = ψ z := by
  choose T ht _ hc hn _ hq using fun u : s =>
    change_sheet P hR ha hs he h F hx (hb u u.2) (hψ u u.2)
  have h₁ (u : s) (w : E3) (hw : ‖w‖ ≤ 1/10) : ‖T u w‖ ≤ 1 := by
    linarith [hn u w,hb u u.2]
  refine ⟨fun u => T u z,?_,fun u => ⟨h₁ u z hz,hq u z hz⟩⟩
  intro u v huv
  have hh := sheet_unique hs he h (hc u) (hc v) (h₁ u)
    (fun w hw => (hq u w hw).trans (hq v w hw).symm) hz huv hx
  exact Subtype.ext ((ht u).symm.trans (hh.trans (ht v)))

/-- If a small fibre had a gap out to a radius 32 times larger, each
change of sheet at its logarithmic centre would permute the fibre.
Uniqueness of the centre then forces the change of sheet to be trivial. -/
theorem enlarge_fiber (P : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h))
    {r : ℝ} (hr : 32*r ≤ 1/10)
    {x u : E3} (hx : ‖x‖ ≤ r) (hu : ‖u‖ ≤ r) (hψ : ψ x = ψ u) (hne : x ≠ u)
    {s : Finset E3} (hs₀ : s.Nonempty) (hb : ∀ z ∈ s, ‖z‖ ≤ r)
    (hq : ∀ z ∈ s, ψ x = ψ z) :
    ∃ z : E3, z ∉ s ∧ ‖z‖ ≤ 32*r ∧ ψ x = ψ z := by
  have hr₀ := (norm_nonneg x).trans hx
  obtain ⟨c,hc,hcenter⟩ := F.center (diagonal F) s hs₀ hb
  have hc' : ‖c‖ ≤ 1/10 := by linarith
  have hx' : ‖x‖ ≤ 1/10 := by linarith
  obtain ⟨T,ht,_,htc,htb,_,htq⟩ :=
    change_sheet P hR ha hs he h F hx' (hu.trans (by linarith)) hψ
  have hct : c ≠ T c := by
    intro heq
    have hh := sheet_unique (U := id) hs he h htc continuous_id
      (fun z hz => by linarith [htb z]) htq hc' heq.symm hx'
    exact hne (hh.symm.trans ht)
  have htc' : ‖T c‖ ≤ 1/10 := by linarith [htb c]
  obtain ⟨U,_,hi,_,hub,huv,huq⟩ :=
    change_sheet P hR ha hs he h F hc' htc' (htq c hc').symm
  by_contra! hf
  have hm : MapsTo U (s:Set E3) s := by
    intro z hz
    have hz' := hb z hz
    by_contra hn
    exact hf (U z) hn (by linarith [hub z,htb c])
      ((hq z hz).trans (huq z (by linarith)).symm)
  have hb' := ((s.finite_toSet).injOn_iff_bijOn_of_mapsTo hm).mp hi.injOn
  have heq : ∑ z ∈ s, fderiv ℝ ψ c (F.log (c,z)) =
      ∑ z ∈ s, fderiv ℝ ψ (T c) (F.log (T c,z)) :=
    Finset.sum_nbij U (fun _ hz => hm hz) hi.injOn hb'.surjOn (fun z _ => (huv z).symm)
  rw [← map_sum,← map_sum,(hcenter c).mpr rfl,map_zero] at heq
  have hzero := near_full he h (T c) (small_center (by linarith))
    (heq.symm.trans (map_zero _).symm)
  exact hct ((hcenter _).mp hzero).symm

/-- The number of sheets on the fixed ball grows without bound as
the radius of the first self-intersection tends to zero. -/
theorem many_lifts (P : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h))
    {x u : E3} (hψ : ψ x = ψ u) (hne : x ≠ u)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10)
    (hx : ‖x‖ ≤ r / 32^n) (hu : ‖u‖ ≤ r / 32^n) :
    ∃ s : Finset E3, n < s.card ∧ (∀ z ∈ s, ‖z‖ ≤ r) ∧ ∀ z ∈ s, ψ x = ψ z := by
  classical
  induction n generalizing r with
  | zero => exact ⟨{x},by simp,by simpa using hx,by simp⟩
  | succ n ih =>
    have hdiv : r / 32^(n+1) = (r/32) / 32^n := by rw [pow_succ']; ring
    rw [hdiv] at hx hu
    have hr'' : r/32 ≤ 1/10 := by linarith
    obtain ⟨s,hn,hb,hq⟩ := ih (by positivity) hr'' hx hu
    have hs₀ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hn)
    have hc : r/32 / 32^n ≤ r/32 :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    obtain ⟨z,hz,hz',hzq⟩ := enlarge_fiber P hR ha hs he h F (by linarith)
      (hx.trans hc) (hu.trans hc) hψ hne hs₀ hb hq
    refine ⟨insert z s,by simpa [Finset.card_insert_of_notMem hz] using hn,?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · linarith
      · linarith [hb w hw]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact hzq
      · exact hq w hw

end StationaryEnds.RiemannianAppendix.Lift
