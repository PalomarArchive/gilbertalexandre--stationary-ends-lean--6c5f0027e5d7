module

public import StationaryEnds.VacuumEnd.ChargeInvariance

/-!
# Stationarity and charged sections under a product change of chart

A spatial map followed by a change of time section commutes with
translations along the stationary field. The calculation includes a
constant renormalization of the clock. The actual pullback metric
therefore has the same complete-slice fluxes as a radial lift if they
agree on a product tail.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open SectionChange Marked Punctured

namespace ADM

theorem tendsto_event (t : ℝ) : Tendsto (event t) infinity atEnd := by
  rw [atEnd,tendsto_comap_iff]
  simpa only [Function.comp_def,space_eq,spat_event,WithLp.toLp_ofLp] using!
    (tendsto_id : Tendsto (fun y => y) infinity infinity)

theorem StationaryFalloff.congr {m t : ℝ} {g h : SpaceTime}
    (hg : StationaryFalloff m g t) (he : g =ᶠ[atEnd] h)
    (hs : ∀ p, h p = h (event t (toLpL (spat p)))) : StationaryFalloff m h t := by
  have hk := (tendsto_event t).eventually he
  refine ⟨hs,?_,hg.time.congr ?_,fun j => (hg.mixed j).congr ?_,
    fun i j => (hg.space i j).congr ?_⟩
  · filter_upwards [hk,hg.symmetric] with y hy h'
    rw [← hy]
    exact h'
  · filter_upwards [hk] with y hy
    rw [hy]
  · filter_upwards [hk] with y hy
    rw [hy]
  · filter_upwards [hk] with y hy
    simp only [slice_apply,hy]

/-- Equivariance for the entire one-parameter group of time translations. -/
def TimeAffine (F : Transform) (c : ℝ) : Prop :=
  ∀ (p : Event) (a : ℝ), F (p + a • vector) = F p + (c * a) • vector

variable {F G : Transform} {c d : ℝ}

theorem spat_translate (p : Event) (a : ℝ) : spat (p + a • vector) = spat p := by
  rw [← spatL_apply,map_add,map_smul,vector,spatL_single_zero,smul_zero,add_zero,spatL_apply]

theorem TimeAffine.comp (hF : TimeAffine F c) (hG : TimeAffine G d) :
    TimeAffine (F ∘ G) (c * d) := by
  intro p a
  rw [Function.comp_apply,Function.comp_apply,hG,hF,mul_assoc]

theorem change_affine (f : E3 → ℝ) : TimeAffine (change f) 1 := by
  intro p a
  simp only [change,map_add,map_smul,space_zero,smul_zero,add_zero,one_mul]
  rw [add_right_comm]

theorem rise_affine (Y : Maps) : TimeAffine (rise Y) 1 := by
  intro p a
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [zero_rise,Pi.add_apply,Pi.add_apply,zero_rise,one_mul]
  | succ i =>
    change spat (rise Y (p + a • vector)) i = spat (rise Y p + (1*a) • vector) i
    rw [spat_translate,spat_rise,spat_translate,spat_rise]

theorem TimeAffine.jacobian (hF : TimeAffine F c) (p : Event) (a : ℝ) :
    jacMat F (p + a • vector) = jacMat F p := by
  ext i j
  change fderiv ℝ (fun q => F q i) (p + a • vector) _ =
    fderiv ℝ (fun q => F q i) p _
  rw [← fderiv_comp_add_right]
  rw [show (fun q => F (q + a • vector) i) =
      (fun q => F q i + ((c*a) • vector) i) by funext q; rw [hF]; rfl, fderiv_add_const]

theorem TimeAffine.stationary (hF : TimeAffine F c) (V : Space → ℝ)
    (α : Space → Space) (γ : SectionChange.Metric) (t : ℝ) (p : Event) :
    pullMetric F (stat4 V α γ) p = pullMetric F (stat4 V α γ) (event t (toLpL (spat p))) := by
  have he : event t (toLpL (spat p)) = p + (t - p 0) • vector := by
    ext i
    cases i using Fin.cases <;> simp [event,toLpL_apply,spat,vector]
  rw [he,pullMetric,pullMetric,hF.jacobian,hF,stat4,stat4,spat_translate]

theorem TimeAffine.integrable (hF : TimeAffine F c) {V : Space → ℝ}
    {α : Space → Space} {γ : SectionChange.Metric} {D : Representative}
    (he : pullMetric F (stat4 V α γ) =ᶠ[atEnd] D.metric) (hα : Scaled 2 D.α) :
    IntegrableCharges (D.moments.1 0 Fin.elim0) (pullMetric F (stat4 V α γ)) :=
  integrable_charges fun t => (D.charge_falloff hα t).congr he.symm (hF.stationary V α γ t)

end ADM

namespace Punctured

variable {g h : Spacetime} {F G H : Transform}

theorem Link.replace_forward (T : Link atEnd atEnd g h F G) (he : F =ᶠ[atEnd] H) :
    Link atEnd atEnd g h H G := by
  refine ⟨T.sends.congr' he,T.returns,?_,?_,?_,T.inv,?_,?_⟩
  · filter_upwards [he,T.left] with p hp hq
    rwa [Function.comp_apply,← hp]
  · filter_upwards [T.returns.eventually he,T.right] with p hp hq
    rwa [Function.comp_apply,← hp]
  · filter_upwards [outer_stable he,T.smooth] with p hp hq
    exact hq.congr_of_eventuallyEq (EventuallyEq.symm hp)
  · filter_upwards [outer_stable he,T.time] with p hp hq
    rwa [← (show F =ᶠ[𝓝 p] H from hp).fderiv_eq]
  · filter_upwards [outer_stable he,T.diff,T.metric] with p hp hq hr
    exact (pull_congr hp hq h).symm.trans hr

theorem link_change {R : ℝ} {f : E3 → ℝ} (hR : 0 < R)
    (hf : SectionChange.Isometry R g h (change f) (change (-f))) :
    Link atEnd atEnd g h (change f) (change (-f)) ∧ Oriented atEnd (change f) := by
  refine ⟨⟨section_tendsto _,section_tendsto _,Eventually.of_forall (inv_change f),
    Eventually.of_forall (change_inv f),?_,?_,eventually_tail.mpr ⟨R,hR,hf.time⟩,
    eventually_tail.mpr ⟨R,hR,hf.metric⟩⟩,?_⟩
  · exact eventually_tail.mpr ⟨R,hR,fun _ hp =>
      hf.smooth.contDiffAt ((tail_open R).mem_nhds hp)⟩
  · exact eventually_tail.mpr ⟨R,hR,fun _ hp =>
      hf.inverse_smooth.contDiffAt ((tail_open R).mem_nhds hp)⟩
  · exact eventually_tail.mpr ⟨R,hR,fun p hp => by rw [hf.orientation p hp]; exact one_pos⟩

theorem Link.charged_section {D : Representative} {V : Space → ℝ}
    {α : Space → Space} {γ : SectionChange.Metric}
    (T : Link atEnd atEnd D.metric (stat4 V α γ) F G) (hc : ADM.TimeAffine F 1) :
    ∃ (f : E3 → ℝ) (R : ℝ) (E : Representative), 0 < R ∧ ContDiffOn ℝ ∞ f (exterior R) ∧
      E.moments = D.moments ∧ ADM.Scaled 2 E.α ∧ Oriented atEnd (change f) ∧
      Link atEnd atEnd E.metric (stat4 V α γ) (F ∘ change f) (change (-f) ∘ G) ∧
      ADM.IntegrableCharges (D.moments.1 0 Fin.elim0)
        (pullMetric (F ∘ change f) (stat4 V α γ)) := by
  obtain ⟨E,he,hα⟩ := D.decaying
  have hm := Representative.equivalent_iff.mp he
  obtain ⟨R,hr,f,hf,hg⟩ := he
  obtain ⟨L,ho⟩ := link_change hr hg
  have U := L.compose T
  refine ⟨f,R,E,hr,hf,hm,hα,ho,U,?_⟩
  rw [← hm]
  exact (hc.comp (ADM.change_affine f)).integrable U.metric hα

end Punctured

end StationaryEnds
