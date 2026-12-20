module

public import StationaryEnds.RiemannianAppendix.SmoothAverage
public import StationaryEnds.RiemannianAppendix.CutFlow
public import StationaryEnds.RiemannianAppendix.SmoothFlow

/-!
# The flow of the cut levels

The compact regular strip admits a smooth extension of the normalized
gradient with compact support. The global flow moves the level at
unit speed everywhere in the strip. Its differential is the one used
in the collar change of variables.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}

structure GradientFlow (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (T : RegularCut o R a D w) where
  V : E3 → E3
  smooth : ContDiff ℝ ∞ V
  Y : Evolutions.FullFlow V
  agree : ∀ x ∈ T.strip Φ, V =ᶠ[𝓝 x] C.normalized (T.pull Φ)
  regular : ∀ x ∈ T.strip Φ, ContDiffAt ℝ ∞ (T.pull Φ) x
  grad : ∀ x ∈ T.strip Φ, T.q (Φ x) = R * Real.sqrt (C.gradientSq (T.pull Φ) x)
  positive : ∀ x ∈ T.strip Φ, 0 < C.gradientSq (T.pull Φ) x
  q_positive : ∀ x ∈ T.strip Φ, 0 < T.q (Φ x)


/-- A cutoff identically one in a neighborhood of the whole strip.
This preserves the covariant derivative there as well. -/
theorem SmoothAverage.flow [BorelSpace X] [ProperSpace X]
    (h : SmoothAverage C Φ T.toSmoothing) (hR : 0 < R) (hw : 0 < w)
    (hw' : w ≤ 1) (hD : 0 < D) : Nonempty (GradientFlow C Φ T) := by
  let U := {x | R < dist (Φ x) o ∧ dist (Φ x) o < 2 * R ∧
    0 < C.gradientSq (T.pull Φ) x}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨hl,hu,hp⟩ := hx
    have hc : Continuous (fun y => dist (Φ y) o) := Φ.continuous.dist continuous_const
    have hg := (C.gradientSq_smooth (h.pull_smooth hl.le hu)).continuousAt
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hl),
      (hc.tendsto x).eventually (gt_mem_nhds hu),hg.tendsto.eventually (lt_mem_nhds hp)]
      with y hy hy' hy''
    exact ⟨hy,hy',hy''⟩
  have hs : T.strip Φ ⊆ U := fun x hx =>
    ⟨(T.strip_annulus hR hw' hx).1,(T.strip_annulus hR hw' hx).2,h.band_pos hR hw' hw hD hx⟩
  obtain ⟨A,ha,hta,hau,hac⟩ := exists_open_between_and_isCompact_closure
    (T.strip_compact hR hw' Φ) hU hs
  obtain ⟨B,hb,hab,hbu,hbc⟩ := exists_open_between_and_isCompact_closure hac hU hau


  obtain ⟨χ,hχ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hb isClosed_closure hab
  have hk : HasCompactSupport χ := by rwa [HasCompactSupport,tsupport,hsupp]
  let V := χ • C.normalized (T.pull Φ)
  have hv : ContDiff ℝ ∞ V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure B
    · obtain ⟨hl,hu,hp⟩ := hbu hx
      exact hχ.contDiffAt.smul (C.normalized_smooth (h.pull_smooth hl.le hu) hp)
    have he : V =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hn : y ∉ Function.support χ := by rw [hsupp]; exact fun h => hy (subset_closure h)
      simp [V,Function.notMem_support.mp hn]
    exact contDiffAt_const.congr_of_eventuallyEq he
  obtain ⟨Y⟩ := Evolutions.smooth_flow_of_compact hv hk.smul_right
  refine ⟨⟨V,hv,Y,?_,fun _ => h.band_smooth hR hw',fun _ => h.band_grad hR hw',
    fun _ => h.band_pos hR hw' hw hD,fun _ => T.q_pos hw hD⟩⟩
  intro x hx
  filter_upwards [ha.mem_nhds (hta hx)] with y hy
  simp [V,(hone y).mp (subset_closure hy)]

namespace GradientFlow

variable (F : GradientFlow C Φ T)

def H (s : ℝ) (x : X) := Φ (F.Y.map (Φ.symm x,s))


theorem speed {x : E3} (hx : x ∈ T.strip Φ) :
    HasDerivAt (fun s => T.pull Φ (F.Y.map (x,s))) 1 0 := by
  have hp : ContDiffAt ℝ ∞ (T.pull Φ) (F.Y.map (x,0)) := by
    rw [F.Y.zero]
    exact F.regular x hx
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (F.Y.solve x 0)
  simpa only [Function.comp_def,F.Y.zero,(F.agree x hx).eq_of_nhds,
    C.normalized_speed (F.positive x hx)] using hd

def toFlow : Flow T where
  H := F.H
  cont := Φ.continuous.comp (F.Y.smooth.continuous.comp
    ((Φ.symm.continuous.comp continuous_snd).prodMk continuous_fst))
  zero x := by simp [H,F.Y.zero]
  add s t x := by simp [H,F.Y.compose F.smooth,add_comm]
  speed x hx := by
    have hh : Φ.symm x ∈ T.strip Φ := by simpa [RegularCut.strip,RegularCut.pull]
    have hp := F.q_positive _ hh
    rw [Φ.apply_symm_apply] at hp
    rw [div_self (pow_ne_zero 2 hp.ne')]
    exact F.speed hh

end GradientFlow
end Cut

end StationaryEnds.RiemannianAppendix
