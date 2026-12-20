module

public import StationaryEnds.RiemannianAppendix.RegionDepth

/-!
# Oriented Stokes identity on every compact piece

Sum the collar integrals of the actual angular differentials against
a single cutoff of the compact region. Its differential vanishes
off the disjoint collars. This proves the integral relation among
the restrictions without a homology hypothesis.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Stokes

theorem integral_vanishes {χ : E3 → ℝ} {θ ψ : E3 → Circle}
    (h : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hθ : ∀ x ∈ tsupport χ, SmoothAt θ x) (hψ : ∀ x ∈ tsupport χ, SmoothAt ψ x) :
    Integrable (integrand χ θ ψ) ∧ (∫ x, integrand χ θ ψ x) = 0 := by
  have ha : ∀ x ∈ tsupport χ, ClosedAt (differential θ) x := fun _ hx => (hθ _ hx).closedAt
  have hb : ∀ x ∈ tsupport χ, ClosedAt (differential ψ) x := fun _ hx => (hψ _ hx).closedAt
  exact ⟨integrable volume h hc ha hb (axes 0) (axes 1) (axes 2),
    zero volume h hc ha hb (axes 0) (axes 1) (axes 2)⟩

theorem off {χ : E3 → ℝ} {x : E3} (h : fderiv ℝ χ x = 0) (θ ψ : E3 → Circle) :
    integrand χ θ ψ x = 0 := by simp [integrand,trilinear,triple,h]

namespace Region

variable {n : ℕ} (R : Region n) {i : Fin n} {x : E3} {θ ψ : E3 → Circle}

def Inside (θ : E3 → Circle) : Prop := ∀ x, R.depth x < 2 → SmoothAt θ x

def Outside (θ : E3 → Circle) : Prop := ∀ x, -2 < R.depth x → SmoothAt θ x

def inc (t : ℝ) := 1 - smoothTransition t

def cutoff := inc ∘ R.depth

theorem inc_smooth : ContDiff ℝ 1 inc :=
  contDiff_const.sub (smoothTransition.contDiff (n := 1))

theorem inc_start {t : ℝ} (ht : t ≤ 0) : inc t = 1 := by
  rw [inc,smoothTransition.zero_of_nonpos ht,sub_zero]

theorem inc_end {t : ℝ} (ht : 1 ≤ t) : inc t = 0 := by
  rw [inc,smoothTransition.one_of_one_le ht,sub_self]

theorem cutoff_off (hx : R.depth x ∉ Icc 0 1) : ∃ c : ℝ, R.cutoff =ᶠ[𝓝 x] fun _ => c := by
  rcases not_and_or.mp hx with h|h
  · refine ⟨1,?_⟩
    filter_upwards [R.depth_continuous.continuousAt (gt_mem_nhds (lt_of_not_ge h))] with y hy
    exact inc_start (le_of_lt hy)
  refine ⟨0,?_⟩
  filter_upwards [R.depth_continuous.continuousAt (lt_mem_nhds (lt_of_not_ge h))] with y hy
  exact inc_end (le_of_lt hy)

theorem cutoff_smooth : ContDiff ℝ 1 R.cutoff := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : R.depth x ∈ Icc 0 1
  · have he := R.depth_smooth (show |R.depth x| < 3 by
      rw [abs_of_nonneg h.1]; linarith [h.2])
    exact inc_smooth.contDiffAt.comp x (he.of_le (by norm_num))
  obtain ⟨c,hc⟩ := R.cutoff_off h
  exact contDiffAt_const.congr_of_eventuallyEq hc

theorem cutoff_support : tsupport R.cutoff ⊆ {x | R.depth x ≤ 1} := by
  apply closure_minimal _ (isClosed_le R.depth_continuous continuous_const)
  intro x hx
  exact le_of_not_gt (fun h => (Function.mem_support.mp hx) (inc_end h.le))

theorem cutoff_compact : HasCompactSupport R.cutoff :=
  (R.compact_depth (by norm_num : (1:ℝ) < 3)).of_isClosed_subset
    (isClosed_tsupport _) R.cutoff_support

theorem cutoff_profile (i : Fin n) : (R.T i).Profile R.cutoff inc := by
  apply (R.T i).profile
  intro x hx
  rw [cutoff,Function.comp_apply,R.depth_zone hx]
  by_cases hh : |(R.T i).height x| ≤ 3
  · rw [clamp_eq hh]
  rcases le_total ((R.T i).height x) 0 with he|he
  · rw [inc_start (clamp_nonpos.mpr he),inc_start he]
  rw [abs_of_nonneg he] at hh
  rw [clamp,min_eq_left (le_of_not_ge hh),max_eq_right (by norm_num),
    inc_end (by norm_num),inc_end (by linarith)]

theorem Inside.regular {R : Region n} (h : R.Inside θ) (i : Fin n) :
    (R.T i).Regular θ := fun _ hx => h _ ((R.band_depth hx).2.trans_lt (by norm_num))

theorem Outside.regular {R : Region n} (h : R.Outside θ) (i : Fin n) :
    (R.T i).Regular θ := fun _ hx => h _ ((show (-2:ℝ) < 0 by norm_num).trans_le (R.band_depth hx).1)

theorem Inside.support {R : Region n} (h : R.Inside θ) :
    ∀ x ∈ tsupport R.cutoff, SmoothAt θ x :=
  fun _ hx => h _ ((show _ ≤ (1:ℝ) from R.cutoff_support hx).trans_lt (by norm_num))

theorem bands_disjoint :
    Pairwise fun i j => Disjoint (R.T i).band (R.T j).band :=
  fun _ _ h => (R.disjoint h).mono (Tube.band_subset _) (Tube.band_subset _)

theorem relation {v w : Fin n → Row} (hθ : R.Inside θ) (hψ : R.Inside ψ)
    (hv : ∀ i, (R.T i).Indices θ (v i)) (hw : ∀ i, (R.T i).Indices ψ (w i)) :
    ∑ i, det₂ (v i) (w i) = 0 := by
  obtain ⟨hi,hz⟩ := integral_vanishes R.cutoff_smooth R.cutoff_compact hθ.support hψ.support
  have he (i : Fin n) :
      (∫ x in (R.T i).band, integrand R.cutoff θ ψ x) = - (det₂ (v i) (w i) : ℝ) := by
    rw [(R.T i).stokes R.cutoff_smooth (R.cutoff_profile i) inc_smooth
      (hθ.regular i) (hψ.regular i) (hv i) (hw i) hi.integrableOn,
      inc_end le_rfl,inc_start le_rfl]
    ring
  have hoff : ∀ x ∉ ⋃ i, (R.T i).band, integrand R.cutoff θ ψ x = 0 := by
    intro x hx
    obtain ⟨c,hc⟩ := R.cutoff_off (show R.depth x ∉ Icc 0 1 from
      fun h => hx (mem_iUnion.mpr (R.belongs h)))
    exact off (by rw [hc.fderiv_eq,fderiv_const_apply]) _ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    integral_iUnion_fintype (fun i => (R.T i).band_measurable) R.bands_disjoint
      (fun _ => hi.integrableOn)] at hz
  simp only [he,Finset.sum_neg_distrib,neg_eq_zero] at hz
  exact_mod_cast hz

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
