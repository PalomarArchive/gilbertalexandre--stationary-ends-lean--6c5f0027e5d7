module

public import StationaryEnds.RiemannianAppendix.ExteriorPeriod

/-!
# Exterior isotropy at each individual torus

Select one collar using the normalized lift of its local ramp.
Multiply by an ambient bump supported past the place where one
phase is already constant. This gives a genuine compactly supported
Stokes calculation even for the unbounded complementary component.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Stokes.Region

variable {n : ℕ} (R : Region n) (i : Fin n)
variable {θ ψ : E3 → Circle} {v w : Row}

/-- The two exterior restrictions have zero determinant on any
one boundary component, regardless of the other boundary values. -/
theorem exterior_relation (hθ : R.Outside θ) (hψ : R.Outside ψ)
    (hv : (R.T i).Indices θ v) (hw : (R.T i).Indices ψ w) :
    det₂ v w = 0 := by
  obtain ⟨r,hr,hb⟩ := R.ball_bound
  obtain ⟨f,hf,he,hz⟩ := R.truncate hr hb hθ
  have hfi : (R.T i).Indices f v := by
    obtain ⟨a,ha⟩ := (R.T i).periods (hf.regular i)
    have he' : a = v := ha.agree hv (by
      intro z
      have hn := R.band_depth ((R.T i).slice_mem (left_mem_Icc.mpr zero_le_one) z)
      exact he _ (hn.2.trans (by norm_num)))
    exact he' ▸ ha
  obtain ⟨u,hu,hu₀,hu₁,hu'⟩ := R.exterior_cutoff i
  let b : ContDiffBump (0:E3) := ⟨r+3,r+4,by positivity,by linarith⟩
  let χ := fun x => b x * u x
  have hc : ContDiff ℝ 1 χ :=
    (b.contDiff (n := 1)).mul (hu.of_le (by norm_num))
  have hk : HasCompactSupport χ := b.hasCompactSupport.mul_right
  have hs (x : E3) (hx : x ∈ tsupport χ) : -2 < R.depth x := by
    by_contra! hm
    have hh : χ =ᶠ[𝓝 x] 0 := by
      filter_upwards [R.depth_continuous.continuousAt
        (gt_mem_nhds (show R.depth x < 0 by linarith))] with y hy
      have hu' : u y = 0 := hu₀ (R.depth_sign.mp (le_of_lt hy))
      simp [χ,hu']
    exact notMem_tsupport_iff_eventuallyEq.mpr hh hx
  obtain ⟨hi,h0⟩ := integral_vanishes hc hk (θ := f) (ψ := ψ)
    (fun x hx => hf _ (hs x hx)) (fun x hx => hψ _ (hs x hx))
  have near (x : E3) (hx : ‖x‖ ≤ r+2) : χ =ᶠ[𝓝 x] u := by
    have h : x ∈ ball (0:E3) b.rIn := by
      rw [mem_ball,dist_zero_right]
      change ‖x‖ < r+3
      linarith
    filter_upwards [b.eventuallyEq_one_of_mem_ball h] with y hy
    simp [χ,hy]
  have hp : (R.T i).Profile χ smoothTransition := by
    intro t ht z
    have hn := R.band_depth ((R.T i).slice_mem ht z)
    have hh := hb _ (hn.2.trans (by norm_num))
    have he' := near _ (show ‖(R.T i).slice t z‖ ≤ r+2 by linarith)
    exact (he'.comp_tendsto ((R.T i).smooth.continuous.continuousAt
      (x := join t z))).trans ((R.T i).profile hu₁ t ht z)
  have hoff : ∀ x ∉ (R.T i).band, integrand χ f ψ x = 0 := by
    intro x hx
    rcases le_or_gt ‖x‖ (r+2) with he'|he'
    · exact off ((near x he').fderiv_eq.trans (hu' x hx)) _ _
    simp [integrand,trilinear,triple,skew,hz x he']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    (R.T i).stokes hc hp (smoothTransition.contDiff (n := 1)) (hf.regular i) (hψ.regular i)
      hfi hw hi.integrableOn,
    smoothTransition.one_of_one_le le_rfl,smoothTransition.zero_of_nonpos le_rfl,
    sub_zero,one_mul] at h0
  exact_mod_cast h0

end Cut.Stokes.Region

end StationaryEnds.RiemannianAppendix
