module

public import StationaryEnds.RiemannianAppendix.BlowdownPoles

/-!
# Smooth angular change away from the poles

The differential in spherical coordinates is onto along every regular
meridian. Its local inverse and smoothness of the angular exponential
supply the transition to the centered normal disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def coord (t θ φ : ℝ) (u : E3) := sph (t+u 0) (θ+u 1) (φ+u 2)

lemma coord_zero (t θ φ : ℝ) : coord t θ φ 0 = sph t θ φ := by simp [coord]

lemma coord_smooth (t θ φ : ℝ) : ContDiff ℝ ω (coord t θ φ) := by
  rw [contDiff_piLp 2]
  intro i
  fin_cases i <;> simp [coord,sph,sv] <;> fun_prop

lemma coord_surj {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    Function.Surjective (fderiv ℝ (coord t θ φ) 0) := by
  intro v
  obtain ⟨a,b,c,hv⟩ := frame_surjective hθ φ v
  let w := sv a (b/t) (c/t)
  have hd := ((coord_smooth t θ φ).differentiable (by simp)
    (0:E3)).hasFDerivAt
  have hw : HasDerivAt (fun r : ℝ => r • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hh : HasFDerivAt (coord t θ φ) (fderiv ℝ (coord t θ φ) 0) ((0:ℝ) • w) := by
    rw [zero_smul]
    exact hd
  have hu := hh.comp_hasDerivAt 0 hw
  have he : (coord t θ φ ∘ (fun r : ℝ => r • w)) = tracePath t θ φ a (b/t) (c/t) := by
    funext r
    simp [coord,w,tracePath]
  rw [he] at hu
  refine ⟨w,?_⟩
  have h := hu.unique (trace_deriv t θ φ a (b/t) (c/t))
  rwa [mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',← hv] at h

lemma coord_inverse {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    ∃ a : E3 → E3, a (sph t θ φ) = 0 ∧ ContDiffAt ℝ ω a (sph t θ φ) ∧
      ∀ᶠ x in 𝓝 (sph t θ φ), coord t θ φ (a x) = x ∧
        0 < t + a x 0 ∧ θ + a x 1 ∈ Ioo 0 π := by
  let D := (fderiv ℝ (coord t θ φ) 0).toLinearMap
  have hd : Function.Surjective D := coord_surj ht hθ φ
  let A := (LinearEquiv.ofBijective D
    ⟨LinearMap.injective_iff_surjective.mpr hd,hd⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt (coord t θ φ) A.toContinuousLinearMap 0 :=
    ((coord_smooth t θ φ).differentiable (by simp) 0).hasFDerivAt
  have hc := (coord_smooth t θ φ).contDiffAt (x := 0)
  let a := hc.localInverse hd' (by simp)
  have h₀ : a (sph t θ φ) = 0 := by
    rw [← coord_zero]
    exact hc.localInverse_apply_image hd' (by simp)
  have ha : ContDiffAt ℝ ω a (sph t θ φ) := by
    rw [← coord_zero]
    exact hc.to_localInverse hd' (by simp)
  have h₁ : ∀ᶠ x in 𝓝 (sph t θ φ), coord t θ φ (a x) = x := by
    rw [← coord_zero]
    exact (hc.hasStrictFDerivAt hd' (by simp)).eventually_right_inverse
  have hh (c : ℝ) (i : Fin 3) :
      Tendsto (fun x => c + a x i) (𝓝 (sph t θ φ)) (𝓝 c) := by
    have hg : Continuous (fun y : E3 => c + y i) := by fun_prop
    simpa only [Function.comp_def,h₀,PiLp.zero_apply,add_zero] using
      ((hg.tendsto _).comp ha.continuousAt.tendsto)
  exact ⟨a,h₀,ha,h₁.and (((hh t 0).eventually (lt_mem_nhds ht)).and
    ((hh θ 1).eventually (Ioo_mem_nhds hθ.1 hθ.2)))⟩

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ} {L : PolarLink Y K} {e : Y → Plane → Y}

def CenteredTransition (L : PolarLink Y K) (e : Y → Plane → Y) (x : E3) :=
  ∃ b : E3 → Plane, b x = 0 ∧ (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z) ∧
    ∀ᶠ z in 𝓝 x, L.point z = e (L.point x) (b z)

lemma PolarAtlas.regular (h : PolarAtlas L e) (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    CenteredTransition L e (sph t θ φ) := by
  obtain ⟨a,h₀,ha,hh⟩ := coord_inverse ht hθ φ
  obtain ⟨c,hc,hs⟩ := h.smooth θ φ
  have hlim : Tendsto a (𝓝 (sph t θ φ)) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  refine ⟨c ∘ a,by rw [Function.comp_apply,h₀,hc],?_,?_⟩
  · filter_upwards [hlim.eventually hs,ha.eventually (by simp)] with z hz hd
    exact hz.1.comp z (hd.of_le le_top)
  filter_upwards [hlim.eventually hs,hh] with z hz hz'
  rw [hm.point_angles hK ht (Ioo_subset_Icc_self hθ) φ,Function.comp_apply,← hz.2]
  exact (congrArg L.point hz'.1.symm).trans
    (hm.point_angles hK hz'.2.1 (Ioo_subset_Icc_self hz'.2.2) _)

end StationaryEnds.RiemannianAppendix.Blowdown
