module

public import StationaryEnds.RiemannianAppendix.BlowdownRays

/-!
# First derivatives in the two angular directions

The metric data on a geodesic polar chart consist of radial arc length
and the angular Jacobi speed. Orthogonality will follow from the
distance-to-pole lower bound, including at the azimuthal seam.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ} {L : PolarLink Y K}

namespace PolarLink

structure ArcLength (L : PolarLink Y K) : Prop where
  meridian : ∀ φ ∈ azimuths, ∀ θ ∈ Icc 0 (L.cut φ), ∀ t ∈ Icc 0 (L.cut φ),
    dist (L.exp t φ) (L.exp θ φ) = |t-θ|
  azimuthal : ∀ φ ∈ azimuths, ∀ θ ∈ Ioo 0 (L.cut φ),
    Tendsto (fun z : ℝ => dist (L.exp θ (φ+z)) (L.exp θ φ) / |z|) (𝓝[≠] 0)
      (𝓝 (L.J φ θ))

lemma wrap (φ : ℝ) : ∃ ψ ∈ azimuths, cos φ = cos ψ ∧ sin φ = sin ψ := by
  have h : cos φ ^ 2 + sin φ ^ 2 = (1:ℝ) ^ 2 := by rw [add_comm,sin_sq_add_cos_sq,one_pow]
  simpa only [one_mul,azimuths] using azimuth zero_le_one h

lemma Minimizing.point_angles (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    L.point (sph t θ φ) = L.exp θ φ := by
  obtain ⟨ψ,hψ,hc,hs⟩ := wrap φ
  rw [hm.direction θ φ ψ hc hs,show sph t θ φ = sph t θ ψ by rw [sph,sph,hc,hs]]
  exact hm.point_sph hK ht hθ hψ

lemma Minimizing.distance_north (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    dist (L.exp θ φ) L.north = θ := by
  obtain ⟨ψ,hψ,hc,hs⟩ := wrap φ
  rw [hm.direction θ φ ψ hc hs]
  exact hm.radial ψ hψ θ (by rwa [L.cut_eq_pi hK hψ])

end PolarLink

def tracePath (t θ φ a b c z : ℝ) :=
  sph (t + z*a) (θ + z*b) (φ + z*c)

lemma trace_zero (t θ φ a b c : ℝ) :
    tracePath t θ φ a b c 0 = sph t θ φ := by simp [tracePath]

lemma trace_deriv (t θ φ a b c : ℝ) :
    HasDerivAt (tracePath t θ φ a b c) (frame θ φ a (t*b) (t*c)) 0 := by
  have h (u v : ℝ) : HasDerivAt (fun z : ℝ => u + z*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add u
  have h₁ := h t a
  have h₂ := h θ b
  have h₃ := h φ c
  have he := hasDerivAt_sv
    (h₁.mul (h₂.sin.mul h₃.cos)) (h₁.mul (h₂.sin.mul h₃.sin)) (h₁.mul h₂.cos)
  convert he using 1
  · rfl
  ext i
  fin_cases i <;> simp [frame,sph,sphT,sphP] <;> ring

def angularRate (L : PolarLink Y K) (θ φ b c z : ℝ) :=
  (dist (L.exp (θ+z*b) (φ+z*c)) (L.exp θ φ) / |z|)^2

lemma polar_interior {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (b : ℝ) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), θ+z*b ∈ Icc 0 π := by
  have h : Continuous (fun z : ℝ => θ+z*b) := by fun_prop
  exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (Icc_mem_nhds (by simpa using hθ.1) (by simpa using hθ.2))

variable {θ φ : ℝ}

lemma rate_lower (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    (hθ : θ ∈ Ioo 0 π) (φ b c : ℝ) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), b^2 ≤ angularRate L θ φ b c z := by
  filter_upwards [polar_interior hθ b,eventually_mem_nhdsWithin] with z hz hne
  have h := abs_dist_sub_le (L.exp (θ+z*b) (φ+z*c)) (L.exp θ φ) L.north
  rw [hm.distance_north hK hz,hm.distance_north hK (Ioo_subset_Icc_self hθ),
    add_sub_cancel_left,abs_mul] at h
  have hq := (le_div_iff₀ (abs_pos.mpr (show z ≠ 0 from hne))).mpr
    ((mul_comm _ _).le.trans h)
  simpa only [sq_abs,angularRate] using pow_le_pow_left₀ (abs_nonneg _) hq 2

lemma rate_meridian (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hφ : φ ∈ azimuths) (hθ : θ ∈ Ioo 0 π) (b : ℝ) :
    Tendsto (angularRate L θ φ b 0) (𝓝[≠] 0) (𝓝 (b^2)) := by
  have hh : θ ∈ Icc 0 (L.cut φ) := by rw [L.cut_eq_pi hK hφ]; exact Ioo_subset_Icc_self hθ
  apply tendsto_const_nhds.congr'
  filter_upwards [polar_interior hθ b,eventually_mem_nhdsWithin] with z hz hne
  have hz' : θ+z*b ∈ Icc 0 (L.cut φ) := by rwa [L.cut_eq_pi hK hφ]
  rw [angularRate,mul_zero,add_zero,ha.meridian φ hφ _ hh _ hz',
    add_sub_cancel_left,abs_mul,mul_div_cancel_left₀ _ (abs_ne_zero.mpr (show z ≠ 0 from hne)),sq_abs]

lemma rate_angular (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (hφ : φ ∈ azimuths) (hθ : θ ∈ Ioo 0 π) :
    Tendsto (angularRate L θ φ 0 1) (𝓝[≠] 0) (𝓝 (sin θ ^ 2)) := by
  have hh : θ ∈ Ioo 0 (L.cut φ) := by rwa [L.cut_eq_pi hK hφ]
  have hr := (ha.azimuthal φ hφ θ hh).pow 2
  rw [L.sine hK hh.1.le hh.2] at hr
  unfold angularRate
  simpa using hr

/-- A first-order normal-coordinate expression for the angular distance.
At regular points this follows from any local smooth development. -/
structure AngleLift (L : PolarLink Y K) (x : E3) (f : E3 → E3) : Prop where
  zero : f x = 0
  diff : DifferentiableAt ℝ f x
  radial : ∀ᶠ z in 𝓝 x, ‖z‖ = ‖x‖ * (1+(split (f z)).1)
  transverse : ∀ᶠ z in 𝓝 x, dist (L.point z) (L.point x) = ‖(split (f z)).2‖

theorem AngleLift.rate {t : ℝ} {f : E3 → E3} (hf : AngleLift L (sph t θ φ) f)
    (hm : L.Minimizing) (hK : ∀ y, K y = 1) (hθ : θ ∈ Ioo 0 π)
    (ht : 0 < t) (a b c : ℝ) :
    Tendsto (angularRate L θ φ b c) (𝓝[≠] 0)
      (𝓝 (‖fderiv ℝ f (sph t θ φ) (frame θ φ a (t*b) (t*c))‖^2 - (a/t)^2)) := by
  let γ := tracePath t θ φ a b c
  have h0 : γ 0 = sph t θ φ := trace_zero _ _ _ _ _ _
  have hd := trace_deriv t θ φ a b c
  have hd' : HasFDerivAt f (fderiv ℝ f (sph t θ φ)) (γ 0) := by
    rw [h0]
    exact hf.diff.hasFDerivAt
  have hr := ((hd'.comp_hasDerivAt 0 hd).tendsto_slope.norm.pow 2).sub_const ((a/t)^2)
  have hh : Tendsto γ (𝓝[≠] 0) (𝓝 (sph t θ φ)) := by
    rw [← h0]
    exact hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ z in 𝓝[≠] (0:ℝ), 0 < t + z*a :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto _).mono_left
      nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by simpa using ht))
  apply hr.congr'
  filter_upwards [hh.eventually hf.radial,hh.eventually hf.transverse,hu,
    polar_interior hθ b,eventually_mem_nhdsWithin] with z hz hz' hzt hθ' hne
  change z ≠ 0 at hne
  have hnorm : ‖γ z‖ = t + z*a := norm_sph hzt _ _
  rw [hnorm,norm_sph ht] at hz
  have ha : (split (f (γ z))).1 = z*a/t := by
    rw [eq_div_iff ht.ne']
    linarith
  have hpoint : L.point (γ z) = L.exp (θ+z*b) (φ+z*c) := hm.point_angles hK hzt hθ' _
  rw [hpoint,hm.point_angles hK ht (Ioo_subset_Icc_self hθ) φ] at hz'
  change ‖slope (f ∘ γ) 0 z‖^2 - (a/t)^2 = _
  rw [slope_def_module,sub_zero,Function.comp_apply,Function.comp_apply,h0,hf.zero,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_inv,mul_pow,inv_pow,sq_abs,split_norm,ha,
    angularRate,hz',div_pow _ |z|,sq_abs]
  field_simp
  ring

end StationaryEnds.RiemannianAppendix.Blowdown
