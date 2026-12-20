module

public import StationaryEnds.RiemannianAppendix.GeodesicsAndComparison

/-!
# A lower volume bound on ends foliated by geodesic spheres

In coordinates `(t, θ, φ)` consider the coframe
`dt, A dθ + B dφ, C dφ`. Its volume density is `A C`. Only two curvature bounds
are used, `Ric(∂t, ∂t) ≥ 0` and `sec(TS²) ≤ κ/t²`. The shape and curvature
expressions below use the entries of this coframe. The angular connection
satisfies Cartan's two equations, the longitude seam condition and the polar
boundary conditions. Integrating its curl gives `4π`. Radial comparison then
bounds this integral above by `(κ+1) area(t)/(t-r₀)²`.

This is a no-cut-locus case of Theorem 16. It does not cover distance spheres
which cease to be smooth or change topology.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open MeasureTheory Set Filter Topology Real

/-- Coframe and its radial derivatives, together with the angular connection
and its two derivatives appearing in the curvature form. The indices are in
the order `t, θ, φ`. -/
structure SphereCoframe where
  A : ℝ → ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ → ℝ
  C : ℝ → ℝ → ℝ → ℝ
  At : ℝ → ℝ → ℝ → ℝ
  Bt : ℝ → ℝ → ℝ → ℝ
  Ct : ℝ → ℝ → ℝ → ℝ
  Att : ℝ → ℝ → ℝ → ℝ
  Ctt : ℝ → ℝ → ℝ → ℝ
  ωθ : ℝ → ℝ → ℝ → ℝ
  ωφ : ℝ → ℝ → ℝ → ℝ
  ωθφ : ℝ → ℝ → ℝ → ℝ
  ωφθ : ℝ → ℝ → ℝ → ℝ

namespace SphereCoframe

variable (g : SphereCoframe)

/-- Angular area density `√det(g|TS²)`. -/
def J (t θ φ : ℝ) : ℝ := g.A t θ φ * g.C t θ φ

/-- Diagonal and off-diagonal entries of the second fundamental form in the
orthonormal frame, i.e. the symmetric part of `E' E⁻¹` for the angular coframe. -/
def a (t θ φ : ℝ) : ℝ := g.At t θ φ / g.A t θ φ
def b (t θ φ : ℝ) : ℝ := (g.Bt t θ φ - g.a t θ φ * g.B t θ φ) / (2 * g.C t θ φ)
def c (t θ φ : ℝ) : ℝ := g.Ct t θ φ / g.C t θ φ

def H (t θ φ : ℝ) : ℝ := g.a t θ φ + g.c t θ φ

def dH (t θ φ : ℝ) : ℝ :=
  g.Att t θ φ / g.A t θ φ - g.a t θ φ ^ 2 + (g.Ctt t θ φ / g.C t θ φ - g.c t θ φ ^ 2)

/-- The `tt` component of the Ricci tensor. -/
def ric (t θ φ : ℝ) : ℝ :=
  -(g.Att t θ φ / g.A t θ φ + g.Ctt t θ φ / g.C t θ φ + 2 * g.b t θ φ ^ 2)

/-- Ambient sectional curvature of the plane tangent to a distance sphere. -/
def sec (t θ φ : ℝ) : ℝ :=
  (g.ωθφ t θ φ - g.ωφθ t θ φ) / g.J t θ φ -
    (g.a t θ φ * g.c t θ φ - g.b t θ φ ^ 2)

/-- Regularity and curvature assumptions on an exterior geodesic coframe.
Continuous extensions of the density factors at the seams suffice. -/
structure Regular (r₀ κ : ℝ) : Prop where
  hr : 0 ≤ r₀
  hκ : 0 ≤ κ
  hA : Continuous (fun p : ℝ × ℝ × ℝ => g.A p.1 p.2.1 p.2.2)
  hC : Continuous (fun p : ℝ × ℝ × ℝ => g.C p.1 p.2.1 p.2.2)
  pos : ∀ t > r₀, ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π), 0 < g.A t θ φ ∧ 0 < g.C t θ φ
  radial : ∀ t > r₀, ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π),
    HasDerivAt (fun s => g.A s θ φ) (g.At t θ φ) t ∧
    HasDerivAt (fun s => g.B s θ φ) (g.Bt t θ φ) t ∧
    HasDerivAt (fun s => g.C s θ φ) (g.Ct t θ φ) t ∧
    HasDerivAt (fun s => g.At s θ φ) (g.Att t θ φ) t ∧
    HasDerivAt (fun s => g.Ct s θ φ) (g.Ctt t θ φ) t
  cartan : ∀ t > r₀, ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π), ∃ D : ℝ,
    HasDerivAt (g.A t θ) D φ ∧
    HasDerivAt (fun x => g.B t x φ) (D + g.ωθ t θ φ * g.C t θ φ) θ ∧
    HasDerivAt (fun x => g.C t x φ) (g.ωφ t θ φ * g.A t θ φ - g.ωθ t θ φ * g.B t θ φ) θ
  angular : ∀ t > r₀, ∀ θ φ,
    HasDerivAt (g.ωθ t θ) (g.ωθφ t θ φ) φ ∧
    HasDerivAt (fun x => g.ωφ t x φ) (g.ωφθ t θ φ) θ
  curl_cont : ∀ t > r₀, Continuous (Function.uncurry (g.ωθφ t)) ∧
    Continuous (Function.uncurry (g.ωφθ t))
  seam : ∀ t > r₀, ∀ θ, g.ωθ t θ (2 * π) = g.ωθ t θ 0
  poles : ∀ t > r₀, ∀ φ, g.ωφ t 0 φ = 1 ∧ g.ωφ t π φ = -1
  ric_bound : ∀ t > r₀, ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π), 0 ≤ g.ric t θ φ
  sec_bound : ∀ t > r₀, ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π), g.sec t θ φ ≤ κ / t ^ 2

/-- Angular integral with the density included in the integrand. -/
def sky (f : ℝ → ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, f θ φ

def area (t : ℝ) : ℝ := sky (g.J t)

def ballVol (r₀ V₀ R : ℝ) : ℝ := V₀ + ∫ t in r₀..R, g.area t

variable {g : SphereCoframe} {r₀ κ : ℝ}

private theorem sky_mono {f h : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hh : Continuous h.uncurry)
    (hfh : ∀ θ ∈ Ioo 0 π, ∀ φ ∈ Ioo 0 (2 * π), f θ φ ≤ h θ φ) : sky f ≤ sky h := by
  refine intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh _ _).intervalIntegrable _ _)
    ?_
  intro θ hθ
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
    ((hf.uncurry_left θ).intervalIntegrable _ _) ((hh.uncurry_left θ).intervalIntegrable _ _)
    (hfh θ hθ)

private theorem sky_swap {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    sky f = ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, f θ φ := by
  have hφ : (0 : ℝ) ≤ 2 * π := by positivity
  have hi : Integrable f.uncurry
      (((volume : Measure ℝ).restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [sky, intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le hφ]
  exact integral_integral_swap hi

namespace Regular

variable (h : g.Regular r₀ κ)
include h

theorem continuous_J : Continuous fun p : ℝ × ℝ × ℝ => g.J p.1 p.2.1 p.2.2 :=
  h.hA.mul h.hC

theorem continuous_J_sphere (t : ℝ) : Continuous (g.J t).uncurry :=
  h.continuous_J.comp (continuous_const.prodMk continuous_id)

theorem continuous_area : Continuous g.area := by
  have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => g.J p.1.1 p.1.2 p.2) :=
    h.continuous_J.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 π
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => g.J p.1 p.2) h1 0 (2 * π)

/-- The angular curvature form integrates to `4π` by the two fundamental
theorems of calculus, with the longitude seam cancelling. -/
theorem gauss_bonnet {t : ℝ} (ht : r₀ < t) :
    sky (fun θ φ => g.ωθφ t θ φ - g.ωφθ t θ φ) = 4 * π := by
  obtain ⟨hx, hy⟩ := h.curl_cont t ht
  have hx0 : sky (g.ωθφ t) = 0 := by
    have h0 : ∀ θ, (∫ φ in (0 : ℝ)..2 * π, g.ωθφ t θ φ) = 0 := by
      intro θ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g.ωθ t θ) (fun φ _ => (h.angular t ht θ φ).1)
        ((hx.uncurry_left θ).intervalIntegrable _ _), h.seam t ht θ, sub_self]
    simp [sky, h0]
  have hy0 : sky (g.ωφθ t) = -4 * π := by
    rw [sky_swap hy]
    have h0 : ∀ φ, (∫ θ in (0 : ℝ)..π, g.ωφθ t θ φ) = -2 := by
      intro φ
      have hc : Continuous fun θ => g.ωφθ t θ φ :=
        hy.comp (continuous_id.prodMk continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => g.ωφ t θ φ) (fun θ _ => (h.angular t ht θ φ).2)
        (hc.intervalIntegrable _ _), (h.poles t ht φ).1, (h.poles t ht φ).2]
      norm_num
    simp only [h0, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsplit : sky (fun θ φ => g.ωθφ t θ φ - g.ωφθ t θ φ) = sky (g.ωθφ t) - sky (g.ωφθ t) := by
    have h0 : ∀ θ, (∫ φ in (0 : ℝ)..2 * π, g.ωθφ t θ φ - g.ωφθ t θ φ) =
        (∫ φ in (0 : ℝ)..2 * π, g.ωθφ t θ φ) - ∫ φ in (0 : ℝ)..2 * π, g.ωφθ t θ φ :=
      fun θ => intervalIntegral.integral_sub ((hx.uncurry_left θ).intervalIntegrable _ _)
        ((hy.uncurry_left θ).intervalIntegrable _ _)
    simp only [sky, h0]
    exact intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hx _ _).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hy _ _).intervalIntegrable _ _)
  rw [hsplit, hx0, hy0]
  ring

/-- Density variation computed directly from the coframe. -/
theorem density_variation {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    HasDerivAt (fun s => g.J s θ φ) (g.H t θ φ * g.J t θ φ) t := by
  obtain ⟨hp, hq⟩ := h.pos t ht θ hθ φ hφ
  obtain ⟨ha, _, hc, _⟩ := h.radial t ht θ hθ φ hφ
  convert ha.mul hc using 1
  · rfl
  unfold H J a c
  field_simp

theorem mean_variation {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    HasDerivAt (fun s => g.H s θ φ) (g.dH t θ φ) t := by
  obtain ⟨hp, hq⟩ := h.pos t ht θ hθ φ hφ
  obtain ⟨ha, _, hc, ha', hc'⟩ := h.radial t ht θ hθ φ hφ
  convert (ha'.div ha hp.ne').add (hc'.div hc hq.ne') using 1
  · rfl
  unfold dH a c
  field_simp

theorem traced_riccati {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) : g.dH t θ φ + g.H t θ φ ^ 2 / 2 ≤ 0 := by
  have hRic := h.ric_bound t ht θ hθ φ hφ
  unfold ric at hRic
  unfold dH H
  nlinarith [sq_nonneg (g.a t θ φ - g.c t θ φ), sq_nonneg (g.b t θ φ)]

theorem J_pos {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π) (hφ : φ ∈ Ioo 0 (2 * π)) :
    0 < g.J t θ φ :=
  mul_pos (h.pos t ht θ hθ φ hφ).1 (h.pos t ht θ hθ φ hφ).2

theorem sqrt_concave {θ φ : ℝ} (hθ : θ ∈ Ioo 0 π) (hφ : φ ∈ Ioo 0 (2 * π)) :
    ConcaveOn ℝ (Ioi r₀) (fun s => √(g.J s θ φ)) :=
  concaveOn_sqrt_density (convex_Ioi _) isOpen_Ioi (fun _ ht => h.J_pos ht hθ hφ)
    (fun _ ht => h.density_variation ht hθ hφ)
    (fun _ ht => h.mean_variation ht hθ hφ) (fun _ ht => h.traced_riccati ht hθ hφ)

/-- A negative outward derivative would force the positive square root of the
density through zero in finite time. This is the step that uses absence of cuts. -/
theorem mean_nonneg {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) : 0 ≤ g.H t θ φ := by
  by_contra! hn
  let T := t + (-2 / g.H t θ φ)
  have hT : t < T := lt_add_of_pos_right _ (div_pos_of_neg_of_neg (by norm_num) hn)
  have hsl := (h.sqrt_concave hθ hφ).slope_le_of_hasDerivAt ht (ht.trans hT) hT
    (hasDerivAt_sqrt_density (H := fun s => g.H s θ φ) (h.J_pos ht hθ hφ) (h.density_variation ht hθ hφ))
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hT)] at hsl
  have heq : g.H t θ φ * √(g.J t θ φ) / 2 * (T - t) = -√(g.J t θ φ) := by
    unfold T
    rw [add_sub_cancel_left]
    field_simp [hn.ne]
  linarith [Real.sqrt_pos.mpr (h.J_pos (ht.trans hT) hθ hφ)]

theorem mean_upper {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) : g.H t θ φ ≤ 2 / (t - r₀) :=
  laplacian_comparison (D := Ioi r₀) subset_rfl isOpen_Ioi (fun _ _ _ hs _ => hs)
    (fun _ hs => h.J_pos hs hθ hφ) (fun _ hs => h.density_variation hs hθ hφ)
    (fun _ hs => h.mean_variation hs hθ hφ) (fun _ hs => h.traced_riccati hs hθ hφ) ht

/-- Intrinsic curvature times area density, bounded using the tangential
sectional curvature and `det II ≤ H² / 4`. -/
theorem curvature_density_le {t θ φ : ℝ} (ht : r₀ < t) (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ Ioo 0 (2 * π)) :
    g.ωθφ t θ φ - g.ωφθ t θ φ ≤ (κ + 1) / (t - r₀) ^ 2 * g.J t θ φ := by
  have hsec := h.sec_bound t ht θ hθ φ hφ
  have hh := pow_le_pow_left₀ (h.mean_nonneg ht hθ hφ) (h.mean_upper ht hθ hφ) 2
  have hκ' : κ / t ^ 2 ≤ κ / (t - r₀) ^ 2 :=
    div_le_div_of_nonneg_left h.hκ (pow_pos (sub_pos.mpr ht) 2)
      (pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (sub_le_self _ h.hr) 2)
  rw [← div_le_iff₀ (h.J_pos ht hθ hφ), add_div]
  rw [div_pow, H, show (2 : ℝ) ^ 2 / (t - r₀) ^ 2 = 4 * (1 / (t - r₀) ^ 2) by ring] at hh
  unfold sec at hsec
  nlinarith [sq_nonneg (g.a t θ φ - g.c t θ φ), sq_nonneg (g.b t θ φ)]

/-- A quantitative, direction-independent area lower bound. -/
theorem area_lower {t : ℝ} (ht : r₀ < t) :
    4 * π / (κ + 1) * (t - r₀) ^ 2 ≤ g.area t := by
  obtain ⟨hx, hy⟩ := h.curl_cont t ht
  have h1 := sky_mono (f := fun θ φ => g.ωθφ t θ φ - g.ωφθ t θ φ)
    (h := fun θ φ => (κ + 1) / (t - r₀) ^ 2 * g.J t θ φ)
    (hx.sub hy) ((h.continuous_J_sphere t).const_mul _)
    (fun _ hθ _ hφ => h.curvature_density_le ht hθ hφ)
  rw [h.gauss_bonnet ht] at h1
  simp only [sky, intervalIntegral.integral_const_mul] at h1
  change 4 * π ≤ (κ + 1) / (t - r₀) ^ 2 * g.area t at h1
  have hp := h.hκ
  have htr := sub_pos.mpr ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  linarith

theorem area_ratio_antitone : AntitoneOn (fun t => g.area t / (t - r₀) ^ 2) (Ioi r₀) := by
  intro s hs t ht hst
  simp only [area, sky, ← intervalIntegral.integral_div]
  refine sky_mono (f := fun θ φ => g.J t θ φ / (t - r₀) ^ 2)
    (h := fun θ φ => g.J s θ φ / (s - r₀) ^ 2)
    ((h.continuous_J_sphere t).div_const _) ((h.continuous_J_sphere s).div_const _) ?_
  intro θ hθ φ hφ
  have hr := antitoneOn_div_sub_of_concaveOn (D := Ioi r₀) subset_rfl
    (fun _ _ _ hy _ => hy) (h.sqrt_concave hθ hφ) (fun _ _ => Real.sqrt_nonneg _) hs ht hst
  have hq := pow_le_pow_left₀
    (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (le_of_lt ht))) hr 2
  simpa only [div_pow, Real.sq_sqrt (h.J_pos ht hθ hφ).le,
    Real.sq_sqrt (h.J_pos hs hθ hφ).le] using hq

def ratio (g : SphereCoframe) (r₀ R : ℝ) : ℝ :=
  (∫ t in r₀..R, g.area t) / (R - r₀) ^ 3

theorem ratio_antitone : AntitoneOn (ratio g r₀) (Ioi r₀) :=
  volume_ratio_antitone h.area_ratio_antitone
    (fun R _ => h.continuous_area.intervalIntegrable r₀ R)

/-- The lower bound holds at every exterior radius, independently of the fill. -/
theorem ratio_lower {R : ℝ} (hR : r₀ < R) :
    4 * π / (3 * (κ + 1)) ≤ ratio g r₀ R := by
  have hpoly : ∀ t, HasDerivAt (fun x => 4 * π / (3 * (κ + 1)) * (x - r₀) ^ 3)
      (4 * π / (κ + 1) * (t - r₀) ^ 2) t := by
    intro t
    convert (((hasDerivAt_id' t).sub_const r₀).pow 3).const_mul (4 * π / (3 * (κ + 1))) using 1
    have hh : 0 < κ + 1 := by linarith [h.hκ]
    field_simp
    norm_num [mul_comm]
  have hint : IntervalIntegrable (fun t => 4 * π / (κ + 1) * (t - r₀) ^ 2) volume r₀ R :=
    (by fun_prop : Continuous (fun t : ℝ => 4 * π / (κ + 1) * (t - r₀) ^ 2)).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hR.le hint
    (h.continuous_area.intervalIntegrable _ _) (fun _ ht => h.area_lower ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hpoly x) hint,
    sub_self, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hle
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr hR) 3)).mpr hle

/-- Quantitative noncollapse, with no volume-growth or limiting-ratio
hypothesis. `V₀` is the volume of the compact fill. -/
theorem cubic_volume_growth (V₀ : ℝ) :
    AntitoneOn (fun R => (g.ballVol r₀ V₀ R - V₀) / (R - r₀) ^ 3) (Ioi r₀) ∧
    ∃ v, 0 < v ∧ 4 * π / (3 * (κ + 1)) ≤ v ∧
      Tendsto (fun R => g.ballVol r₀ V₀ R / R ^ 3) atTop (𝓝 v) := by
  have hp := h.hκ
  have hq : 0 < 4 * π / (3 * (κ + 1)) := by positivity
  obtain ⟨v, _, hv, _⟩ := exists_tendsto_of_antitoneOn h.ratio_antitone
    (fun _ hR => hq.le.trans (h.ratio_lower hR))
  have hv' := ge_of_tendsto hv ((eventually_gt_atTop r₀).mono fun _ hR => h.ratio_lower hR)
  refine ⟨by simp only [ballVol, add_sub_cancel_left]; exact h.ratio_antitone,
    v, hq.trans_le hv', hv', ?_⟩
  have h1 : Tendsto (fun R : ℝ => V₀ / R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun R : ℝ => (1 - r₀ / R) ^ 3) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => r₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this |>.pow 3
  have h3 := h1.add (hv.mul h2)
  rw [zero_add, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop r₀] with R hR
  have hR0 := h.hr.trans_lt hR
  have hRr := sub_pos.mpr hR
  simp only [ratio, ballVol]
  field_simp

end Regular
end SphereCoframe
end StationaryEnds.RiemannianAppendix
