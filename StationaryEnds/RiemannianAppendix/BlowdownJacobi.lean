module

public import StationaryEnds.RiemannianAppendix.BlowdownSaturation

/-!
# Riccati equality and the metric cone in Proposition 17(a)

Saturation of the measured contractions gives the quadratic Jacobi law
on each ray. Differentiating it twice and using the traced Riccati
equation kills the shear and the radial Ricci curvature separately. The
first variation of the transverse metric then integrates to the cone law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- The doubled collars in the manuscript lie outside this interval. -/
def band : Set ℝ := Ioo (1/10 : ℝ) 20

lemma band_pos {t : ℝ} (ht : t ∈ band) : 0 < t :=
  lt_trans (by norm_num) ht.1

lemma band_one : (1 : ℝ) ∈ band := by norm_num [band]

lemma band_open : IsOpen band := isOpen_Ioo

/-- Normal equations in a parallel transverse orthonormal frame.
The two sectional curvature terms sum to the radial Ricci curvature. -/
structure RadialJacobi where
  J : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  κ₁ : ℝ → ℝ
  κ₂ : ℝ → ℝ
  positive : ∀ t ∈ band, 0 < J t
  area : ∀ t ∈ band, HasDerivAt J ((a t + c t) * J t) t
  riccati₁ : ∀ t ∈ band, HasDerivAt a (-(a t ^ 2 + b t ^ 2) - κ₁ t) t
  riccati₂ : ∀ t ∈ band, HasDerivAt c (-(b t ^ 2 + c t ^ 2) - κ₂ t) t
  ric : ∀ t ∈ band, 0 ≤ κ₁ t + κ₂ t

namespace RadialJacobi

def Visible (D : RadialJacobi) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (o : X) (r₀ : ℝ) : Prop :=
  ∀ s ∈ band, ∀ t ∈ band, s < t → Observed μ o r₀ (s/t) ((s/t) * D.J s / D.J t)

def Quadratic (D : RadialJacobi) := ∀ t ∈ band, D.J t = t ^ 2 * D.J 1

variable {D : RadialJacobi}

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {o : X} {r₀ v : ℝ}

theorem Visible.quadratic (h : D.Visible μ o r₀)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    D.Quadratic := by
  have hst (s : ℝ) (hs : s ∈ band) (t : ℝ) (ht : t ∈ band) (hlt : s < t) :
      D.J s * t^2 = s^2 * D.J t := by
    have hs' := band_pos hs
    have ht' := band_pos ht
    have hpos := D.positive t ht
    have he := (h s hs t ht hlt).eq_cube (div_pos hs' ht') ((div_lt_one ht').mpr hlt).le hvol
    field_simp at he
    rw [mul_comm (D.J s)]
    exact he
  intro t ht
  rcases lt_trichotomy t 1 with h₁ | rfl | h₂
  · simpa using hst t ht 1 band_one h₁
  · simp
  · simpa [mul_comm] using (hst 1 band_one t ht h₂).symm

theorem Quadratic.trace (h : D.Quadratic) {t : ℝ} (ht : t ∈ band) :
    D.a t + D.c t = 2 / t := by
  have hpos := D.positive 1 band_one
  have ht' := band_pos ht
  have hJ := (((hasDerivAt_pow 2 t).mul_const (D.J 1)).congr_of_eventuallyEq
    (show D.J =ᶠ[𝓝 t] (fun u => u^2 * D.J 1) from
      (show ∀ᶠ u in 𝓝 t, u ∈ band from band_open.mem_nhds ht).mono fun u hu => h u hu))
  have he := (D.area t ht).unique hJ
  rw [h t ht] at he
  norm_num at he
  field_simp at he ⊢
  linarith

theorem Quadratic.shape (h : D.Quadratic) {t : ℝ} (ht : t ∈ band) :
    D.a t = 1/t ∧ D.c t = 1/t ∧ D.b t = 0 ∧ D.κ₁ t + D.κ₂ t = 0 := by
  obtain ⟨hboch,_⟩ := bochner_radial_rhs (band_pos ht)
  have ht' : HasDerivAt (fun s => D.a s + D.c s) (-(2 / t ^ 2)) t :=
    hboch.congr_of_eventuallyEq ((show ∀ᶠ u in 𝓝 t, u ∈ band from band_open.mem_nhds ht).mono fun u hu => h.trace hu)
  have ht'' := (mean_curvature_riccati (D.riccati₁ t ht)
    (D.riccati₂ t ht) (D.ric t ht)).1
  exact hessian_cone_rigidity (band_pos ht) (h.trace ht) (by linarith [ht'.unique ht''])
    (D.ric t ht)

lemma ray_const {f : ℝ → ℝ} (h : ∀ t ∈ band, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ band) :
    f t = f 1 :=
  band_open.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (h u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (h u hu).deriv) ht band_one

/-- The components `x,y` of a transverse variation need not be known
explicitly. This is the first variation of its squared length. -/
def Variation (D : RadialJacobi) (L : ℝ → ℝ) : Prop :=
  ∀ t ∈ band, ∃ x y : ℝ, L t = x^2 + y^2 ∧
    HasDerivAt L (2 * (D.a t * x^2 + 2 * D.b t * x * y + D.c t * y^2)) t

theorem Quadratic.cone (h : D.Quadratic) {L : ℝ → ℝ} (hL : D.Variation L)
    {t : ℝ} (ht : t ∈ band) : L t = t^2 * L 1 := by
  have hder : ∀ s ∈ band, HasDerivAt (fun u => L u / u^2) 0 s := by
    intro s hs
    obtain ⟨x,y,hxy,hd⟩ := hL s hs
    obtain ⟨ha,hc,hb,_⟩ := h.shape hs
    have hs0 := band_pos hs
    have hh := hd.div (hasDerivAt_pow 2 s) (by positivity)
    convert hh using 1
    rw [hxy,ha,hb,hc]
    norm_num
    field_simp
    ring
  have h0 := band_pos ht
  have he := ray_const hder ht
  simpa [div_eq_iff (pow_ne_zero 2 h0.ne'), mul_comm] using he

/-- The radial Einstein–Ernst equation is a sum of squares. -/
theorem Quadratic.ernst_radial (h : D.Quadratic) {V W : ℝ → ℝ}
    (hV : ∀ t ∈ band, 0 < V t)
    (he : ∀ t ∈ band, ∃ v w : ℝ, HasDerivAt V v t ∧ HasDerivAt W w t ∧
      D.κ₁ t + D.κ₂ t = (v ^ 2 + w ^ 2) / (2 * V t ^ 2))
    {t : ℝ} (ht : t ∈ band) : V t = V 1 ∧ W t = W 1 := by
  have hz (s : ℝ) (hs : s ∈ band) : HasDerivAt V 0 s ∧ HasDerivAt W 0 s := by
    obtain ⟨v,w,hv,hw,hρ⟩ := he s hs
    have hs0 := hV s hs
    rw [(h.shape hs).2.2.2, eq_div_iff (by positivity), zero_mul] at hρ
    have hv0 : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    have hw0 : w = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    exact ⟨hv0 ▸ hv, hw0 ▸ hw⟩
  exact ⟨ray_const (fun s hs => (hz s hs).1) ht, ray_const (fun s hs => (hz s hs).2) ht⟩

end RadialJacobi

end StationaryEnds.RiemannianAppendix.Blowdown
