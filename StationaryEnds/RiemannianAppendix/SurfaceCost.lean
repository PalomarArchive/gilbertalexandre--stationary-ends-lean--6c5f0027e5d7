module

public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport

/-!
# Curvature cost of a regular level

For an orientable level with boundary, integrate the pointwise Gaussian
and geodesic curvature bounds and use Gauss--Bonnet. The weighted version
is used for the harmonic circle map. The ordinary area version is used
for a bounded family of circle maps.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Real


namespace Cut

/-- Surface measures, curvature functions and topology in the
Gauss--Bonnet formula, allowing disconnected surfaces. -/
structure Surface where
  S : Type
  Γ : Type
  [space : MeasurableSpace S]
  [edgeSpace : MeasurableSpace Γ]
  area : Measure S
  length : Measure Γ
  [finite : IsFiniteMeasure area]
  [edgeFinite : IsFiniteMeasure length]
  n : ℕ
  genus : Fin n → ℕ
  boundary : Fin n → ℕ
  K : S → ℝ
  k : Γ → ℝ
  intK : Integrable K area
  intk : Integrable k length
  gaussBonnet :
    2 * π * ((∑ i, (2 - 2 * (genus i : ℤ) - (boundary i : ℤ)) : ℤ) : ℝ) =
      (∫ x, K x ∂area) + ∫ t, k t ∂length

attribute [instance] Surface.space Surface.edgeSpace Surface.finite Surface.edgeFinite

namespace Surface

variable (F : Surface)

def circles : ℕ := ∑ i, F.boundary i

def χ : ℤ := ∑ i, (2 - 2 * (F.genus i : ℤ) - (F.boundary i : ℤ))

theorem odd (h : Odd F.circles) : Odd F.χ := by
  refine euler_char_odd _ (fun i => F.genus i) (fun i => F.boundary i) ?_
  rw [← Nat.cast_sum]
  exact_mod_cast h

/-- The weighted area cost of a componentwise curvature estimate. -/
theorem curvature_cost {C : ℝ} {W : F.S → ℝ} (hi : Integrable W F.area)
    (hK : ∀ x, |F.K x| ≤ C * W x) (hk : ∀ t, |F.k t| ≤ C) :
    2 * π * |(F.χ : ℝ)| ≤ C * ((∫ x, W x ∂F.area) + F.length.real univ) := by
  have hc := integral_mono F.intK.abs (hi.const_mul C) hK
  have he := integral_mono F.intk.abs (integrable_const C) hk
  rw [integral_const_mul] at hc
  rw [integral_const, smul_eq_mul] at he
  have h₁ := norm_integral_le_integral_norm (μ := F.area) F.K
  have h₂ := norm_integral_le_integral_norm (μ := F.length) F.k
  simp only [Real.norm_eq_abs] at h₁ h₂
  have hGB : 2 * π * (F.χ : ℝ) = (∫ x, F.K x ∂F.area) + ∫ t, F.k t ∂F.length := F.gaussBonnet
  rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, hGB]
  exact (abs_add_le _ _).trans (by linarith)

theorem weighted_cost {C : ℝ} {W : F.S → ℝ} (h : Odd F.circles)
    (hi : Integrable W F.area) (hK : ∀ x, |F.K x| ≤ C * W x) (hk : ∀ t, |F.k t| ≤ C) :
    2 * π ≤ C * ((∫ x, W x ∂F.area) + F.length.real univ) :=
  two_pi_le_of_odd_euler (F.odd h) (F.curvature_cost hi hK hk)

theorem area_cost {C : ℝ} (h : Odd F.circles)
    (hK : ∀ x, |F.K x| ≤ C) (hk : ∀ t, |F.k t| ≤ C) :
    2 * π ≤ C * (F.area.real univ + F.length.real univ) := by
  have hh := F.weighted_cost h (integrable_const 1) (fun x => by simpa using hK x) hk
  simpa [integral_const] using hh

/-- Small levels with uniformly bounded curvature have even boundary
count, including disconnected levels. -/
theorem even_of_small {C : ℝ} (hK : ∀ x, |F.K x| ≤ C) (hk : ∀ t, |F.k t| ≤ C)
    (hsmall : C * (F.area.real univ + F.length.real univ) < 2 * π) :
    Even F.circles := by
  by_contra h
  exact hsmall.not_ge (F.area_cost (Nat.not_even_iff_odd.mp h) hK hk)

/-- For a connected closed component with small curvature cost, the
genus is one. -/
theorem genus_one {C : ℝ} (hK : ∀ x, |F.K x| ≤ C) (hk : ∀ t, |F.k t| ≤ C)
    (hl : F.length.real univ = 0) (hsmall : C * F.area.real univ < 4 * π)
    {g : ℕ} (hχ : F.χ = 2 - 2 * (g:ℤ)) : g = 1 := by
  have hcost := F.curvature_cost (integrable_const 1) (fun x => by simpa using hK x) hk
  simp only [integral_const,smul_eq_mul,mul_one,hl,add_zero] at hcost
  have he : Even F.χ := ⟨1 - g,by omega⟩
  have h0 := euler_eq_zero_of_small_curvature he rfl
    (C := C) (A := F.area.real univ) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      exact hcost) hsmall
  omega

/-- An orientable disk with flat interior and unit boundary curvature. -/
def flatDisk : Surface where
  S := EuclideanSpace ℝ (Fin 2)
  Γ := ℝ
  area := volume.restrict (Metric.closedBall 0 1)
  length := volume.restrict (Icc 0 (2 * π))
  finite := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  edgeFinite := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  n := 1
  genus _ := 0
  boundary _ := 1
  K _ := 0
  k _ := 1
  intK := integrable_zero _ _ _
  intk := integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  gaussBonnet := by
    simp [integral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
      pi_pos.le]

theorem flatDisk_cost : 2 * π ≤ flatDisk.area.real univ + flatDisk.length.real univ := by
  have hh := flatDisk.area_cost (C := 1) (by change Odd (∑ _ : Fin 1, (1:ℕ)); simp)
    (fun _ => by simp [flatDisk]) (fun _ => by simp [flatDisk])
  rwa [one_mul] at hh


end Surface

end Cut

end StationaryEnds.RiemannianAppendix
