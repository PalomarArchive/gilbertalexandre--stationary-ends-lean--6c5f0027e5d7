module

public import StationaryEnds.RiemannianAppendix.RadialKernel

/-!
# Uniform derivative bounds after smoothing

The rough distance is absorbed into a finite positive measure on a
fixed compact lift. Taylor differentiation acts only on the smooth
transition kernel. In particular no derivative of the distance enters
the Sard estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Kernel

variable {s t A : Set E3} {k : ℕ} {D : ℝ} {ν : Measure E3}

theorem differentiate {F : E3 × E3 → ℝ} (hs : IsOpen s) (ht : IsOpen t)
    (hA : IsCompact A) (ha : A ⊆ t) (hν : ν A < ⊤)
    (hf : ContDiffOn ℝ ∞ F (s ×ˢ t))
    (hb : ∀ j ≤ k, ∀ x ∈ s, ∀ z ∈ A, ‖iteratedFDeriv ℝ j F (x,z)‖ ≤ D) :
    let f := fun x => ∫ z in A, F (x,z) ∂ν
    ContDiffOn ℝ ∞ f s ∧ ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ D * ν.real A := by
  let p := ftaylorSeriesWithin ℝ F (s ×ˢ t)
  have hop := hs.prod ht
  have hp : HasFTaylorSeriesUpToOn k F p (s ×ˢ A) :=
    ((hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).ftaylorSeriesWithin
      hop.uniqueDiffOn).mono (prod_mono_right ha)
  have h' (x) (hx : x ∈ s) (z) (hz : z ∈ A) (j : ℕ) (hj : (j : WithTop ℕ∞) ≤ k) :
      ‖p (x,z) j‖ ≤ D := by
    change ‖iteratedFDerivWithin ℝ j F (s ×ˢ t) (x,z)‖ ≤ D
    rw [iteratedFDerivWithin_of_isOpen j hop (show (x,z) ∈ s ×ˢ t from ⟨hx,ha hz⟩)]
    exact hb j (by exact_mod_cast hj) x hx z hz
  have hts := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (C := fun _ => D)
    (F := fun x z => F (x,z)) hs hA.isSeparable hA.measurableSet hν.ne hp h'
  refine ⟨ContDiffOn.parametric_integral (f := fun x z => F (x,z)) hs hA
    Subset.rfl (hf.mono (prod_mono_right ha)) hν.ne, ?_⟩
  intro j hj x hx
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [← iteratedFDerivWithin_of_isOpen j hs hx,
    ← hts.eq_iteratedFDerivWithin_of_uniqueDiffOn hj' hs.uniqueDiffOn hx]
  refine norm_setIntegral_le_of_norm_le_const hν (fun z hz => ?_)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have h := h' x hx z hz j hj'
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E3 E3)

def dataMeasure (u : E3 → ℝ) : Measure E3 :=
  volume.withDensity (fun z => ENNReal.ofReal (u z))

theorem data_integral {u : E3 → ℝ} (hu : Continuous u) (hp : ∀ z, 0 ≤ u z)
    (hA : IsCompact A) (F : E3 → ℝ) :
    (∫ z in A, F z ∂dataMeasure u) = ∫ z in A, u z * F z := by
  rw [dataMeasure, restrict_withDensity hA.measurableSet,
    integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]

theorem data_size {u : E3 → ℝ} (hu : Continuous u) (hp : ∀ z, 0 ≤ u z)
    (hA : IsCompact A) {M : ℝ} (hb : ∀ z ∈ A, u z ≤ M) :
    dataMeasure u A < ⊤ ∧ (dataMeasure u).real A ≤ M * volume.real A := by
  have hi := hu.continuousOn.integrableOn_compact (μ := volume) hA
  have he : dataMeasure u A = ENNReal.ofReal (∫ z in A, u z) := by
    rw [dataMeasure, withDensity_apply _ hA.measurableSet,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  refine ⟨by rw [he]; exact ENNReal.ofReal_lt_top,?_⟩
  rw [Measure.real, he, ENNReal.toReal_ofReal (integral_nonneg hp)]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const hA.measure_lt_top
    (fun z hz => by rw [Real.norm_of_nonneg (hp z)]; exact hb z hz))

theorem integral_control {F : E3 × E3 → ℝ} (hs : IsOpen s) (ht : IsOpen t)
    (hA : IsCompact A) (ha : A ⊆ t)
    (hf : ContDiffOn ℝ ∞ F (s ×ˢ t))
    (hD : 0 ≤ D) (hb : ∀ j ≤ k, ∀ x ∈ s, ∀ z ∈ A, ‖iteratedFDeriv ℝ j F (x,z)‖ ≤ D)
    {u : E3 → ℝ} (hu : Continuous u) (hp : ∀ z, 0 ≤ u z)
    {M : ℝ} (hm : ∀ z ∈ A, u z ≤ M)
    {f : E3 → ℝ} (he : ∀ x ∈ s, f x = ∫ z in A, u z * F (x,z)) :
    ContDiffOn ℝ ∞ f s ∧ ∀ j ≤ k, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ j f x‖ ≤ D * (M * volume.real A) := by
  have hn := data_size hu hp hA hm
  have hh := differentiate hs ht hA ha hn.1 hf hb
  have hi : EqOn f (fun x => ∫ z in A, F (x,z) ∂dataMeasure u) s := by
    exact fun x hx => (he x hx).trans (data_integral hu hp hA (fun z => F (x,z))).symm
  refine ⟨hh.1.congr hi,fun j hj x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hs hx, iteratedFDerivWithin_congr hi hx j,
    iteratedFDerivWithin_of_isOpen j hs hx]
  exact (hh.2 j hj x hx).trans (mul_le_mul_of_nonneg_left hn.2 hD)

theorem affine_bound {f : E3 → ℝ} (hs : IsOpen s)
    (hsub : closedBall (0:E3) 2 ⊆ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ D) (a b : ℝ) :
    Sard.Bound k (|a| * D + |b|) (fun x => a * f x - b) := by
  change Sard.Bound k _ (a • f - fun _ => b)
  refine ⟨fun x hx => (((hf.contDiffAt (hs.mem_nhds (hsub hx))).const_smul a).sub
    contDiffAt_const).of_le (by simp),fun j hj x hx => ?_⟩
  have hh : ContDiffAt ℝ j f x := (hf.contDiffAt (hs.mem_nhds (hsub hx))).of_le (by simp)
  have hc : ContDiffAt ℝ j (fun _ : E3 => b) x := contDiffAt_const
  have hh' : ContDiffAt ℝ j (a • f) x := hh.const_smul a
  rw [iteratedFDeriv_sub_apply hh' hc, iteratedFDeriv_const_smul_apply hh]
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb j hj x (hsub hx)) (abs_nonneg _)
  · by_cases hj' : j = 0
    · rw [hj', norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    rw [iteratedFDeriv_const_of_ne hj' b]
    simp

theorem enlarge_bound {f : E3 → ℝ} {M : ℝ} (h : Sard.Bound k D f) (hM : D ≤ M) :
    Sard.Bound k M f :=
  ⟨h.smooth, fun j hj x hx => (h.norm j hj x hx).trans hM⟩

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
