module

public import StationaryEnds.RiemannianAppendix.BlowdownJacobi

/-!
# The Einstein–Ernst rigidity step on a blowdown band

Apply the weak V equation to the product of a radial cutoff and -V⁻².
The radial derivative term vanishes by the saturated Riccati equations.
The remaining integrand is the sum of both Ernst energies divided by V³.
This proves full Ricci flatness without a separate target-distance estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

lemma choose_cutoff (t : band) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ band ∧
      (∀ s, 0 ≤ χ s) ∧ χ t = 1 := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (band_open.mem_nhds t.property)
  let f : ContDiffBump (t : ℝ) := ⟨δ/2,δ,by linarith,by linarith⟩
  exact ⟨f,f.contDiff,f.hasCompactSupport,f.tsupport_eq ▸ hs,
    fun _ => f.nonneg,f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)⟩

lemma inverse_square_test (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => -(x^2)⁻¹) (2/u^3) u := by
  convert ((hasDerivAt_pow 2 u).inv (by positivity)).neg using 1
  norm_num
  field_simp

/-- A local orthonormal frame starts with the outward normal.
Only lengths, traces and the radial component enter the equations,
so the transverse frame can vary discontinuously. -/
def outward : E3 := EuclideanSpace.single 0 1

lemma norm_outward : ‖outward‖ = 1 := by simp [outward]

abbrev Covector := E3 →L[ℝ] ℝ

/-- Data on the cylinder of limiting rays, indexed by their footpoints
on the unit level. The measure is the full rescaled Riemannian volume. -/
structure ErnstBand (Y : Type*) [MeasurableSpace Y] where
  ν : Measure (band × Y)
  D : Y → RadialJacobi
  V : ℝ → Y → ℝ
  W : ℝ → Y → ℝ
  dV : band × Y → Covector
  dW : band × Y → Covector
  K : Y → ℝ

namespace ErnstBand

variable {Y : Type*} [MeasurableSpace Y] (M : ErnstBand Y)

def lapse (p : band × Y) : ℝ := M.V p.1 p.2

def ricci (p : band × Y) (x y : E3) : ℝ :=
  (M.dV p x * M.dV p y + M.dW p x * M.dW p y) / (2 * M.lapse p ^ 2)

/-- Weak form of `V ΔV = |dV|² - |dW|²`, tested with `χ(s) ψ(V)`. -/
def testDensity (χ ψ ψ' : ℝ → ℝ) (p : band × Y) : ℝ :=
  deriv χ p.1 * ψ (M.lapse p) * M.dV p outward +
    χ p.1 * (ψ' (M.lapse p) * ‖M.dV p‖ ^ 2 +
      ψ (M.lapse p) * (‖M.dV p‖ ^ 2 - ‖M.dW p‖ ^ 2) / M.lapse p)

variable [TopologicalSpace Y]

structure Equations : Prop where
  open_pos : M.ν.IsOpenPosMeasure
  positive : ∀ p, 0 < M.lapse p
  cv : Continuous M.lapse
  ce : Continuous (fun p => ‖M.dV p‖ ^ 2 + ‖M.dW p‖ ^ 2)
  along : ∀ (t : ℝ) (ht : t ∈ band) (y : Y),
    HasDerivAt (fun r => M.V r y) (M.dV (⟨t,ht⟩,y) outward) t ∧
    HasDerivAt (fun r => M.W r y) (M.dW (⟨t,ht⟩,y) outward) t
  radial : ∀ (t : band) y, (M.D y).κ₁ t + (M.D y).κ₂ t = M.ricci (t,y) outward outward
  weak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ band →
    ∀ ψ ψ' : ℝ → ℝ, (∀ u > 0, HasDerivAt ψ (ψ' u) u) →
    ContinuousOn ψ' (Ioi 0) → Integrable (M.testDensity χ ψ ψ') M.ν ∧ (∫ p, M.testDensity χ ψ ψ' p ∂M.ν) = 0
  gauss : ∀ y, let p : band × Y := (⟨1,band_one⟩,y)
    2 * M.K y = 2 * ((M.D y).a 1 * (M.D y).c 1 - (M.D y).b 1 ^ 2) +
      (‖M.dV p‖ ^ 2 + ‖M.dW p‖ ^ 2) / (2 * M.lapse p ^ 2) - 2 * M.ricci p outward outward

variable {M}

theorem Equations.radial_zero (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (p : band × Y) : M.dV p outward = 0 ∧ M.dW p outward = 0 := by
  obtain ⟨t,y⟩ := p
  have h := (he.radial t y).symm.trans ((hq y).shape t.property).2.2.2
  have hv := he.positive (t,y)
  rw [ricci, div_eq_zero_iff] at h
  rcases h with h | h
  · constructor <;> nlinarith [sq_nonneg (M.dV (t,y) outward),sq_nonneg (M.dW (t,y) outward)]
  · exact False.elim ((by positivity : 0 < 2 * M.lapse (t,y) ^ 2).ne' h)

/-- A cutoff in the radial parameter can be chosen separately at each
point of the cylinder. The nonnegative integrand has zero integral. -/
theorem Equations.energy_zero (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (p : band × Y) : ‖M.dV p‖ ^ 2 + ‖M.dW p‖ ^ 2 = 0 := by
  let : M.ν.IsOpenPosMeasure := he.open_pos
  obtain ⟨χ,hχ,hc,hsub,hpos,hp⟩ := choose_cutoff p.1
  have ht : ContinuousOn (fun t : ℝ => 2/t^3) (Ioi 0) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun _ h => pow_ne_zero _ (ne_of_gt h))
  obtain ⟨hi,hw⟩ := he.weak χ hχ hc hsub _ _ inverse_square_test ht
  let E := fun x : band × Y =>
    χ x.1 * (‖M.dV x‖ ^ 2 + ‖M.dW x‖ ^ 2) / M.lapse x ^ 3
  have htest : M.testDensity χ (fun t => -(t^2)⁻¹) (fun t => 2/t^3) = E := by
    funext x
    have hV := he.positive x
    rw [testDensity,(he.radial_zero hq x).1]
    unfold E
    field_simp
    ring
  rw [htest] at hi hw
  have hE : Continuous E :=
    (hχ.continuous.comp (continuous_subtype_val.comp continuous_fst) |>.mul he.ce).div
      (he.cv.pow 3) (fun x => pow_ne_zero _ (he.positive x).ne')
  have hnn : 0 ≤ E := fun x =>
    div_nonneg (mul_nonneg (hpos _) (by positivity)) (pow_nonneg (he.positive x).le _)
  have hz := (hE.ae_eq_iff_eq M.ν continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg hnn hi).mp hw)
  have h : E p = 0 := congrFun hz p
  simpa [E,hp,div_eq_zero_iff,(he.positive p).ne'] using h

theorem Equations.differentials (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (p : band × Y) : M.dV p = 0 ∧ M.dW p = 0 := by
  have hz := he.energy_zero hq p
  constructor <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖M.dV p‖,sq_nonneg ‖M.dW p‖]

theorem Equations.ricci_flat (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (p : band × Y) (x y : E3) : M.ricci p x y = 0 := by
  obtain ⟨hV,hW⟩ := he.differentials hq p
  simp [ricci,hV,hW]

theorem Equations.curvature (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (y : Y) : M.K y = 1 := by
  have h := he.gauss y
  obtain ⟨ha,hc,hb,_⟩ := (hq y).shape band_one
  dsimp only at h
  rw [he.energy_zero hq, he.ricci_flat hq, ha, hc, hb] at h
  norm_num at h
  linarith

end ErnstBand

end StationaryEnds.RiemannianAppendix.Blowdown
