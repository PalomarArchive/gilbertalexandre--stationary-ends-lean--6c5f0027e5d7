module

public import StationaryEnds.Completeness.AffineFlow
public import StationaryEnds.Completeness.AffineNecessity
public import StationaryEnds.Completeness.ExteriorConformal

/-!
# Physical completeness and affine completeness of a filled end

The stationary vacuum equations provide the growth estimate. The
stationary product geodesics are complete for all affine times
exactly when the orbit metric is complete toward infinity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


open Completion Completion.Coupled.Ernst Completion.Geometry
variable {α : Coords → Coords}

include S in
theorem Field.linear_growth (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hg : Complete g) :
    ∃ V : ℝ, 0 ≤ V ∧ LinearGrowth (chart S.C) (chart S.C 0) v V := by
  have hc := smooth_logLapse S.norm S.lapse
  have := proper_of_complete (physical S.C) (approximates S.C) S.C hg
  obtain ⟨M,hM⟩ := log_growth (physical S.C) (approximates S.C) (chart S.C 0)
    hc.continuous (lapse_bound S.C hr) (bochner_bound S.C hr)
  refine ⟨exp (2*M),(Real.exp_pos _).le,fun x => ?_⟩
  have hh := hM.exp_upper (by norm_num : |(2:ℝ)| ≤ 2) x
  rwa [logLapse,mul_div_cancel₀ _ two_ne_zero,Real.exp_log (S.lapse _)] at hh

include S in
theorem Field.affine_iff (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x) :
    AffineComplete (metric g v A) ↔ Complete g := by
  refine ⟨fun h => (vacuum_rest_iff S.C hr S.norm.continuous S.lapse).mp
    (S.rest_complete h),fun hg => ?_⟩
  have := proper_of_complete (physical S.C) (approximates S.C) S.C hg
  obtain ⟨V,hV,hv⟩ := S.linear_growth hr hg
  exact S.complete_of_growth (physical S.C) hV hv

def productField (C : MetricConnection g) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hα : ContDiff ℝ ∞ α) : Field g v (Punctured.shiftOf α) :=
  ⟨C,hv,hpos,contDiff_iff_contDiffAt.mpr (fun _ => Punctured.shift_smooth hα.contDiffAt)⟩

theorem affine_exterior (C : MetricConnection g)
    (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (hα : ContDiff ℝ ∞ α) :
    AffineComplete (metric g v (Punctured.shiftOf α)) ↔
      ADM.CompleteTowardInfinity (chartMetric g) :=
  ((productField C hv hpos hα).affine_iff hr).trans (complete_iff_exterior C)

lemma diagonal_derivative {B : Event → Bil} (hs : ContDiff ℝ ∞ B) (x w u : Event) :
    fderiv ℝ (fun y => B y u u) x w = fderiv ℝ B x w u u := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) u x
  have hd := (((hs.differentiable (by simp) x).hasFDerivAt.clm_apply hc).clm_apply hc)
  rw [hd.fderiv]
  simp

open scoped Matrix

def vector (x : Event) : Fin 4 → ℝ := Fin.cons x.1 x.2.ofLp

theorem stationary_pair (V : ℝ) (a : Coords) (Q : Matrix (Fin 3) (Fin 3) ℝ) (u w : Event) :
    vector u ⬝ᵥ (stationaryMetric4D V a Q *ᵥ vector w) =
      -V * ((u.1 + a ⬝ᵥ u.2.ofLp) * (w.1 + a ⬝ᵥ w.2.ofLp)) +
      V⁻¹ * (u.2.ofLp ⬝ᵥ (Q *ᵥ w.2.ofLp)) := by
  have h₂ (a : ℝ) (b : Coords) : (Fin.cons a b : Fin 4 → ℝ) 2 = b 1 := rfl
  have h₃ (a : ℝ) (b : Coords) : (Fin.cons a b : Fin 4 → ℝ) 3 = b 2 := rfl
  simp [vector,stationaryMetric4D,dotProduct,Matrix.mulVec,Fin.sum_univ_four,
    Fin.sum_univ_three,h₂,h₃]
  ring

theorem coordinate_pair (g : E3 → Bil3) (v : E3 → ℝ) (α : Coords → Coords) (x u w : Event) :
    vector u ⬝ᵥ (stat4 (inCoords v) α (inCoords (chartMetric g)) (vector x) *ᵥ vector w) =
      metric g v (Punctured.shiftOf α) x u w := by
  change vector u ⬝ᵥ (stationaryMetric4D (v x.2) (α x.2.ofLp) (chartMetric g x.2) *ᵥ vector w) = _
  rw [stationary_pair,chart_eval,metric_apply,clock_apply,clock_apply]
  have he (z : E3) : Punctured.shiftOf α x.2 z = α x.2.ofLp ⬝ᵥ z.ofLp := by
    simp only [Punctured.shiftOf,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    rfl
  rw [he,he]
  rfl

def CoordinateComplete (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  let B (x u w : Event) := vector u ⬝ᵥ G (vector x) *ᵥ vector w
  ∀ x u : Event, ∃ X U : ℝ → Event, X 0 = x ∧ U 0 = u ∧
    ∀ t, HasDerivAt X (U t) t ∧ DifferentiableAt ℝ U t ∧
      ∀ w, HasDerivAt (fun s => B (X s) (U s) w)
        (fderiv ℝ (fun y => B y (U t) (U t)) (X t) w / 2) t

lemma affineAt_iff {B : Event → Bil} {X U : ℝ → Event} {t : ℝ} :
    AffineAt B X U t ↔ HasDerivAt X (U t) t ∧ DifferentiableAt ℝ U t ∧
      ∀ w, HasDerivAt (fun s => B (X s) (U s) w)
        (fderiv ℝ B (X t) w (U t) (U t) / 2) t :=
  ⟨fun h => ⟨h.tangent,h.velocity,h.euler⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem coordinate_affine (C : MetricConnection g)
    (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (hα : ContDiff ℝ ∞ α) :
    CoordinateComplete (stat4 (inCoords v) α (inCoords (chartMetric g))) ↔
      ADM.CompleteTowardInfinity (chartMetric g) := by
  rw [← affine_exterior C hr hv hpos hα]
  simp only [CoordinateComplete,coordinate_pair,
    diagonal_derivative (productField C hv hpos hα).smooth_metric,AffineComplete,affineAt_iff]

end StationaryEnds.Completeness.Spacetime
