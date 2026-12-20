module

public import StationaryEnds.Completeness.AffineEquation

/-!
# Stationary Killing momentum and affine energy

The two first integrals are conserved for the smooth affine spray
even after multiplying the vector field by any fixed scalar. This
includes reversal and arbitrary changes of affine time scale.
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


def energy (B : Event → Bil) (z : State) := B z.1 z.2 z.2

def momentum (B : Event → Bil) (z : State) := -B z.1 z.2 time

lemma spatial_speed (hpos : ∀ x, 0 < v x) (z : State) :
    g z.1.2 z.2.2 z.2.2 = momentum (metric g v A) z ^ 2 +
      energy (metric g v A) z * v z.1.2 := by
  rw [momentum,time_pair,energy,metric_apply]
  simp only [rest,smul_apply,smul_eq_mul]
  have hp := (hpos z.1.2).ne'
  field_simp
  ring

lemma clock_momentum (hpos : ∀ x, 0 < v x) (g : E3 → Bil3) (A : Form) (z : State) :
    z.2.1 = momentum (metric g v A) z / v z.1.2 - A z.1.2 z.2.2 := by
  rw [momentum,time_pair,clock_apply]
  have hp := (hpos z.1.2).ne'
  field_simp
  ring

include S in
theorem Field.time_derivative (x : Event) : fderiv ℝ (metric g v A) x time = 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • time) time 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const time).const_add x
  have h := (S.smooth_metric.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hd
  simp only [zero_smul,add_zero,Function.comp_def] at h
  have hh : (fun t : ℝ => metric g v A (x + t • time)) = (fun _ => metric g v A x) := by
    funext t
    simp [metric,rest,clock,time]
  rw [hh] at h
  exact h.unique (hasDerivAt_const (0:ℝ) (metric g v A x))

variable {k t : ℝ} {z : ℝ → State} {B : Event → Bil}

lemma scaled_tangent (hz : HasDerivAt z (k • spray B (z t)) t) :
    HasDerivAt (fun s => (z s).1) (k • (z t).2) t :=
  (fst ℝ Event Event).hasFDerivAt.comp_hasDerivAt t hz

lemma scaled_velocity (hz : HasDerivAt z (k • spray B (z t)) t) :
    HasDerivAt (fun s => (z s).2)
      (k • (B (z t).1).inverse (force B (z t).1 (z t).2)) t :=
  (snd ℝ Event Event).hasFDerivAt.comp_hasDerivAt t hz

include S in
theorem Field.energy_deriv (hz : HasDerivAt z (k • spray (metric g v A) (z t)) t) :
    HasDerivAt (energy (metric g v A) ∘ z) 0 t := by
  have hb := (S.smooth_metric.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (scaled_tangent hz)
  have hu := scaled_velocity hz
  have hh := (hb.clm_apply hu).clm_apply hu
  simp only [Function.comp_apply,map_smul,add_apply,smul_apply,smul_eq_mul,
    S.symm _ (z t).2 ((metric g v A (z t).1).inverse _),
    (S.invertible _).self_apply_inverse,force_apply] at hh
  convert hh using 1
  · rfl
  ring

include S in
theorem Field.momentum_deriv (hz : HasDerivAt z (k • spray (metric g v A) (z t)) t) :
    HasDerivAt (momentum (metric g v A) ∘ z) 0 t := by
  have hb := (S.smooth_metric.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (scaled_tangent hz)
  have hh := ((hb.clm_apply (scaled_velocity hz)).clm_apply (hasDerivAt_const t time)).neg
  simp only [Function.comp_apply,map_zero,add_zero,map_smul,add_apply,smul_apply,smul_eq_mul,
    (S.invertible _).self_apply_inverse,force_apply,S.time_derivative,zero_apply] at hh
  convert hh using 1
  · rfl
  ring

lemma preserved {H : State → ℝ} (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, HasDerivAt (H ∘ z) 0 s) : H (z t) = H (z 0) := by
  have hi := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hh s hs).hasDerivWithinAt) (C := 0) (by simp) t (right_mem_Icc.mpr ht)
  simpa [sub_eq_zero] using hi

include S in
theorem Field.conserved (ht : 0 ≤ t)
    (hz : ∀ s ∈ Icc 0 t, HasDerivAt z (k • spray (metric g v A) (z s)) s) :
    momentum (metric g v A) (z t) = momentum (metric g v A) (z 0) ∧
    energy (metric g v A) (z t) = energy (metric g v A) (z 0) :=
  ⟨preserved ht (fun _ hs => S.momentum_deriv (hz _ hs)),
    preserved ht (fun _ hs => S.energy_deriv (hz _ hs))⟩

include S in
theorem Field.continuous_energy : Continuous (energy (metric g v A)) :=
  ((S.smooth_metric.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
    continuous_snd

include S in
theorem Field.continuous_momentum : Continuous (momentum (metric g v A)) :=
  (((S.smooth_metric.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
    continuous_const).neg

end StationaryEnds.Completeness.Spacetime
