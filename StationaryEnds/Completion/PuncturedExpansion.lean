module

public import StationaryEnds.Completion.PuncturedEinsteinErnst

/-!
# The degree-two Einstein–Ernst expansion at the added point

The improved potential bounds make the matter matrix bounded. Substituting
back gives the homogeneous degree-two term of E G, its traced expansion
and the value 6 |U₀|² U₀ of the flat potential source at the origin.
The square-root error bound suffices for the Hölder interpolation argument.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix Punctured

/-- Squared norm of the limiting pair. -/
noncomputable def limitEnergy (c : Fin 2 → ℝ) : ℝ := ∑ k, c k * c k

/-- Homogeneous quadratic term of E G. -/
noncomputable def leading (p₀ : ℝ) (y : R3) : Mat3 :=
  (-2:ℝ) • (p₀ • (‖y‖^2 • (1:Mat3) - vecMulVec (vec y) (vec y)))

theorem leading_homogeneous (p₀ t : ℝ) (y : R3) :
    leading p₀ (t • y) = t^2 • leading p₀ y := by
  ext i j
  simp only [leading, norm_sq_smul, vec_smul, Matrix.smul_apply, Matrix.sub_apply,
    vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem leading_trace (p₀ : ℝ) (y : R3) : (leading p₀ y).trace = -4*p₀*‖y‖^2 := by
  simp only [leading, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_vecMulVec,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [show vec y ⬝ᵥ vec y = ‖y‖^2 from radS_norm y]
  push_cast
  ring

namespace PuncturedSystem

variable {R : ℝ} {U : Pair} {G I : MetricField} {c : Fin 2 → ℝ}

theorem energy_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    Decay 1 (fun x => energy U x - limitEnergy c) := by
  have hd (k : Fin 2) : Decay 1 (fun x => U k x * U k x - c k * c k) := by
    have h1 := ((hc k).value.mul (h.potentials k).value).weaken (by norm_num : (1:ℝ) ≤ 1+0)
    exact (h1.add ((hc k).value.const_mul (c k))).congr (Eventually.of_forall fun _ => by ring)
  simp only [energy,limitEnergy,← Finset.sum_sub_distrib]
  exact Decay.sum (F := fun k x => U k x * U k x - c k * c k) hd

theorem current_bound (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k))
    (i : Fin 3) : Decay 0 (fun y => current U y i) :=
  Decay.sum (F := fun k y => U k y * dd i (U k) y)
    (fun k => (h.potentials k).value.of_mul ((hc k).first i) (by norm_num))

theorem density_expansion (h : PuncturedSystem R U G I) :
    Decay 2 (fun y => (density U y)⁻¹ - 1) := by
  have hd := (((Decay.radial_square.const_mul (-4)).mul h.energy0).mul (density_inverse U)).weaken
    (by norm_num : (2:ℝ) ≤ 2+0+0)
  refine hd.congr (Eventually.of_forall (fun x => ?_))
  have h0 : 0 < density U x := zero_lt_one.trans_le (density_ge U x)
  field_simp
  unfold density
  ring

theorem matterP_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    Decay 1 (fun y => matterP U y - limitEnergy c) := by
  have hd : Decay 1 (fun y => ∑ i, y i * current U y i) :=
    Decay.sum (F := fun i y => y i * current U y i)
      (fun i => (Decay.coord i).of_mul (h.current_bound hc i) (by norm_num))
  have h1 := ((h.energy_expansion hc).add (hd.const_mul 2)).of_mul (density_inverse U)
    (by norm_num : (1:ℝ) ≤ 1+0)
  have h2 := (h.density_expansion.weaken (by norm_num : (1:ℝ) ≤ 2)).const_mul (limitEnergy c)
  refine (h1.add h2).congr (Eventually.of_forall (fun x => ?_))
  simp only [matterP]
  ring

theorem H0 (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    MatDecay 0 (matterH U) :=
  (h.Hbound (fun k i => (hc k).first i)).weaken (by norm_num)

theorem drive_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    MatDecay 3 (fun y => drive (matterP U) (matterH U) G I (metricEuler G) y -
      leading (limitEnergy c) y) := by
  have h1 := h.G0.projection.of_smul (h.matterP_expansion hc)
    (by norm_num : (3:ℝ) ≤ 1+2)
  have h2 := (h.Gquad.of_smul Decay.radial_square (by norm_num : (3:ℝ) ≤ 2+2)).const_smul
    (limitEnergy c)
  have h3 := (((h.H0 hc).K h.near_identity).of_smul Decay.radial_square
    (by norm_num : (3:ℝ) ≤ 2+(0+2))).const_smul 2
  have h4 := (((h1.add h2).add h3).const_smul (-2)).add (h.quadratic.const_smul (1/2))
  refine h4.congr (Eventually.of_forall fun x => ?_)
  simp only [drive,rhsW,leading,sub_smul,smul_sub,smul_add]
  abel

theorem Z_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    MatDecay 3 (fun y => metricEuler G y - leading (limitEnergy c) y) := by
  intro i j
  exact euler_minus_one_leading (L := fun x => leading (limitEnergy c) x i j) h.radius
    (h.Zreg i j) (h.Zrough i j) (fun _ hx => h.radial _ hx i j) (h.drive_quadratic i j)
    (fun t x => congrArg (fun M : Mat3 => M i j) (leading_homogeneous _ t x))
    (h.drive_expansion hc i j)

theorem trace_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    Decay 1 (fun y => stressTrace U I y - 2 * limitEnergy c) := by
  have h1 := Decay.radial_square.of_mul (h.I0.mul (h.H0 hc)).trace
    (by norm_num : (1:ℝ) ≤ 2+(0+0))
  refine (((h.matterP_expansion hc).add h1).const_mul 2).congr
    (Eventually.of_forall fun _ => ?_)
  simp only [stressTrace]
  ring

theorem sigma_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k)) :
    Decay 1 (fun x => (I x * metricEuler G x).trace / (2*‖x‖^2) + 2 * limitEnergy c) := by
  have h1 := h.Iquad.of_mul h.Zquad (by norm_num : (3:ℝ) ≤ 2+2)
  have h2 : MatDecay 3 (fun y => I y * metricEuler G y - leading (limitEnergy c) y) := by
    refine (h1.add (h.Z_expansion hc)).congr (Eventually.of_forall fun x => ?_)
    simp only [sub_mul, one_mul]
    abel
  have h3 := (h2.trace.const_mul (1/2)).of_mul Decay.radial_inverse
    (by norm_num : (1:ℝ) ≤ 3+(-2))
  refine h3.congr ?_
  filter_upwards [eventually_norm_pos] with x hx
  rw [Matrix.trace_sub,leading_trace]
  field_simp
  ring

theorem source_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k))
    (k : Fin 2) : Decay (1/2) (fun y => lapl (U k) y - 6*limitEnergy c*c k) := by
  have h1 := ((h.trace_expansion hc).const_mul 2).sub (h.sigma_expansion hc)
  have h2 := h1.of_mul (h.potentials k).value (by norm_num : (1/2:ℝ) ≤ 1+0)
  have h3 := ((hc k).value.const_mul (6*limitEnergy c)).weaken (by norm_num : (1/2:ℝ) ≤ 1)
  have h4 := h.correction_bound (hc k).first (hc k).second
    (by norm_num : (1/2:ℝ) ≤ 1/2+0) (by norm_num)
  refine ((h2.add h3).add h4).on_punct h.radius ?_
  intro x hx
  simp only [h.flat_source k hx]
  ring

end PuncturedSystem

end Ernst

end StationaryEnds.Completion.Coupled
