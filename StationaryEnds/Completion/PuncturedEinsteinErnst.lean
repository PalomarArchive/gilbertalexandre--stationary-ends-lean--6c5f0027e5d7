module

public import StationaryEnds.Completion.PuncturedMetric

/-!
# First pass through the punctured Einstein–Ernst system

The physical fields need no prescribed values at zero. The Euler equation
first gives quadratic decay of E G, the metric perturbation and its inverse.
In the potential equation the initial first metric derivative bound then
gives |ΔU| = O(r⁻¹ᐟ²). The weighted Green estimate and interpolation improve
the bounds on both derivatives of U.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix Punctured

/-- Punctured assumptions on the metric in the compactifying chart.
Only its value and first derivative need initial weighted estimates. -/
structure RoughMetric (R : ℝ) (G I : MetricField) : Prop where
  regular : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) (punct R)
  inverse : ∀ y ∈ punct R, G y * I y = 1
  value : ∀ i j, Decay (3/2) (fun y => G y i j - (1:Mat3) i j)
  first : ∀ a i j, Decay (1/2) (dd a (fun y => G y i j))

/-- The unfactored physical system, before adding a point. No regularity,
normalization or field equation is imposed at the missing point. -/
structure PuncturedSystem (R : ℝ) (U : Pair) (G I : MetricField) : Prop where
  radius : 0 < R
  metric : RoughMetric R G I
  potentials : ∀ k, Rough R (U k)
  radial : ∀ y ∈ punct R, ∀ i j,
    euler (fun z => metricEuler G z i j) y - metricEuler G y i j =
      drive (matterP U) (matterH U) G I (metricEuler G) y i j
  potential : PotentialEquation R U G I (metricEuler G)

variable {R : ℝ} {U : Pair} {G I : MetricField} {y : R3}

namespace PuncturedSystem

theorem inv (h : PuncturedSystem R U G I) :
    ∀ᶠ y in 𝓝[≠] (0:R3), G y * I y = 1 :=
  (eventually_punct h.radius).mono (fun _ hy => h.metric.inverse _ hy)

theorem tendsto_G (h : PuncturedSystem R U G I) (i j : Fin 3) :
    Tendsto (fun x => G x i j) (𝓝[≠] 0) (𝓝 ((1:Mat3) i j)) :=
  MatDecay.limit (M := G) h.metric.value (by norm_num) i j

theorem near_identity (h : PuncturedSystem R U G I) :
    ∀ᶠ y in 𝓝[≠] (0:R3), Entries (G y) 2 ∧ Entries (I y) 2 :=
  MatDecay.entries_pair h.metric.value (by norm_num) h.inv

theorem G0 (h : PuncturedSystem R U G I) : MatDecay 0 G :=
  fun i j => Decay.bounded zero_le_two (h.near_identity.mono fun _ hx => hx.1.le i j)

theorem I0 (h : PuncturedSystem R U G I) : MatDecay 0 I :=
  fun i j => Decay.bounded zero_le_two (h.near_identity.mono fun _ hx => hx.2.le i j)

theorem Zrough (h : PuncturedSystem R U G I) : MatDecay (3/2) (metricEuler G) := by
  intro i j
  exact (euler_decay h.radius ((h.metric.regular i j).differentiableOn (by norm_num))
    (fun a => h.metric.first a i j)).weaken (by norm_num)

theorem Zreg (h : PuncturedSystem R U G I) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun y => metricEuler G y i j) (punct R) :=
  euler_regular (h.metric.regular i j)

theorem Γrough (h : PuncturedSystem R U G I) (k i j : Fin 3) :
    Decay (1/2) (connection G I k i j) := by
  refine Decay.const_mul (Decay.sum (F := fun a y => I y k a *
    (metricD G i a j y + metricD G j a i y - metricD G a i j y)) ?_) (1/2)
  exact fun a => (h.I0 k a).of_mul (((h.metric.first i a j).add
    (h.metric.first j a i)).sub (h.metric.first a i j)) (by norm_num)

theorem energy0 (h : PuncturedSystem R U G I) : Decay 0 (energy U) :=
  Decay.sum (F := fun k y => U k y * U k y) (fun k =>
    (h.potentials k).value.of_mul (h.potentials k).value (by norm_num))

theorem current_rough (h : PuncturedSystem R U G I) (i : Fin 3) :
    Decay (-1) (fun y => current U y i) :=
  Decay.sum (F := fun k y => U k y * dd i (U k) y) (fun k =>
    (h.potentials k).value.of_mul ((h.potentials k).first i) (by norm_num))

end PuncturedSystem

theorem density_ge (U : Pair) (x : R3) : 1 ≤ density U x := by
  have hp : 0 ≤ energy U x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  exact le_add_of_nonneg_right (by positivity : 0 ≤ 4*‖x‖^2 * energy U x)

theorem density_inverse (U : Pair) : Decay 0 (fun x => (density U x)⁻¹) := by
  refine Decay.bounded zero_le_one (Eventually.of_forall fun x => ?_)
  have h := density_ge U x
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
  exact inv_le_one_of_one_le₀ h

namespace PuncturedSystem

theorem matterP_rough (h : PuncturedSystem R U G I) : Decay 0 (matterP U) := by
  have hc : Decay 0 (fun y => ∑ i, y i * current U y i) :=
    Decay.sum (F := fun i y => y i * current U y i) (fun i =>
      (Decay.coord i).of_mul (h.current_rough i) (by norm_num))
  unfold matterP
  simpa only [div_eq_mul_inv] using
    (h.energy0.add (hc.const_mul 2)).of_mul (density_inverse U) (by norm_num : (0:ℝ) ≤ 0+0)

theorem Hbound (h : PuncturedSystem R U G I) {a : ℝ}
    (hd : ∀ k i, Decay a (dd i (U k))) : MatDecay (a+a) (matterH U) := by
  have hv (i : Fin 3) : Decay a (fun y => current U y i) :=
    Decay.sum (F := fun k y => U k y * dd i (U k) y) (fun k =>
      (h.potentials k).value.of_mul (hd k i) (by simp))
  have hs : Decay 2 (fun y => 4 * ‖y‖^2 / density U y) := by
    simpa only [div_eq_mul_inv] using (Decay.radial_square.const_mul 4).of_mul
      (density_inverse U) (by norm_num : (2:ℝ) ≤ 2+0)
  intro i j
  have hh : Decay (a+a) (fun y => ∑ k, dd i (U k) y * dd j (U k) y) :=
    Decay.sum (F := fun k y => dd i (U k) y * dd j (U k) y)
      (fun k => (hd k i).mul (hd k j))
  exact hh.sub (hs.of_mul ((hv i).mul (hv j)) (by linarith))

theorem Hrough (h : PuncturedSystem R U G I) : MatDecay (-2) (matterH U) :=
  (h.Hbound (fun k i => (h.potentials k).first i)).weaken (by norm_num)

/-- The unfactored curvature projection is bounded despite the rough
derivative bounds on the potentials. -/
theorem Krough (h : PuncturedSystem R U G I) :
    MatDecay 0 (fun y => KopR (‖y‖^2) (vec y) (G y) (I y) (matterH U y)) :=
  (h.Hrough.K h.near_identity).weaken (by norm_num)

theorem quadratic (h : PuncturedSystem R U G I) :
    MatDecay 3 (fun y => metricEuler G y * I y * metricEuler G y) :=
  ((h.Zrough.mul h.I0).mul h.Zrough).weaken (by norm_num)

theorem drive_quadratic (h : PuncturedSystem R U G I) :
    MatDecay 2 (drive (matterP U) (matterH U) G I (metricEuler G)) :=
  (((h.G0.projection.of_smul h.matterP_rough (by norm_num : (2:ℝ) ≤ 0+2)).add
    ((h.Krough.of_smul Decay.radial_square (by norm_num)).const_smul 2)).const_smul (-2)).add
      ((h.quadratic.weaken (by norm_num)).const_smul (1/2))

theorem Zquad (h : PuncturedSystem R U G I) : MatDecay 2 (metricEuler G) := by
  intro i j
  exact euler_minus_one_gain h.radius (h.Zreg i j) (h.Zrough i j)
    (fun _ hx => h.radial _ hx i j) (h.drive_quadratic i j)

theorem Gquad (h : PuncturedSystem R U G I) : MatDecay 2 (fun x => G x - 1) :=
  fun i j => euler_quadratic_gain h.radius (h.metric.regular i j)
    (h.tendsto_G i j) (h.Zquad i j)

theorem Iquad (h : PuncturedSystem R U G I) : MatDecay 2 (fun x => I x - 1) :=
  MatDecay.inv_sub h.Gquad h.I0 h.inv

theorem trace_rough (h : PuncturedSystem R U G I) : Decay 0 (stressTrace U I) :=
  (h.matterP_rough.add (Decay.radial_square.of_mul (h.I0.mul h.Hrough).trace (by norm_num))).const_mul 2

theorem sigma_rough (h : PuncturedSystem R U G I) :
    Decay 0 (fun x => (I x * metricEuler G x).trace / (2*‖x‖^2)) := by
  have hd := ((h.I0.mul h.Zquad).trace.const_mul (1/2)).of_mul Decay.radial_inverse
    (by norm_num : (0:ℝ) ≤ (0+2)+(-2))
  exact hd.congr (Eventually.of_forall fun _ => by ring)

end PuncturedSystem

/-- The metric correction to the flat scalar Laplacian. -/
noncomputable def correction (G I : MetricField) (u : Scalar) (y : R3) : ℝ :=
  ∑ i, ∑ j, (I y i j * (∑ a, connection G I a i j y * dd a u y) -
    (I y - 1) i j * dd i (dd j u) y)

theorem correction_eq (G I : MetricField) (u : Scalar) (y : R3) :
    correction G I u y = lapl u y - metricLapl G I u y := by
  have h : lapl u y = ∑ i, ∑ j, (1:Mat3) i j * dd i (dd j u) y := by
    simp [lapl,Matrix.one_apply]
  rw [correction,h,metricLapl]
  simp only [Matrix.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

namespace PuncturedSystem

theorem correction_bound (h : PuncturedSystem R U G I) {u : Scalar} {a b c : ℝ}
    (h1 : ∀ i, Decay a (dd i u)) (h2 : ∀ i j, Decay b (dd i (dd j u)))
    (ha : c ≤ 1/2+a) (hb : c ≤ 2+b) : Decay c (correction G I u) := by
  have hc (i j : Fin 3) : Decay c (fun y => ∑ k, connection G I k i j y * dd k u y) :=
    Decay.sum (F := fun k y => connection G I k i j y * dd k u y)
      (fun k => (h.Γrough k i j).of_mul (h1 k) ha)
  let term := fun i j y => I y i j * (∑ a, connection G I a i j y * dd a u y) -
    (I y - 1) i j * dd i (dd j u) y
  have ht (i j : Fin 3) : Decay c (term i j) :=
    ((h.I0 i j).of_mul (hc i j) (by simp : c ≤ 0+c)).sub
      ((h.Iquad i j).of_mul (h2 i j) hb)
  exact Decay.sum (F := fun i y => ∑ j, term i j y) (fun i => Decay.sum (F := term i) (ht i))

theorem flat_source (h : PuncturedSystem R U G I) (k : Fin 2) :
    EqOn (lapl (U k)) (fun y =>
      (2 * stressTrace U I y - (I y * metricEuler G y).trace / (2*‖y‖^2)) * U k y +
        correction G I (U k) y) (punct R) := by
  intro y hy
  simp only [correction_eq, h.potential k y hy]
  ring

theorem lapl_rough (h : PuncturedSystem R U G I) (k : Fin 2) : Decay (-(1/2)) (lapl (U k)) := by
  have h1 := ((h.trace_rough.const_mul 2).sub h.sigma_rough).of_mul
    (h.potentials k).value (by norm_num : (-(1/2):ℝ) ≤ 0+0)
  have h2 := h.correction_bound (h.potentials k).first (h.potentials k).second
    (by norm_num : (-(1/2):ℝ) ≤ 1/2+(-1)) (by norm_num)
  exact (h1.add h2).on_punct h.radius (h.flat_source k)

theorem improved (h : PuncturedSystem R U G I) :
    ∃ c : Fin 2 → ℝ, ∀ k, Improved (U k) (c k) := by
  choose c hc using fun k => improved_of_lapl h.radius (h.potentials k) (h.lapl_rough k)
  exact ⟨c,hc⟩

end PuncturedSystem

end Ernst

end StationaryEnds.Completion.Coupled
