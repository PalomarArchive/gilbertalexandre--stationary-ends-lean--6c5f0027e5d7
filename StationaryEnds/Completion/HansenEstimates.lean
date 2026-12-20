module

public import StationaryEnds.Completion.BernsteinScaling
public import StationaryEnds.Completion.FlatRicci

/-!
# All-order Hansen estimates in an exterior chart

The orbit Ricci equation identifies the trace in the Hansen potential
equations with scalar curvature. Its coefficient and derivative estimates
follow from the chart metric. The exterior Bernstein theorem therefore
recovers all derivatives from growth of the potentials alone.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix Bernstein
open ADM (infinity)
open scoped ContDiff

variable {Q : MetricField} {Z : Pair}


theorem rate_zero_mul {c d : Scalar} {p : ℝ} (hc : Bernstein.Rate 0 c) (hd : Bernstein.Rate p d) :
    Bernstein.Rate p (fun x => c x * d x) := by simpa only [zero_add] using hc.mul hd

theorem rate_mul_zero {c d : Scalar} {p : ℝ} (hc : Bernstein.Rate p c) (hd : Bernstein.Rate 0 d) :
    Bernstein.Rate p (fun x => c x * d x) := by simpa only [add_zero] using hc.mul hd

theorem rate_inv {c : Scalar} (hc : Bernstein.Rate 0 c) (ht : Tendsto c infinity (𝓝 1)) :
    Bernstein.Rate 0 (fun x => (c x)⁻¹) := by
  intro n
  rw [neg_zero]
  have hu : ∀ᶠ x in infinity, IsUnit (c x) :=
    (ht.eventually (lt_mem_nhds zero_lt_one)).mono fun _ hx =>
      isUnit_iff_ne_zero.mpr (ne_of_gt hx)
  have hi : Tendsto (fun x => (c x)⁻¹) infinity (𝓝 1) := by
    simpa using ht.inv₀ one_ne_zero
  have hg : Growth cartesian 0 (fun x => Ring.inverse (c x)) := by
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hi.norm.eventually (gt_mem_nhds (show ‖(1:ℝ)‖ < 2 by norm_num))]
      with x hx
    simpa only [Ring.inverse_eq_inv,Real.rpow_zero,mul_one] using hx.le
  have h : Completion.Estimate cartesian n 0 c := by simpa using hc n
  simpa only [Ring.inverse_eq_inv] using h.ring_inverse hu hg

theorem FlatChart.rate (h : FlatChart Q) (i j : Fin 3) :
    Bernstein.Rate 0 (fun y => Q y i j) := by
  intro n
  rw [neg_zero]
  exact h.bound n i j

theorem FlatChart.inverse_rate (h : FlatChart Q) (i j : Fin 3) :
    Bernstein.Rate 0 (fun y => (Q y)⁻¹ i j) := by
  have ht : Tendsto Q infinity (𝓝 (1:Mat3)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr (h.tends k)
  have hl : Tendsto (fun y => (Q y).det) infinity (𝓝 1) := by
    simpa only [id_eq,det_one,Function.comp_def] using
      ((continuous_id.matrix_det (n:=Fin 3) (R:=ℝ)).tendsto 1).comp ht
  have hd : Bernstein.Rate 0 (fun y => (Q y).det) := by
    simp only [Matrix.det_fin_three]
    repeat' first | apply Bernstein.Rate.add | apply Bernstein.Rate.neg |
      apply rate_zero_mul | exact h.rate _ _
  have ha : Bernstein.Rate 0 (fun y => (Q y).adjugate i j) := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp <;>
      repeat' first | apply Bernstein.Rate.add | apply Bernstein.Rate.neg |
        apply rate_zero_mul | exact h.rate _ _
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  exact rate_zero_mul (rate_inv hd hl) ha

/-- Curvature of the exterior Levi-Civita connection in the Cartesian frame. -/
noncomputable def metricCurvature (G I : MetricField) (k l i j : Fin 3) (x : R3) : ℝ :=
  dd i (connection G I k j l) x - dd j (connection G I k i l) x +
    ∑ m, connection G I k i m x * connection G I m j l x -
    ∑ m, connection G I k j m x * connection G I m i l x

theorem christoffel_inCoords (G I : MetricField) (k i j : Fin 3) :
    StationaryEnds.christoffel (inCoords G) (inCoords I) k i j =
      inCoords (connection G I k i j) := by
  funext z
  simp only [StationaryEnds.christoffel,chrAt,dMat_inCoords]
  rfl

theorem riemann_inCoords (G I : MetricField) (k l i j : Fin 3) :
    riemann (inCoords G) (inCoords I) k l i j =
      inCoords (metricCurvature G I k l i j) := by
  funext z
  simp only [riemann,christoffel_inCoords,pd_inCoords]
  rfl

theorem FlatChart.connection_rate (h : FlatChart Q) (k i j : Fin 3) :
    Bernstein.Rate 1 (connection Q (fun x => (Q x)⁻¹) k i j) := by
  have hd (l a b : Fin 3) : Bernstein.Rate 1 (metricD Q l a b) := by
    unfold metricD
    simpa only [zero_add] using (h.rate a b).der l
  unfold connection
  apply Bernstein.Rate.scale
  apply Bernstein.Rate.sum
  intro a
  exact rate_zero_mul (h.inverse_rate _ _) (((hd i a j).add (hd j a i)).sub (hd a i j))

theorem FlatChart.curvature_rate (h : FlatChart Q) (k l i j : Fin 3) :
    Bernstein.Rate 2 (metricCurvature Q (fun x => (Q x)⁻¹) k l i j) := by
  rw [show (2:ℝ)=1+1 by norm_num]
  unfold metricCurvature
  apply Bernstein.Rate.sub
  · apply Bernstein.Rate.add
    · exact ((h.connection_rate _ _ _).der i).sub ((h.connection_rate _ _ _).der j)
    · apply Bernstein.Rate.sum
      intro m
      exact (h.connection_rate _ _ _).mul (h.connection_rate _ _ _)
  · apply Bernstein.Rate.sum
    intro m
    exact (h.connection_rate _ _ _).mul (h.connection_rate _ _ _)

theorem FlatChart.ricci_rate (h : FlatChart Q) (l j : Fin 3) :
    Bernstein.Rate 2 (fun y => ricci (inCoords Q)
      (inCoords (fun x => (Q x)⁻¹)) l j (vec y)) := by
  simp only [ricci, riemann_inCoords]
  exact Bernstein.Rate.sum (g := fun k => metricCurvature Q _ k l k j)
    fun k => h.curvature_rate k l k j

theorem FlatChart.scalar_rate (h : FlatChart Q) :
    Bernstein.Rate 2 (fun y => scalarCurv (inCoords Q)
      (inCoords (fun x => (Q x)⁻¹)) (vec y)) := by
  unfold scalarCurv
  apply Bernstein.Rate.sum
  intro i
  apply Bernstein.Rate.sum
  intro j
  exact rate_zero_mul (h.inverse_rate i j) (h.ricci_rate i j)

theorem PhysicalOrbit.laplacian {z : Coords} (h : PhysicalOrbit Q Z z) (k : Fin 2) :
    metricLapl Q (fun x => (Q x)⁻¹) (Z k) (coordMap z) =
      2 * scalarCurv (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) z * Z k (coordMap z) := by
  have he := h.lap k
  rw [covLap_inCoords] at he
  simp only [scalarCurv,h.ric]
  exact he

noncomputable def principal (Q : MetricField) : Coeff :=
  fun i j y => (Q y)⁻¹ i j

theorem FlatChart.elliptic (h : FlatChart Q) :
    ∀ᶠ x in infinity, Near (principal Q) x := by
  have ht (i j : Fin 3) : ∀ᶠ x in infinity,
      |(Q x)⁻¹ i j - (1:Mat3) i j| ≤ 1/12 :=
    ((Metric.tendsto_nhds.mp (h.inverse_tends i j)) (1/12) (by norm_num)).mono
      fun _ hy => by simpa only [Real.dist_eq] using hy.le
  simpa only [principal,Matrix.one_apply,kd,Near] using
    eventually_all.mpr fun i => eventually_all.mpr (ht i)

/-- The scalar coefficient of the Hansen equations equals twice the
trace of the orbit Ricci tensor. This representation bounds the coefficient
and all its derivatives before any derivative estimate for the potentials. -/
theorem FlatChart.hansen_system (h : FlatChart Q)
    (hs : ∀ᶠ y in infinity, ∀ k, ContDiffAt ℝ ∞ (Z k) y)
    (ho : ∀ᶠ y in infinity, PhysicalOrbit Q Z (vec y)) :
    Bernstein.System (principal Q) Z := by
  refine ⟨h.elliptic,h.inverse_rate,hs,?_⟩
  intro k
  let I := fun x => (Q x)⁻¹
  have hv : Linear false Z 2 (fun x =>
      2 * scalarCurv (inCoords Q) (inCoords I) (vec x) * Z k x) :=
    Linear.val k (h.scalar_rate.scale 2)
  have hg : Linear false Z 2 (fun x => ∑ i, ∑ j, I x i j *
      (∑ l, connection Q I l i j x * dd l (Z k) x)) := by
    simp only [Finset.mul_sum,← mul_assoc]
    apply Linear.sum
    intro i
    apply Linear.sum
    intro j
    apply Linear.sum
    intro l
    apply Linear.first k l
    rw [show (2:ℝ)-1 = 1 by norm_num]
    exact rate_zero_mul (h.inverse_rate i j) (h.connection_rate l i j)
  apply (hv.add hg).congr
  filter_upwards [ho] with x hx
  have he := hx.laplacian k
  rw [coordMap_vec] at he
  rw [← he]
  simp only [opA,principal,metricLapl,I,mul_sub,Finset.sum_sub_distrib,sub_add_cancel]

/-- Scaled interior estimates in a nearly Euclidean chart. No harmonic
coordinate condition or higher-order growth of the potentials is assumed. -/
theorem FlatChart.estimate_hansen {β : ℝ} (h : FlatChart Q)
    (hz : ∀ k, Growth cartesian (-β) (Z k))
    (hs : ∀ᶠ y in infinity, ∀ k, ContDiffAt ℝ ∞ (Z k) y)
    (ho : ∀ᶠ y in infinity, PhysicalOrbit Q Z (vec y))
    (n : ℕ) (k : Fin 2) : Completion.Estimate cartesian n (-β) (Z k) :=
  (h.hansen_system hs ho).estimate hz n k

end Ernst

end StationaryEnds.Completion.Coupled
