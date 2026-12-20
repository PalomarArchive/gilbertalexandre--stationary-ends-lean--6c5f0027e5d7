module

public import StationaryEnds.Completion.StationaryOrbit
public import StationaryEnds.Completion.FlatGeometry
public import StationaryEnds.Completion.CoframeChart

/-!
# Coordinate covariance of the stationary norm and twist equations

The pullback identities for Ricci, the scalar Laplacian and the
gradient pairings are combined on the actual metric and inverse.
A smooth cofinal diffeomorphism of exteriors thus preserves the
stationary equations before and after the metric improvement.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open Eikonal
open scoped Matrix

namespace StationaryAt

variable {g gi g' gi' : Coords → Mat3} {Φ Ψ : Coords → Coords} {z : Coords}
  {V W : Coords → ℝ}

theorem pd_product (hv : DifferentiableAt ℝ V (Φ z)) (hw : DifferentiableAt ℝ W (Φ z))
    (hΦ : DifferentiableAt ℝ Φ z) (i j : Fin 3) :
    pd i (fun y => V (Φ y)) z * pd j (fun y => W (Φ y)) z =
      ∑ m, ∑ n, jacMat Φ z m i * jacMat Φ z n j * (pd m V (Φ z) * pd n W (Φ z)) := by
  rw [pd_comp hv hΦ,pd_comp hw hΦ,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by simp only [smul_eq_mul]; ring

theorem invQuad_pull (hg : MetricNear g gi (Φ z)) (hi : gi' z * pullMetric Φ g z = 1)
    (hv : DifferentiableAt ℝ V (Φ z)) (hw : DifferentiableAt ℝ W (Φ z))
    (hΦ : DifferentiableAt ℝ Φ z) :
    invQuad (gi' z) (grad (fun y => V (Φ y)) z) (grad (fun y => W (Φ y)) z) =
      invQuad (gi (Φ z)) (grad V (Φ z)) (grad W (Φ z)) := by
  simp only [invQuad,grad,pd_product hv hw hΦ]
  exact trace_pull hg hi (Matrix.of fun i j => pd i V (Φ z) * pd j W (Φ z))

/-- Covariance of the stationary orbit equations, with arbitrary smooth
coordinate changes and the actual inverse of the pulled-back metric. -/
theorem pull (h : OrbitEquations g gi V W (Φ z))
    (hg : MetricC3 g gi (Φ z)) (hv : ContDiffAt ℝ 2 V (Φ z))
    (hw : ContDiffAt ℝ 2 W (Φ z)) (hΦ : ContDiffAt ℝ 3 Φ z)
    (hp : pullMetric Φ g =ᶠ[𝓝 z] g')
    (hi : ∀ᶠ y in 𝓝 z, gi' y * g' y = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => gi' y i j) z) :
    OrbitEquations g' gi' (fun y => V (Φ y)) (fun y => W (Φ y)) z := by
  have he : ∀ᶠ y in 𝓝 z, gi' y * pullMetric Φ g y = 1 := by
    filter_upwards [hi,hp] with y hy hy' using by rw [hy',hy]
  have hm := hg.metricNear
  have h₁ := hv.differentiableAt (by norm_num)
  have h₂ := hw.differentiableAt (by norm_num)
  have h₃ := hΦ.differentiableAt (by norm_num)
  have hf : ContDiffAt ℝ 2 Φ z := hΦ.of_le (by norm_num)
  have hk := he.self_of_nhds
  constructor
  · intro i j
    rw [← ricci_congr hp (EventuallyEq.refl _ _),ricci_pull hg hΦ hd he,
      pd_product h₁ h₁ h₃,pd_product h₂ h₂ h₃]
    simp only [h.ric,← mul_div_assoc,mul_add,Finset.sum_add_distrib,← Finset.sum_div]
  · rw [← covLap_congr hp rfl,covLap_pull hm hf hv hk,h.norm,
      invQuad_pull hm hk h₁ h₁ h₃,invQuad_pull hm hk h₂ h₂ h₃]
  · rw [← covLap_congr hp rfl,covLap_pull hm hf hw hk,h.twist,
      invQuad_pull hm hk h₁ h₂ h₃]

theorem jac_left (hΦ : DifferentiableAt ℝ Φ z) (hΨ : DifferentiableAt ℝ Ψ (Φ z))
    (he : Ψ ∘ Φ =ᶠ[𝓝 z] id) :
    jacMat Ψ (Φ z) * jacMat Φ z = 1 := by
  have hh : jacMat (Ψ ∘ Φ) z = jacMat Ψ (Φ z) * jacMat Φ z := by
    ext i j
    change pd j (fun y => Ψ (Φ y) i) z = _
    rw [pd_comp (f := fun y => Ψ y i) (differentiableAt_pi.mp hΨ i) hΦ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← hh]
  ext i j
  rw [jacMat_apply_eq (hΨ.comp z hΦ),he.fderiv_eq,fderiv_id,
    ContinuousLinearMap.id_apply,Matrix.one_apply]
  simp [Pi.single_apply]

theorem pull_positive (hg : (g (Φ z)).PosDef) (hΦ : DifferentiableAt ℝ Φ z)
    (hΨ : DifferentiableAt ℝ Ψ (Φ z)) (he : Ψ ∘ Φ =ᶠ[𝓝 z] id) :
    (pullMetric Φ g z).PosDef := by
  have hj : Function.Injective (jacMat Φ z).mulVec := by
    intro u v h
    have hh := congrArg (jacMat Ψ (Φ z)).mulVec h
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,jac_left hΦ hΨ he,
      Matrix.one_mulVec,Matrix.one_mulVec] at hh
    exact hh
  simpa only [pullMetric,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hg.conjTranspose_mul_mul_same hj

theorem pull_smooth {m : WithTop ℕ∞} (hg : ∀ i j, ContDiffAt ℝ m (fun y => g y i j) (Φ z))
    (hΦ : ContDiffAt ℝ (m+1) Φ z)
    (hp : pullMetric Φ g =ᶠ[𝓝 z] g') (i j : Fin 3) :
    ContDiffAt ℝ m (fun y => g' y i j) z := by
  have hj (i j : Fin 3) := contDiffAt_jacMat (m:=m) hΦ le_rfl i j
  have hs : ContDiffAt ℝ m Φ z := hΦ.of_le le_self_add
  refine ContDiffAt.congr_of_eventuallyEq (f:=fun y => pullMetric Φ g y i j) ?_ ?_
  · simp only [pullMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ =>
      (hj a i).mul ((hg a b).comp z hs)).mul (hj b j)
  · filter_upwards [hp] with y hy using by rw [hy]

theorem pull_literal (h : OrbitEquations g gi V W (Φ z))
    (hg : MetricC3 g gi (Φ z)) (hv : ContDiffAt ℝ 2 V (Φ z))
    (hw : ContDiffAt ℝ 2 W (Φ z)) (hΦ : ContDiffAt ℝ 3 Φ z)
    (hp : pullMetric Φ g =ᶠ[𝓝 z] g')
    (hi : ∀ᶠ y in 𝓝 z, (g' y).PosDef) :
    OrbitEquations g' (fun y => (g' y)⁻¹) (fun y => V (Φ y)) (fun y => W (Φ y)) z := by
  refine pull h hg hv hw hΦ hp ?_ ?_
  · exact hi.mono fun _ hy => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy.det_pos.ne')
  · have hs := pull_smooth (m:=1) (fun i j => (hg.smooth i j).of_le (by norm_num))
      (hΦ.of_le (by norm_num)) hp
    exact fun i j => (contDiffAt_inv_entries hs hi.self_of_nhds.det_pos.ne' i j).differentiableAt
      one_ne_zero

variable {e : OpenPartialHomeomorph R3 R3} {x : R3} {Q : MetricField} {v w : Scalar}

theorem changed_pull (Q : MetricField) (h : DifferentiableAt ℝ e.symm (coordMap z)) :
    pullMetric (ADM.inCoords e.symm) (inCoords Q) z = inCoords (changedMetric Q e) z := by
  refine ADM.pullMetric_coords (q:=inCoords (changedMetric Q e)) h ?_
  intro u v
  change physicalForm (chartMetric (pullForm (physicalForm Q) e.symm)) (coordMap z) u v = _
  rw [chartMetric_field]
  rfl

theorem coordinate_inverse (hx : coordMap z ∈ e.target) :
    ADM.inCoords e ∘ ADM.inCoords e.symm =ᶠ[𝓝 z] id := by
  filter_upwards [coordMap.continuous.continuousAt.eventually (e.open_target.mem_nhds hx)]
    with y hy
  change vec (e (e.symm (coordMap y))) = y
  rw [e.right_inv hy,vec_coordMap]

theorem changed_positive (h : (Q (e.symm (coordMap z))).PosDef)
    (hx : coordMap z ∈ e.target) (hf : ContDiffAt ℝ 1 e.symm (coordMap z))
    (he : ContDiffAt ℝ 1 e (e.symm (coordMap z))) :
    (inCoords (changedMetric Q e) z).PosDef := by
  rw [← changed_pull Q (hf.differentiableAt one_ne_zero)]
  exact pull_positive h ((ADM.smooth_inCoords hf).differentiableAt one_ne_zero)
    ((ADM.smooth_inCoords he).differentiableAt one_ne_zero) (coordinate_inverse hx)

/-- Pointwise coordinate covariance. Both metrics and both inverses
are the literal coordinate fields, without an independent target metric. -/
theorem change_at (hx : x ∈ e.target) (he : ContDiffAt ℝ 1 e (e.symm x))
    (hf : ContDiffAt ℝ ∞ e.symm x) (ho : ∀ᶠ y in 𝓝 (e.symm x), StationaryAt Q v w y)
    (hq : ∀ i j, ContDiffAt ℝ 3 (fun y => Q y i j) (e.symm x)) :
    StationaryAt (changedMetric Q e) (v ∘ e.symm) (w ∘ e.symm) x := by
  have hf₁ : ContDiffAt ℝ 1 e.symm x := hf.of_le (by simp)
  have hp : ∀ᶠ y in 𝓝 x, (Q (e.symm y)).PosDef :=
    hf.continuousAt.eventually (ho.mono fun _ hy => hy.positive)
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 e (e.symm y) :=
    hf.continuousAt.eventually (he.eventually (by simp))
  have hh : ∀ᶠ y in 𝓝 x, y ∈ e.target := e.open_target.mem_nhds hx
  have hloc : ∀ᶠ z in 𝓝 (vec x), coordMap z ∈ e.target ∧ ContDiffAt ℝ 1 e.symm (coordMap z) ∧
      ContDiffAt ℝ 1 e (e.symm (coordMap z)) ∧ (Q (e.symm (coordMap z))).PosDef :=
    coordMap.continuous.continuousAt.eventually (hh.and ((hf₁.eventually (by simp)).and (ht.and hp)))
  have hpos : ∀ᶠ z in 𝓝 (vec x), (inCoords (changedMetric Q e) z).PosDef :=
    hloc.mono fun _ hy => changed_positive hy.2.2.2 hy.1 hy.2.1 hy.2.2.1
  have hmetric : pullMetric (ADM.inCoords e.symm) (inCoords Q) =ᶠ[𝓝 (vec x)]
      inCoords (changedMetric Q e) :=
    hloc.mono fun _ hy => changed_pull Q (hy.2.1.differentiableAt one_ne_zero)
  have hm := metricC3_inCoords (G:=Q) (I:=fun y => (Q y)⁻¹)
    (z:=ADM.inCoords e.symm (vec x)) hq
    (ho.mono fun _ hy => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.positive.det_pos.ne'))
    (ho.mono fun _ hy => hy.positive.isHermitian)
  have hs := ho.self_of_nhds
  refine ⟨hpos.self_of_nhds,hs.lapse,hs.norm.comp x hf,hs.potential.comp x hf,?_⟩
  exact pull_literal (V:=inCoords v) (W:=inCoords w) hs.orbit hm
    ((hs.norm.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
      (ADM.inCoords e.symm (vec x)) coordMap.contDiff.contDiffAt)
    ((hs.potential.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
      (ADM.inCoords e.symm (vec x)) coordMap.contDiff.contDiffAt)
    (ADM.smooth_inCoords (hf.of_le (by simp))) hmetric hpos

/-- A cofinal smooth chart change preserves the stationary equations.
No asymptotic assumptions on the new metric are required. -/
theorem change (ht : ∀ᶠ y in infinity, y ∈ e.target)
    (hb : Tendsto e.symm infinity infinity)
    (hs : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ e x)
    (hi : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ e.symm y)
    (ho : ∀ᶠ x in infinity, StationaryAt Q v w x)
    (hq : ∀ᶠ x in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) :
    ∀ᶠ x in infinity, StationaryAt (changedMetric Q e) (v ∘ e.symm) (w ∘ e.symm) x := by
  filter_upwards [ht,hi,hb.eventually hs,hb.eventually (ADM.eventually_local ho),
    hb.eventually hq] with x hx hi' hs' ho' hq'
  exact change_at hx (hs'.of_le (by simp)) hi' ho' fun i j => (hq' i j).of_le (by simp)

theorem improved (h : ImprovedExterior Q e) (ht : FlatChart Q)
    (ho : ∀ᶠ x in infinity, StationaryAt Q v w x) :
    ∀ᶠ x in infinity, StationaryAt (changedMetric Q e) (v ∘ e.symm) (w ∘ e.symm) x :=
  change h.target h.backward h.smooth h.smooth_inv ho ht.smooth

end StationaryAt

end StationaryEnds.Completion.Coupled.Ernst
