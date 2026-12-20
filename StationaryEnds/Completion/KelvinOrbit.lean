module

public import StationaryEnds.Completion.KelvinEntry
public import StationaryEnds.Completion.PhysicalOrbitCoordinates

/-! # Pulling the physical equations into the Kelvin chart

The coordinate map is the outgoing geodesic chart composed with inversion.
The reflection in the derivative of inversion cancels because the
straightened metric has the radial eigenvector with eigenvalue one.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Metric Set Matrix Elliptic Punctured
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The original metric on physical Euclidean vectors. -/
noncomputable def physicalForm (Q : MetricField) (x : R3) : SpatialForm := matBil (Q x)

/-- The two changes of coordinates as a single coordinate map. -/
noncomputable def radialChange (Y : R3 → R3) : Coords → Coords := ADM.inCoords Y ∘ kelvin

/-- The third component of the physical field is fixed by its positive
hyperboloid branch. -/
noncomputable def physicalY (Z : Pair) (z : Coords) : Coords :=
  ![inCoords (Z 0) z, inCoords (Z 1) z,
    Real.sqrt (1 + 4 * ((inCoords (Z 0) z)^2 + (inCoords (Z 1) z)^2)) / 2]

noncomputable def pulledG (Q : MetricField) (Y : R3 → R3) : MetricField :=
  compactMetric (pullForm (physicalForm Q) Y)

noncomputable def pulledU (Z : Pair) (Y : R3 → R3) : Pair :=
  fun k => compactPotential (fun x => Z k (Y x))

variable {Y : R3 → R3} {Q G : MetricField} {Z U : Pair} {z : Coords} {R : ℝ}

theorem radialChange_apply (Y : R3 → R3) (z : Coords) :
    coordMap (radialChange Y z) = Y (ADM.invert (coordMap z)) := by
  change Y (toLpL (kelvin z)) = _
  rw [ADM.coord_inversion]
  rfl

theorem reflect_radial {A : Mat3} (hs : Aᵀ = A) (hr : A *ᵥ z = z)
    (hz : radS z ≠ 0) : reflMat z * A * reflMat z = A := by
  have hv : z ᵥ* A = z := by rw [← Matrix.mulVec_transpose,hs,hr]
  have he : reflMat z * A = A * reflMat z := by
    rw [reflMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec, hv, hr]
  rw [he, Matrix.mul_assoc, reflMat_mul_self hz, Matrix.mul_one]

private theorem matBil_eval (B : SpatialForm) :
    matBil (Matrix.of fun i j => B (ev i) (ev j)) = B := by
  have ex (x : R3) : (∑ i, x i • ev i) = x := by
    ext j
    simp [ev, Pi.single_apply]
  ext u v
  rw [matBil_apply]
  conv_rhs => rw [← ex u, ← ex v]
  simp only [Matrix.of_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem pulledG_change (hz : z ≠ 0)
    (hy : DifferentiableAt ℝ Y (ADM.invert (coordMap z))) :
    pullMetric (ADM.inCoords Y) (inCoords Q) (kelvin z) = inCoords (pulledG Q Y) z := by
  have hy' : DifferentiableAt ℝ Y (toLpL (kelvin z)) := by rw [ADM.coord_inversion]; exact hy
  refine ADM.pullMetric_coords (q := fun _ => inCoords (pulledG Q Y) z) hy' ?_
  intro u v
  rw [ADM.form,ADM.form,inCoords,pulledG,compactMetric,ite_eq_right (show coordMap z ≠ 0 from ADM.toLpL_ne_zero hz),
    matBil_eval,pullForm_apply,ADM.coord_inversion]
  rfl

theorem pullMetric_radialChange (hz : z ≠ 0)
    (hy : ContDiffAt ℝ 1 Y (ADM.invert (coordMap z)))
    (hs : (inCoords (pulledG Q Y) z)ᵀ = inCoords (pulledG Q Y) z)
    (hr : inCoords (pulledG Q Y) z *ᵥ z = z) :
    pullMetric (radialChange Y) (inCoords Q) z =
      StationaryEnds.confMetric invSq (inCoords (pulledG Q Y)) z := by
  have hn := radS_ne_zero_of_ne hz
  have h1 : DifferentiableAt ℝ (ADM.inCoords Y) (kelvin z) := by
    have h : ContDiffAt ℝ 1 Y (toLpL (kelvin z)) := by
      rw [ADM.coord_inversion]
      exact hy
    exact (ADM.smooth_inCoords h).differentiableAt one_ne_zero
  rw [radialChange, ADM.pullMetric_comp _ h1
    ((contDiffAt_kelvin (k:=1) hn).differentiableAt one_ne_zero), pullMetric, jacMat_kelvin hn,
    Matrix.transpose_smul,reflMat_transpose,pulledG_change hz (hy.differentiableAt one_ne_zero),
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,reflect_radial hs hr hn,
    StationaryEnds.confMetric,invSq,radS_eq_sqR]
  rw [sq, mul_inv]

theorem pulledU_change (Z : Pair) (Y : R3 → R3) (hz : z ≠ 0) (k : Fin 2) :
    Real.sqrt (sqR z) * inCoords (pulledU Z Y k) z =
      inCoords (Z k) (radialChange Y z) := by
  rw [sqR_coordMap, Real.sqrt_sq (norm_nonneg _), inCoords, inCoords,
    pulledU, compactPotential, radialChange_apply]
  have hn : ‖coordMap z‖ ≠ 0 := norm_ne_zero_iff.mpr (ADM.toLpL_ne_zero hz)
  field_simp

theorem physicalY_change (Z : Pair) (Y : R3 → R3) (hz : z ≠ 0) :
    ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1)) z =
      physicalY Z (radialChange Y z) := by
  rw [ernstY, physicalY, ← pulledU_change Z Y hz 0, ← pulledU_change Z Y hz 1,
    ernstPF, mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ sqR z by rw [sqR_coordMap]; positivity)]
  congr 5
  ring

theorem radialChange_smooth {k : WithTop ℕ∞} (hz : z ≠ 0)
    (hy : ContDiffAt ℝ k Y (ADM.invert (coordMap z))) :
    ContDiffAt ℝ k (radialChange Y) z := by
  have hn := radS_ne_zero_of_ne hz
  have h : ContDiffAt ℝ k Y (toLpL (kelvin z)) := by rw [ADM.coord_inversion]; exact hy
  exact (ADM.smooth_inCoords h).comp z (contDiffAt_kelvin hn)

/-- The physical equations before either coordinate change. -/
structure PhysicalOrbit (Q : MetricField) (Z : Pair) (z : Coords) : Prop where
  ric : ∀ i j, ricci (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) i j z =
    stressT minkowski21L (physicalY Z) i j z
  lap : ∀ k, covLap (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (inCoords (Z k)) z =
    2 * curvedTrace (inCoords (fun y => (Q y)⁻¹)) minkowski21L (physicalY Z) z *
      inCoords (Z k) z

theorem physicalY_smooth (hz : ∀ k, ContDiffAt ℝ 2 (inCoords (Z k)) z) :
    ContDiffAt ℝ 2 (physicalY Z) z := by
  have he : ContDiffAt ℝ 2 (fun x => 1 + 4 * ((inCoords (Z 0) x)^2 + (inCoords (Z 1) x)^2)) z :=
    contDiffAt_const.add (contDiffAt_const.mul (((hz 0).pow 2).add ((hz 1).pow 2)))
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact (he.sqrt (by positivity)).div_const 2

private theorem posDef_symm {A : Mat3} (h : A.PosDef) : Aᵀ = A := by
  simpa using h.isHermitian.eq

theorem coord_ne_zero (hz : coordMap z ∈ punct R) : z ≠ 0 :=
  fun he => hz.2 (by simp [he])

theorem physical_metricC3 (h : KelvinBounds R G U) (hz : coordMap z ∈ punct R) :
    MetricC3 (StationaryEnds.confMetric invSq (inCoords G))
      (confInv invSq (inCoords (fun y => (G y)⁻¹))) z := by
  have hs := (isOpen_punct R).mem_nhds hz
  have hc : MetricC3 (inCoords G) (inCoords (fun y => (G y)⁻¹)) z := by
    refine metricC3_inCoords (fun i j => (h.smoothMetric _ hz i j).of_le (by norm_num)) ?_ ?_
    · exact (eventually_mem_set.mpr hs).mono fun y hy => h.metric.inverse y hy
    · exact (eventually_mem_set.mpr hs).mono fun y hy => posDef_symm (h.positive y hy)
  exact hc.conf (contDiffAt_invSq (coord_ne_zero hz)) (invSq_ne_zero (coord_ne_zero hz))

theorem pulledG_local (h : KelvinBounds R (pulledG Q Y) U) (hz : coordMap z ∈ punct R)
    (hy : ContDiffAt ℝ 3 Y (ADM.invert (coordMap z))) :
    pullMetric (radialChange Y) (inCoords Q) =ᶠ[𝓝 z]
      StationaryEnds.confMetric invSq (inCoords (pulledG Q Y)) := by
  have hi := (ADM.invert_smooth (show coordMap z ≠ 0 from hz.2)).continuousAt.comp
    (f := coordMap) coordMap.continuous.continuousAt
  filter_upwards [coordMap.continuous.continuousAt.eventually ((isOpen_punct R).mem_nhds hz),
    hi.eventually (hy.eventually (by simp))] with w hw he
  exact pullMetric_radialChange (coord_ne_zero hw) (he.of_le (by norm_num))
    (posDef_symm (h.positive _ hw)) (h.radial _ hw)

/-- Covariance uses the genuine inverse of the compactified metric on the
punctured ball. -/
theorem PhysicalOrbit.change
    (h : PhysicalOrbit Q Z (radialChange Y z))
    (hq : MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (radialChange Y z))
    (hr : ∀ k, ContDiffAt ℝ 2 (inCoords (Z k)) (radialChange Y z))
    (hb : KelvinBounds R (pulledG Q Y) (pulledU Z Y))
    (hz : coordMap z ∈ punct R)
    (hy : ContDiffAt ℝ 3 Y (ADM.invert (coordMap z))) :
    CoordinateOrbit (pulledG Q Y) (fun y => (pulledG Q Y y)⁻¹) (pulledU Z Y) z := by
  have hp := pulledG_local hb hz hy
  have hg := physical_metricC3 hb hz
  have hd := (physicalY_smooth hr).differentiableAt (by norm_num)
  have hf := radialChange_smooth (coord_ne_zero hz) hy
  have hd' := hf.differentiableAt (by norm_num)
  have hinv : ∀ᶠ w in 𝓝 z, confInv invSq (inCoords (fun y => (pulledG Q Y y)⁻¹)) w *
      pullMetric (radialChange Y) (inCoords Q) w = 1 := by
    filter_upwards [hg.inv,hp] with w hi he
    rw [he]; exact mul_eq_one_comm.mp hi
  have he : ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1)) =ᶠ[𝓝 z]
      (fun w => physicalY Z (radialChange Y w)) := by
    filter_upwards [eventually_ne_nhds (coord_ne_zero hz)] with w hw
    exact physicalY_change Z Y hw
  have hs (i j : Fin 3) : stressT minkowski21L
      (ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1))) i j z =
      stressT minkowski21L (fun w => physicalY Z (radialChange Y w)) i j z := by
    simp only [stressT,pd_congr he]
  constructor
  · intro i j
    rw [← ricci_congr hp (EventuallyEq.refl _ _), ricci_pull hq hf hg.metricNear.diffInv hinv,
      hs, stressT_pull _ hd hd']
    simp only [h.ric]
  · intro k
    have hu : (fun w => Real.sqrt (sqR w) * inCoords (pulledU Z Y k) w) =ᶠ[𝓝 z]
        (fun w => inCoords (Z k) (radialChange Y w)) := by
      filter_upwards [eventually_ne_nhds (coord_ne_zero hz)] with w hw
      exact pulledU_change Z Y hw k
    have ht (I : Coords → Mat3) : curvedTrace I minkowski21L
        (ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1))) z =
        curvedTrace I minkowski21L (fun w => physicalY Z (radialChange Y w)) z := by
      simp only [curvedTrace,hs]
    rw [← covLap_congr hp rfl,covLap_congr_fun hu,
      covLap_pull hq.metricNear (hf.of_le (by norm_num)) (hr k) hinv.self_of_nhds,
      ht,curvedTrace_pull _ hq.metricNear hinv.self_of_nhds hd hd',
      pulledU_change Z Y (coord_ne_zero hz)]
    exact h.lap k

/-- Cartesian derivative estimates are measured componentwise, in the given
physical chart. The inverse metric and its regularity follow from the
bounds on the covariant coefficients. -/
structure PhysicalEnd (n : ℕ) (Q : MetricField) (Z : Pair) : Prop where
  symmetric : ∀ᶠ y in ADM.infinity, (Q y)ᵀ = Q y
  metric : ∀ i j, Completion.Estimate cartesian n (-(3/2))
    (fun y => Q y i j - (1:Mat3) i j)
  potential : ∀ k, Completion.Estimate cartesian n (-1) (Z k)
  orbit : ∀ᶠ y in ADM.infinity, PhysicalOrbit Q Z (vec y)

namespace PhysicalEnd

variable {n : ℕ} (h : PhysicalEnd n Q Z)
include h

theorem symmetric_form :
    ∀ᶠ y in ADM.infinity, ∀ v w, physicalForm Q y v w = physicalForm Q y w v := by
  filter_upwards [h.symmetric] with y he
  exact ADM.form_symm (q := inCoords Q) (x:=y) he

theorem form_estimate : Completion.Estimate cartesian n (-(3/2))
    (fun y => physicalForm Q y - flatForm) := by
  have hi : flatForm = matBil 1 := by ext v w; exact (ADM.form_identity v w).symm
  have hk (i j : Fin 3) : Completion.Estimate cartesian n (-(3/2))
      (fun y => (Q y i j - (1:Mat3) i j) • eij i j) := by
    exact (h.metric i j).map ((1 : ℝ →L[ℝ] ℝ).smulRight (eij i j))
  have hf (i : Fin 3) : Completion.Estimate cartesian n (-(3/2))
      (fun y => ∑ j, (Q y i j - (1:Mat3) i j) • eij i j) := by
    simp only [Fin.sum_univ_three]
    exact ((hk i 0).add (hk i 1)).add (hk i 2)
  simp only [physicalForm,hi,← matBil_sub]
  simp only [matBil, Matrix.sub_apply]
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

theorem positive : ∀ᶠ y in ADM.infinity, (Q y).PosDef := by
  have he : ∀ᶠ y in ADM.infinity, ∀ i j, |Q y i j - (1:Mat3) i j| ≤ 1/6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := ((h.metric i j).tendsToZero (by norm_num)).abs
    exact (ht.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/6))).mono fun _ e => e.le
  filter_upwards [he,h.symmetric] with y hy hs
  exact posDef_of_near_one hs hy

theorem regular (hn : 3 ≤ n) :
    ∀ᶠ y in ADM.infinity, MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (vec y) ∧
      ∀ k, ContDiffAt ℝ 2 (inCoords (Z k)) (vec y) := by
  have he : ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ 3 (fun x => Q x i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((h.metric i j).of_difference (by norm_num) |>.of_le hn).smooth
  have hu : ∀ᶠ y in ADM.infinity, ∀ k, ContDiffAt ℝ 2 (Z k) y :=
    eventually_all.mpr fun k => ((h.potential k).of_le (show 2 ≤ n by omega)).smooth
  filter_upwards [ADM.eventually_local h.positive,ADM.eventually_local h.symmetric,he,hu]
    with y hp hs hg hz
  exact ⟨metricC3_inCoords hg
    (hp.mono fun _ hy => Matrix.mul_nonsing_inv _ hy.det_pos.ne'.isUnit) hs,
    fun k => (hz k).comp (vec y) coordMap.contDiff.contDiffAt⟩

/-- Work on one common punctured ball for the estimates and all equations. -/
theorem change (hn : 3 ≤ n)
    (hy : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ 3 Y y)
    (ht : Tendsto Y ADM.infinity ADM.infinity)
    (hb : KelvinBounds R (pulledG Q Y) (pulledU Z Y)) :
    ∃ r, KelvinBounds r (pulledG Q Y) (pulledU Z Y) ∧
      ∀ x ∈ punct r, CoordinateOrbit (pulledG Q Y) (fun y => (pulledG Q Y y)⁻¹)
        (pulledU Z Y) (vec x) := by
  have he : ∀ᶠ x in 𝓝[≠] (0:R3), CoordinateOrbit (pulledG Q Y)
      (fun y => (pulledG Q Y y)⁻¹) (pulledU Z Y) (vec x) := by
    have ht' := ht.comp ADM.invert_tendsto
    filter_upwards [ht'.eventually (h.regular hn),ht'.eventually h.orbit,
      ADM.invert_tendsto.eventually hy,eventually_punct hb.radius] with x hreg ho he hx
    have had : radialChange Y (vec x) = vec (Y (ADM.invert x)) := by
      rw [← vec_coordMap (radialChange Y (vec x)),radialChange_apply, coordMap_vec]
    apply PhysicalOrbit.change (z := vec x) _ _ _ hb hx he
    · rw [had]; exact ho
    · rw [had]; exact hreg.1
    · rw [had]; exact hreg.2
  obtain ⟨r,hr,heq⟩ := punct_of_eventually he
  exact ⟨min r R,hb.restrict (lt_min hr hb.radius) (min_le_right _ _),
    fun x hx => heq x ⟨ball_subset_ball (min_le_left _ _) hx.1,hx.2⟩⟩

end PhysicalEnd

theorem pulledG_id (Q : MetricField) : pulledG Q id = compactMetric (physicalForm Q) := by
  have he : pullForm (physicalForm Q) id = physicalForm Q := by
    ext y u v
    rw [pullForm_apply,fderiv_id]
    rfl
  rw [pulledG,he]

/-- Theorem 2, first hypothesis. A radial physical chart with five
derivatives gives the full punctured system input in its own inversion. -/
theorem PhysicalEnd.radial (h : PhysicalEnd 5 Q Z)
    (ha : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y) :
    ∃ r, KelvinBounds r (compactMetric (physicalForm Q)) (fun k => compactPotential (Z k)) ∧
      ∀ x ∈ punct r, CoordinateOrbit (compactMetric (physicalForm Q))
        (fun y => (compactMetric (physicalForm Q) y)⁻¹) (fun k => compactPotential (Z k))
        (vec x) := by
  have hr : ∀ᶠ y in ADM.infinity, ∀ v, physicalForm Q y y v = ⟪y,v⟫ := by
    filter_upwards [ADM.radial_form (q:=inCoords Q) ha h.symmetric] with y hy
    intro v
    exact (hy.self_of_nhds v).trans (ADM.form_identity y v)
  obtain ⟨R,hb⟩ := kelvin_bounds h.form_estimate h.symmetric_form hr h.potential
  rw [← pulledG_id] at hb ⊢
  exact h.change (by decide) (Eventually.of_forall fun _ => contDiffAt_id) tendsto_id hb

/-- Theorem 2, second hypothesis. Both the orbit equations and the estimates
hold on a common punctured ball, with the chart constructed from Q. -/
theorem PhysicalEnd.cartesian (h : PhysicalEnd 7 Q Z) :
    ∃ w r, Straightens 6 (exteriorConnection (physicalForm Q)) w ∧
      KelvinBounds r (pulledG Q (displaced w)) (pulledU Z (displaced w)) ∧
      ∀ x ∈ punct r, CoordinateOrbit (pulledG Q (displaced w))
        (fun y => (pulledG Q (displaced w) y)⁻¹) (pulledU Z (displaced w)) (vec x) := by
  obtain ⟨w,R,hw,hb⟩ := straightened_kelvin_bounds h.form_estimate h.symmetric_form h.potential
  have hy : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ 3 (displaced w) y :=
    hw.estimate_change.smooth.mono fun _ hy => hy.of_le (by norm_num)
  obtain ⟨r,hr,he⟩ := h.change (by decide) hy hw.sends hb
  exact ⟨w,r,hw,hr,he⟩

end StationaryEnds.Completion.Coupled.Ernst
