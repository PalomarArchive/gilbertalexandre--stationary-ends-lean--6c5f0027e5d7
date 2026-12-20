module

public import StationaryEnds.Completion.HansenCurvature
public import StationaryEnds.Completion.AngularDecay
public import StationaryEnds.Completion.FrameGeometry

/-!
# Frame geometry in the asymptotically flat chart

The coordinate metric determines a bilinear form and an exterior
Levi-Civita connection. We verify compatibility, torsion freeness and
the commutator formula on actual vectors. The curvature gain supplied
by the Hansen potentials then gives the bounds for parallel transport.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


namespace Components

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : R3}
  {A B : R3 →L[ℝ] Y} {a : R3 → R3 →L[ℝ] Y} {n : ℕ} {p : ℝ}

theorem expansion (v : R3) : ∑ i, v i • ev i = v := by
  ext j
  simp [ev,Pi.single_apply]

theorem linear_expansion (A : R3 →L[ℝ] Y) (v : R3) :
    A v = ∑ i, v i • A (ev i) := by
  conv_lhs => rw [← expansion v,map_sum]
  simp only [map_smul]

theorem linear_ext (h : ∀ i, A (ev i) = B (ev i)) : A = B := by
  ext v
  rw [linear_expansion A v,linear_expansion B v]
  simp only [h]

noncomputable def assemble (f : Fin 3 → Y) : R3 →L[ℝ] Y :=
  ∑ i, (cproj i).smulRight (f i)

theorem assemble_eval (f : Fin 3 → Y) (i : Fin 3) : assemble f (ev i) = f i := by
  simp only [assemble,sum_apply,ContinuousLinearMap.smulRight_apply,cproj_ev,ite_smul,
    one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem assemble_eq (A : R3 →L[ℝ] Y) : assemble (fun i => A (ev i)) = A :=
  linear_ext fun i => assemble_eval _ i

theorem estimate_linear
    (h : ∀ i, Completion.Estimate cartesian n p (fun y => a y (ev i))) :
    Completion.Estimate cartesian n p a := by
  have he : a = fun y => ∑ i, (cproj i).smulRight (a y (ev i)) :=
    funext fun y => (assemble_eq _).symm
  rw [he]
  apply Completion.Estimate.sum
  intro i
  exact (h i).map (ContinuousLinearMap.smulRightL ℝ R3 Y (cproj i))

theorem estimate_vector {v : R3 → R3}
    (h : ∀ i, Completion.Estimate cartesian n p (fun y => v y i)) :
    Completion.Estimate cartesian n p v := by
  have he : v = fun y => ∑ i, v y i • ev i := funext fun _ => (expansion _).symm
  rw [he]
  apply Completion.Estimate.sum
  intro i
  exact (h i).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (ev i))

theorem smooth_linear (h : ∀ i, ContDiffAt ℝ ∞ (fun y => a y (ev i)) x) :
    ContDiffAt ℝ ∞ a x := by
  have he : a = fun y => ∑ i, (cproj i).smulRight (a y (ev i)) :=
    funext fun y => (assemble_eq _).symm
  rw [he]
  apply ContDiffAt.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ R3 Y (cproj i)).contDiff.contDiffAt.comp _ (h i)

theorem smooth_vector {v : R3 → R3} (h : ∀ i, ContDiffAt ℝ ∞ (fun y => v y i) x) :
    ContDiffAt ℝ ∞ v x :=
  coordMap.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr h)

theorem tendsto_linear
    (h : ∀ i, Tendsto (fun y => a y (ev i)) infinity (𝓝 (A (ev i)))) :
    Tendsto a infinity (𝓝 A) := by
  have he : a = fun y => ∑ i, (cproj i).smulRight (a y (ev i)) :=
    funext fun y => (assemble_eq _).symm
  rw [he,← assemble_eq A]
  apply tendsto_finsetSum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ R3 Y (cproj i)).continuous.tendsto _).comp (h i)

theorem tendsto_vector {v : R3 → R3} {u : R3}
    (h : ∀ i, Tendsto (fun y => v y i) infinity (𝓝 (u i))) :
    Tendsto v infinity (𝓝 u) :=
  (coordMap.continuous.tendsto (vec u)).comp (tendsto_pi_nhds.mpr h)

end Components

open Components

theorem physical_entry (Q : MetricField) (x : R3) (i j : Fin 3) :
    physicalForm Q x (ev i) (ev j) = Q x i j :=
  matBil_single _ _ _

theorem gram_of_positive {M : Mat3} (h : M.PosDef) :
    ∃ U, Frame.gram U = matBil M := by
  let T := frameMat M
  obtain ⟨he,hp⟩ := frameMat_spec h
  have hj := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hp.ne')
  have hu : T⁻¹ᵀ * T⁻¹ = M := by
    change Tᵀ * M * T = 1 at he
    calc
      _ = T⁻¹ᵀ * (Tᵀ * M * T) * T⁻¹ := by rw [he,Matrix.mul_one]
      _ = M := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,hj,
          Matrix.transpose_one,Matrix.one_mul,Matrix.mul_assoc,hj,Matrix.mul_one]
  let U := assemble (fun j => coordMap (fun i => T⁻¹ i j))
  refine ⟨U,linear_ext fun i => linear_ext fun j => ?_⟩
  change ⟪U (ev i),U (ev j)⟫ =
    matBil M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  unfold U
  rw [assemble_eval,assemble_eval,matBil_single,real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,← hu]
  rfl

variable {Q : MetricField} {x : R3}

theorem FlatChart.physical_smooth (h : FlatChart Q) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (physicalForm Q) x := by
  filter_upwards [h.smooth] with x hx
  exact smooth_linear fun i => smooth_linear fun j => by
    simp only [physical_entry]
    exact hx i j

theorem FlatChart.physical_limit (h : FlatChart Q) :
    Tendsto (physicalForm Q) infinity (𝓝 flatForm) := by
  apply tendsto_linear
  intro i
  apply tendsto_linear
  intro j
  have he : flatForm (ev i) (ev j) = (1:Mat3) i j := by
    change ⟪ev i,ev j⟫ = _
    rw [inner_ev_right,Matrix.one_apply]
    exact cproj_ev _ _
  simp only [physical_entry,he]
  exact h.tends i j

theorem FlatChart.physical_bound (h : FlatChart Q) :
    ∀ᶠ y in infinity, ‖physicalForm Q y‖ ≤ 2 := by
  have hp : ‖flatForm‖ < 2 := (norm_innerSL_le ℝ).trans_lt (by norm_num)
  exact (h.physical_limit.norm.eventually (gt_mem_nhds hp)).mono fun _ hy => le_of_lt hy

theorem physical_derivative (hd : DifferentiableAt ℝ (physicalForm Q) x) (i j k : Fin 3) :
    fderiv ℝ (physicalForm Q) x (ev i) (ev j) (ev k) = metricD Q i j k x := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (ev k)).comp
    (ContinuousLinearMap.apply ℝ SpatialDual (ev j))
  have hh := L.hasFDerivAt.comp x hd.hasFDerivAt
  have he : L ∘ physicalForm Q = fun y => Q y j k :=
    funext fun _ => physical_entry _ _ _ _
  rw [he] at hh
  unfold metricD dd
  rw [hh.fderiv]
  rfl

/-- The Levi-Civita connection on the original exterior, assembled
as a bilinear map in the Cartesian vector slots. -/
noncomputable def physicalConnection (Q : MetricField) (x : R3) : Acceleration :=
  assemble fun i => assemble fun j =>
    coordMap (fun k => connection Q (fun y => (Q y)⁻¹) k i j x)

theorem physicalConnection_entry (Q : MetricField) (x : R3) (k i j : Fin 3) :
    physicalConnection Q x (ev i) (ev j) k = connection Q (fun y => (Q y)⁻¹) k i j x := by
  rw [physicalConnection,assemble_eval,assemble_eval]
  rfl

theorem FlatChart.christoffel_smooth (h : FlatChart Q) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (physicalConnection Q) x := by
  filter_upwards [h.smooth,h.positive] with x hs hp
  have hd (i j k : Fin 3) : ContDiffAt ℝ ∞ (metricD Q i j k) x :=
    ((hs j k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  refine smooth_linear fun i => smooth_linear fun j => smooth_vector fun k => ?_
  simp only [physicalConnection_entry,connection]
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro a _
  exact (contDiffAt_inv_entries hs hp.det_pos.ne' k a).mul
    (((hd i a j).add (hd j a i)).sub (hd a i j))

theorem FlatChart.christoffel_estimate (h : FlatChart Q) (n : ℕ) :
    Completion.Estimate cartesian n (-1) (physicalConnection Q) := by
  refine estimate_linear fun i => estimate_linear fun j => estimate_vector fun k => ?_
  simp only [physicalConnection_entry]
  exact h.connection_rate k i j n

theorem FlatChart.christoffel_small (h : FlatChart Q) :
    Tendsto (fun x => ‖x‖ * ‖physicalConnection Q x‖) infinity (𝓝 0) := by
  have he : Tendsto (fun x => ‖x‖ • physicalConnection Q x) infinity (𝓝 0) := by
    refine tendsto_linear fun i => tendsto_linear fun j => tendsto_vector fun k => ?_
    have hh := h.connection_small k i j
    unfold Small at hh
    simpa only [smul_apply,PiLp.smul_apply,smul_eq_mul,physicalConnection_entry,
      _root_.zero_apply,PiLp.zero_apply,pow_one] using hh
  simpa only [norm_smul,norm_norm,norm_zero] using he.norm

theorem FlatChart.christoffel_symmetric (h : FlatChart Q) :
    ∀ᶠ x in infinity, ∀ u v, physicalConnection Q x u v = physicalConnection Q x v u := by
  filter_upwards [h.regular] with x hx
  have he : physicalConnection Q x = (physicalConnection Q x).flip := by
    refine linear_ext fun i => linear_ext fun j => ?_
    ext k
    rw [ContinuousLinearMap.flip_apply,physicalConnection_entry,physicalConnection_entry]
    have hs := hx.chrArr_symm k i j
    simp only [chrArr,christoffel_inCoords] at hs
    exact hs
  intro u v
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) v

theorem physical_compatible
    (hd : DifferentiableAt ℝ (physicalForm Q) x)
    (hm : MetricC3 (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) (vec x)) (u : R3) :
    fderiv ℝ (physicalForm Q) x u =
      Frame.evolve (physicalConnection Q x u) (physicalForm Q x) := by
  have he (a : Fin 3) : fderiv ℝ (physicalForm Q) x (ev a) =
      Frame.evolve (physicalConnection Q x (ev a)) (physicalForm Q x) := by
    refine linear_ext fun i => linear_ext fun j => ?_
    rw [physical_derivative hd,Frame.evolve_apply,
      linear_expansion (physicalForm Q x) (physicalConnection Q x _ _),
      linear_expansion (physicalForm Q x (ev i)) (physicalConnection Q x _ _)]
    simp only [sum_apply,smul_apply,smul_eq_mul,physicalConnection_entry,physical_entry]
    have hh := congrFun (congrFun (hm.compat a) i) j
    simp only [dMat_inCoords,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      connMat,Matrix.of_apply,chrArr,christoffel_inCoords,inCoords,coordMap_vec] at hh
    rw [hh]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext v w
  rw [linear_expansion (fderiv ℝ (physicalForm Q) x) u,Frame.evolve_apply,
    linear_expansion (physicalConnection Q x) u]
  simp only [sum_apply,smul_apply,he,Frame.evolve_apply,smul_eq_mul,
    map_sum,map_smul,mul_add,Finset.sum_add_distrib]

theorem christoffel_derivative (hd : DifferentiableAt ℝ (physicalConnection Q) x)
    (i k j l : Fin 3) :
    fderiv ℝ (physicalConnection Q) x (ev i) (ev j) (ev l) k =
      dd i (connection Q (fun y => (Q y)⁻¹) k j l) x := by
  let L := (cproj k).comp ((ContinuousLinearMap.apply ℝ R3 (ev l)).comp
    (ContinuousLinearMap.apply ℝ SpatialEnd (ev j)))
  have hh := L.hasFDerivAt.comp x hd.hasFDerivAt
  have he : L ∘ physicalConnection Q = connection Q (fun y => (Q y)⁻¹) k j l :=
    funext fun _ => physicalConnection_entry _ _ _ _ _
  rw [he] at hh
  rw [dd,hh.fderiv]
  rfl

theorem christoffel_product (Q : MetricField) (x : R3) (k l i j : Fin 3) :
    (physicalConnection Q x (ev i) * physicalConnection Q x (ev j)) (ev l) k =
      ∑ m, connection Q (fun y => (Q y)⁻¹) k i m x *
        connection Q (fun y => (Q y)⁻¹) m j l x := by
  change cproj k (physicalConnection Q x (ev i) (physicalConnection Q x (ev j) (ev l))) = _
  rw [linear_expansion (physicalConnection Q x (ev i)),map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul,smul_eq_mul,mul_comm]
  exact congrArg₂ (· * ·) (physicalConnection_entry _ _ _ _ _) (physicalConnection_entry _ _ _ _ _)

theorem christoffel_curvature (hd : DifferentiableAt ℝ (physicalConnection Q) x)
    (k l i j : Fin 3) :
    Frame.curvature (physicalConnection Q) x (ev i) (ev j) (ev l) k =
      metricCurvature Q (fun y => (Q y)⁻¹) k l i j x := by
  rw [Frame.curvature_apply]
  simp only [sub_apply,add_apply,PiLp.sub_apply,PiLp.add_apply,christoffel_derivative hd,
    christoffel_product,metricCurvature]

/-- The geometric hypotheses for exterior transport follow from the Cartesian
flatness and curvature bounds. Only the connection inside a compact set
is modified in order to solve the transport equations globally. -/
theorem FlatChart.frame_geometry (h : FlatChart Q)
    (hc : ∀ n k l i j, Completion.Estimate cartesian n (-(7/2))
      (metricCurvature Q (fun y => (Q y)⁻¹) k l i j)) :
    ∃ Γ, Frame.Geometry (physicalForm Q) Γ := by
  obtain ⟨Γ,hs,he⟩ := smooth_exterior_extension h.christoffel_smooth
  have hd : ∀ᶠ x in infinity, DifferentiableAt ℝ (physicalForm Q) x :=
    h.physical_smooth.mono fun _ hx => hx.differentiableAt (by simp)
  refine ⟨Γ,hs,hd,?_,?_,?_,h.physical_bound,
    fun n => (h.christoffel_estimate n).congr he.symm,?_,?_⟩
  · filter_upwards [he,hd,h.regular] with x hx hy hz
    rw [hx]
    exact physical_compatible hy hz
  · filter_upwards [he,h.christoffel_symmetric] with x hx hy
    rw [hx]
    exact hy
  · exact h.positive.mono fun _ hx => gram_of_positive hx
  · exact h.christoffel_small.congr' (he.symm.mono fun _ hx => by rw [hx])
  · intro n
    refine estimate_linear fun i => estimate_linear fun j => estimate_linear fun l =>
      estimate_vector fun k => (hc n k l i j).congr ?_
    filter_upwards [ADM.eventually_local he,h.christoffel_smooth] with x hx hy
    change Γ =ᶠ[𝓝 x] physicalConnection Q at hx
    rw [← christoffel_curvature (hy.differentiableAt (by simp)),Frame.curvature_apply,
      Frame.curvature_apply,hx.fderiv_eq,hx.self_of_nhds]

theorem FlatChart.hansen_geometry {Z : Pair} (h : FlatChart Q)
    (hz : ∀ k, Growth cartesian (-(3/4)) (Z k))
    (hs : ∀ᶠ y in infinity, ∀ k, ContDiffAt ℝ ∞ (Z k) y)
    (ho : ∀ᶠ y in infinity, PhysicalOrbit Q Z (vec y)) :
    ∃ Γ, Frame.Geometry (physicalForm Q) Γ := by
  apply h.frame_geometry
  intro n k l i j
  rw [show -(7/2:ℝ) = -2-2*(3/4) by norm_num]
  exact h.estimate_curvature (β:=3/4) (by norm_num) hz hs ho n k l i j

end StationaryEnds.Completion.Coupled.Ernst
