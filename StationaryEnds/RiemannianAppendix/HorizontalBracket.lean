module

public import StationaryEnds.RiemannianAppendix.HorizontalFrame

/-!
# Commuting horizontal directions

The bracket of two horizontal fields is an infinitesimal frame change
whose columns are minus the curvature endomorphism applied to those
columns. A vertical field changes the direction of horizontal
differentiation by its ordinary action on the frame index.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f h : Field} {z : State} {i j k : Index}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def D (X : State → State) (f : State → F) (z : State) := fderiv ℝ f z (X z)

theorem D_commute (X Y : State → State) (hx : ContDiffAt ℝ ∞ X z)
    (hy : ContDiffAt ℝ ∞ Y z) {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    D X (D Y f) z - D Y (D X f) z =
      fderiv ℝ f z (D X Y z - D Y X z) := by
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (hy.differentiableAt (by simp)),
    fderiv_clm_apply hd (hx.differentiableAt (by simp))]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [hf.isSymmSndFDerivAt (by simp) (X z) (Y z)]
  abel

theorem horizontal_derivative (j : Index) (z p : State) :
    fderiv ℝ (horizontal C j) z p = (p.2 (axes j),
      -( (fderiv ℝ C.Γ z.1 p.1 (column j z) + C.Γ z.1 (p.2 (axes j))).comp z.2 +
       (C.Γ z.1 (column j z)).comp p.2)) := by
  have hp : HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const p).const_add z)
  have hq : HasDerivAt (fun t : ℝ => (z + t • p).1) p.1 0 :=
    (ContinuousLinearMap.fst ℝ E3 Frame).hasFDerivAt.comp_hasDerivAt _ hp
  have hu : HasDerivAt (fun t : ℝ => (z + t • p).2) p.2 0 :=
    (ContinuousLinearMap.snd ℝ E3 Frame).hasFDerivAt.comp_hasDerivAt _ hp
  have hh : HasDerivAt (fun t : ℝ => column j (z + t • p)) (p.2 (axes j)) 0 := by
    rw [← column_derivative]
    exact along_state ((smooth_column j).differentiable (by simp) z) p
  have hΓ := ((C.smoothΓ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hq)
  have he := hh.prodMk (((hΓ.clm_apply hh).clm_comp hu).neg)
  have h := (along_state ((smooth_horizontal C j).differentiable (by simp) z) p).unique he
  simpa only [Function.comp_apply,zero_smul,add_zero] using h

def action (i j : Index) (z : State) : State :=
  (0,-(Completion.Frame.curvature C.Γ z.1 (column i z) (column j z)).comp z.2)

theorem bracket (i j : Index) (z : State) :
    D (horizontal C i) (horizontal C j) z - D (horizontal C j) (horizontal C i) z =
      action C i j z := by
  rw [D,D,horizontal_derivative,horizontal_derivative]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun u => ?_)
  · change -C.Γ z.1 (column i z) (column j z) -
      -C.Γ z.1 (column j z) (column i z) = 0
    rw [C.torsion,sub_self]
  · simp only [horizontal,action,Prod.snd_sub,sub_apply,neg_apply,add_apply,
      ContinuousLinearMap.comp_apply,map_neg,Completion.Frame.curvature_apply]
    simp only [column,C.torsion z.1 (z.2 (axes i)) (z.2 (axes j)),
      mul_apply_eq_comp]
    abel

theorem H_commute (i j : Index) {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    H C i (H C j f) z - H C j (H C i f) z = fderiv ℝ f z (action C i j z) := by
  exact (D_commute _ _ (smooth_horizontal C i).contDiffAt
    (smooth_horizontal C j).contDiffAt hf).trans (congrArg (fderiv ℝ f z) (bracket C i j z))

def slot (a b : Index) : Frame :=
  ((InnerProductSpace.toDual ℝ E3) (axes b)).smulRight (axes a)

theorem slot_apply (a b i : Index) :
    slot a b (axes i) = if b = i then axes a else 0 := by
  rw [slot,ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,axes_inner]
  split <;> simp

def vertical (a b : Index) (z : State) : State := (0,z.2.comp (slot a b))

def V (a b : Index) (f : State → F) := D (vertical a b) f

theorem smooth_vertical (a b : Index) : ContDiff ℝ ∞ (vertical a b) :=
  contDiff_const.prodMk (contDiff_snd.clm_comp contDiff_const)

theorem smooth_V (a b : Index) {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (V a b f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (smooth_vertical a b).contDiffAt

theorem vertical_derivative (a b : Index) (z p : State) :
    fderiv ℝ (vertical a b) z p = vertical a b p := by
  let T : State →L[ℝ] State := (0 : State →L[ℝ] E3).prod
    (((ContinuousLinearMap.compL ℝ E3 E3 E3).flip (slot a b)).comp
      (ContinuousLinearMap.snd ℝ E3 Frame))
  exact DFunLike.congr_fun (T.hasFDerivAt (x:=z)).fderiv p

theorem vertical_bracket (a b i : Index) (z : State) :
    D (vertical a b) (horizontal C i) z - D (horizontal C i) (vertical a b) z =
      if b = i then horizontal C a z else 0 := by
  rw [D,D,vertical_derivative,horizontal_derivative]
  split <;> rename_i hi
  all_goals
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun u => ?_)
    all_goals
      simp [vertical,horizontal,column,slot_apply,hi]

theorem V_H_commute (a b i : Index) {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    V a b (H C i f) z = H C i (V a b f) z + if b = i then H C a f z else 0 := by
  have h := D_commute _ _ (smooth_vertical a b).contDiffAt
    (smooth_horizontal C i).contDiffAt hf
  rw [vertical_bracket] at h
  rw [add_comm,← sub_eq_iff_eq_add]
  split <;> rename_i hi
  · simpa only [hi,ite_true] using! h
  · simpa only [ite_eq_right hi,map_zero] using! h

def R (i j b a : Index) (z : State) : ℝ :=
  g z.1 (column a z) (C.curvature z.1 (column i z) (column j z) (column b z))

theorem action_eq (i j : Index) (hz : regular g z) :
    action C i j z = -(∑ b, ∑ a, R C i j b a z • vertical a b z) := by
  have he (k : Index) : (action C i j z).2 (axes k) =
      (-(∑ b, ∑ a, R C i j b a z • vertical a b z)).2 (axes k) := by
    let T : State →L[ℝ] E3 := (ContinuousLinearMap.apply ℝ E3 (axes k)).comp
      (ContinuousLinearMap.snd ℝ E3 Frame)
    have ht (a b : Index) : T (vertical a b z) =
        if b = k then column a z else 0 := by
      change z.2 (slot a b (axes k)) = _
      rw [slot_apply]
      split <;> simp [column]
    change T (action C i j z) = T (-(∑ b, ∑ a, R C i j b a z • vertical a b z))
    rw [map_neg]
    simp only [map_sum,map_smul,ht,smul_ite,smul_zero,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact congrArg Neg.neg (frame_resolution hz
      (C.curvature z.1 (column i z) (column j z) (column k z))).symm
  refine Prod.ext ?_ (Completion.Coupled.Ernst.Components.linear_ext fun k => ?_)
  · let T := ContinuousLinearMap.fst ℝ E3 Frame
    have ht (a b : Index) : T (vertical a b z) = 0 := rfl
    change T (action C i j z) = T (-(∑ b, ∑ a, R C i j b a z • vertical a b z))
    rw [map_neg]
    simp only [map_sum,map_smul,ht,smul_zero,Finset.sum_const_zero,neg_zero]
    rfl
  · simpa only [axes_eq] using he k

theorem H_commute_frame (i j : Index) (hf : ContDiffAt ℝ ∞ f z)
    (hz : regular g z) :
    H C i (H C j f) z - H C j (H C i f) z =
      -(∑ b, ∑ a, R C i j b a z * V a b f z) := by
  rw [H_commute C i j hf,action_eq C i j hz]
  simp only [map_neg,map_sum,map_smul,smul_eq_mul]
  rfl

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
