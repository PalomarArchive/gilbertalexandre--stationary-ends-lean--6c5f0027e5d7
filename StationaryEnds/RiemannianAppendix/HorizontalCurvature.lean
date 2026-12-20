module

public import StationaryEnds.RiemannianAppendix.CurvaturePolynomial
public import StationaryEnds.RiemannianAppendix.CurvatureDifferential

/-!
# Covariant curvature derivatives as horizontal polynomials

Each input and output component is paired with a parallel frame column.
Metric compatibility and the tensor product rule identify the next
horizontal component with the covariant derivative.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} {C : MetricConnection g} (J : C.CurvatureTower)
    {z : State} {k : ℕ}

def evaluate (q : Word (k+3)) (z : State) :=
  J.D k z.1 (fun j => column (q j) z)

def componentD (q : Word (k+3)) (a : Index) (z : State) :=
  g z.1 (column a z) (evaluate J q z)

theorem smooth_evaluate (q : Word (k+3)) : ContDiff ℝ ∞ (evaluate J q) :=
  Tensor.smooth_apply (v:=fun z j => column (q j) z)
    ((J.smooth k).comp contDiff_fst) (fun _ => smooth_column _)

theorem smooth_componentD (q : Word (k+3)) (a : Index) :
    ContDiff ℝ ∞ (componentD J q a) :=
  ((C.smooth.comp contDiff_fst).clm_apply (smooth_column a)).clm_apply (smooth_evaluate J q)

theorem H_pairing (C : MetricConnection g) (i a : Index) {u : State → E3}
    (hu : DifferentiableAt ℝ u z) :
    H C i (fun y => g y.1 (column a y) (u y)) z =
      g z.1 (column a z) (H C i u z + C.Γ z.1 (column i z) (u z)) := by
  have hg : DifferentiableAt ℝ (base g) z :=
    (smooth_base (z:=z) C.smooth.contDiffAt).differentiableAt (by simp)
  have ha := (smooth_column a).differentiable (by simp) z
  change fderiv ℝ (fun y => base g y (column a y) (u y)) z _ = _
  rw [fderiv_clm_apply (hg.clm_apply ha) hu,fderiv_clm_apply hg ha]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  change g z.1 (column a z) (H C i u z) +
    (g z.1 (H C i (column a) z) (u z) + H C i (base g) z (column a z) (u z)) = _
  rw [H_column,H_base C i (C.smooth.differentiable (by simp) _),C.metric,map_neg,
    neg_apply,map_add]
  ring

theorem H_evaluate (i : Index) (q : Word (k+3)) (z : State) :
    H C i (evaluate J q) z + C.Γ z.1 (column i z) (evaluate J q z) =
      evaluate J (k:=k+1) (Fin.cons i q) z := by
  have hd := J.directional (q:=Prod.fst) (v:=fun j => column (q j)) (x:=z)
    differentiableAt_fst (fun j => (smooth_column _).differentiable (by simp) _)
    (horizontal C i z)
  rw [fderiv_fst] at hd
  have he : (fun j => column ((Fin.cons i q : Word (k+3+1)) j) z) =
      (Fin.cons (column i z) (fun j => column (q j) z) : Fin (k+3+1) → E3) := by
    funext j
    cases j using Fin.cases <;> simp
  unfold evaluate
  rw [he]
  refine hd.trans ?_
  have he' : (ContinuousLinearMap.fst ℝ E3 Frame) (horizontal C i z) = column i z := rfl
  rw [he']
  refine (congrArg (_ + ·) (Finset.sum_eq_zero ?_)).trans (add_zero _)
  intro j _
  apply (J.D k z.1).map_coord_zero j
  rw [Function.update_self]
  change H C i (column (q j)) z + _ = 0
  rw [H_column,neg_add_cancel]

theorem H_componentD (i a : Index) (q : Word (k+3)) :
    H C i (componentD J q a) = componentD J (k:=k+1) (Fin.cons i q) a := by
  funext z
  unfold componentD
  rw [H_pairing C i a ((smooth_evaluate J q).differentiable (by simp) z),H_evaluate]

theorem componentD_initial (q : Word 3) (a : Index) :
    componentD J (k:=0) q a = R C (q 0) (q 1) (q 2) a := by
  funext z
  have he : (fun j => column (q j) z) =
      ![column (q 0) z,column (q 1) z,column (q 2) z] := by
    funext i
    fin_cases i <;> rfl
  unfold componentD evaluate
  rw [he,J.initial]
  rfl

theorem componentD_polynomial (v w : E3 → ℝ) (q : Word (k+3)) (a : Index) :
    Poly C v w k 2 (componentD J q a) := by
  induction k with
  | zero =>
    rw [componentD_initial]
    exact Poly.curvature C v w _ _ _ _
  | succ k ih =>
    have ht : (Fin.cons (q 0) (Fin.tail q) : Word (k+3+1)) = q := Fin.cons_self_tail q
    rw [← ht,← H_componentD]
    exact (ih (Fin.tail q)).derivative _

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
