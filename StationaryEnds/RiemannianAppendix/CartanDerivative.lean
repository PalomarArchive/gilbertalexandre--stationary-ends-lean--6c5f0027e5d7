module

public import StationaryEnds.RiemannianAppendix.CartanSystem
public import StationaryEnds.RiemannianAppendix.JetCalculus
public import StationaryEnds.RiemannianAppendix.NormalSmoothing

/-!
# Universal derivative and metric formulas

In normalized radial gauge the ordinary derivatives of each
curvature tensor are smooth functions of the state and the next
two curvature tensors. The metric error divided by the small
parameter is a smooth function of the same state.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.Cartan

open Set Filter Topology Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 900000

attribute [local instance] stateModule

abbrev Inputs (k : ℕ) := State × ℝ × Tensor (k+3) × Tensor (k+4)

abbrev Derivative (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E3 →L[ℝ] E

def coframe (p : State × ℝ) := ContinuousLinearMap.id ℝ E3 + p.2 • p.1.1

def connection (d : ℝ) (p : State × ℝ) := (p.2 * d⁻¹) • p.1.2

theorem coframe_smooth : ContDiff ℝ ∞ coframe := by
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [coframe,add_apply,smul_apply]
  exact contDiff_const.add (contDiff_snd.smul (contDiff_fst.fst.clm_apply contDiff_const))

theorem connection_smooth (d : ℝ) : ContDiff ℝ ∞ (connection d) := by
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [connection,smul_apply]
  exact (contDiff_snd.mul contDiff_const).smul (contDiff_fst.snd.clm_apply contDiff_const)

def rhs (k : ℕ) (d : ℝ) (p : Inputs k) : Derivative (Tensor (k+3)) :=
  boundedLinear (fun a : E3 => p.2.2.2.curryLeft (coframe (p.1,p.2.1) a) -
    p.2.2.1.action (connection d (p.1,p.2.1) a))
    (by intro a b; rw [map_add,map_add,map_add,Tensor.action_add]; abel)
    (by intro r a; rw [map_smul,map_smul,map_smul,Tensor.action_smul,smul_sub])

theorem rhs_apply (k : ℕ) (d : ℝ) (p : Inputs k) (a : E3) :
    rhs k d p a = p.2.2.2.curryLeft (coframe (p.1,p.2.1) a) -
    p.2.2.1.action (connection d (p.1,p.2.1) a) := rfl

theorem rhs_smooth (k : ℕ) (d : ℝ) : ContDiff ℝ ∞ (rhs k d) := by
  refine contDiff_clm_apply_iff.mpr fun a => Tensor.smooth_of_apply fun V => ?_
  simp only [rhs_apply,sub_apply,Tensor.action_apply,ContinuousMultilinearMap.curryLeft_apply]
  have hp : ContDiff ℝ ∞ (fun p : Inputs k => (p.1,p.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have he := (coframe_smooth.comp hp).clm_apply (contDiff_const (c := a))
  have hb := ((connection_smooth d).comp hp).clm_apply (contDiff_const (c := a))
  have hr : ContDiff ℝ ∞ (fun p : Inputs k => p.2.2.1) := contDiff_snd.snd.fst
  have hr' : ContDiff ℝ ∞ (fun p : Inputs k => p.2.2.2) := contDiff_snd.snd.snd
  refine ContDiff.sub (Tensor.smooth_apply hr'
    (v := fun p => Fin.cons (coframe (p.1,p.2.1) a) V) ?_) ?_
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, Function.comp_apply] using he
    | succ i => simp only [Fin.cons_succ]; exact contDiff_const
  · refine ContDiff.sub (hb.clm_apply (Tensor.smooth_apply hr (v := fun _ => V)
      (fun _ => contDiff_const))) ?_
    refine ContDiff.sum fun i _ => Tensor.smooth_apply hr
      (v := fun p => Function.update V i (connection d (p.1,p.2.1) a (V i))) (fun j => ?_)
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact hb.clm_apply contDiff_const
    simp only [Function.update_of_ne h]
    exact contDiff_const

variable {g : E3 → Bil3} {C : MetricConnection g} {S : ℝ} (N : C.NormalFrame S)
  (J : CurvatureTower C) (d ε : ℝ)

def inputs (k : ℕ) (x : E3) : Inputs k :=
  (state N d ε x,ε,N.r J ε k x,N.r J ε (k+1) x)

theorem derivative_eq (hd : 0 < d) (he : 0 < ε) (k : ℕ) :
    fderiv ℝ (N.r J ε k) = rhs k d ∘ inputs N J d ε k := by
  funext x
  ext a : 1
  simp only [Function.comp_apply,rhs_apply,inputs,coframe,connection,
    recover_e N d ε x he,recover_b N d ε x hd he,N.r_equation]

def error (p : State × ℝ) : Bil3 :=
  flatMetric.bilinearComp p.1.1 (coframe p) +
    flatMetric.bilinearComp (ContinuousLinearMap.id ℝ E3) p.1.1

theorem error_apply (p : State × ℝ) (u v : E3) :
    error p u v = ⟪p.1.1 u, coframe p v⟫ + ⟪u,p.1.1 v⟫ := rfl

theorem error_smooth : ContDiff ℝ ∞ error := by
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [error_apply]
  exact ((contDiff_fst.fst.clm_apply contDiff_const).inner ℝ
    (coframe_smooth.clm_apply contDiff_const)).add
    (contDiff_const.inner ℝ (contDiff_fst.fst.clm_apply contDiff_const))

theorem metric_eq (x u v : E3) :
    scaledPullback g S N.F x u v = ⟪N.e x u,N.e x v⟫ := by
  rw [scaledPullback_apply, ←N.frame_e, ←N.frame_e, map_smul, map_smul,smul_apply,
    frame_pairing (N.ortho x),smul_eq_mul,smul_eq_mul]
  have hs := N.positive
  field_simp

theorem error_eq (he : 0 < ε) :
    (fun x => scaledPullback g S N.F x - flatMetric) =
      ε • (error ∘ fun x => (state N d ε x,ε)) := by
  funext x
  ext u v : 2
  have ht : coframe (state N d ε x,ε) = N.e x := recover_e N d ε x he
  rw [sub_apply,sub_apply,metric_eq,flatMetric_apply,Pi.smul_apply,Function.comp_apply,
    smul_apply,smul_apply,error_apply,ht,smul_eq_mul]
  rw [← recover_e N d ε x he]
  simp only [add_apply,ContinuousLinearMap.id_apply,smul_apply,inner_add_right,
    inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection.Cartan
