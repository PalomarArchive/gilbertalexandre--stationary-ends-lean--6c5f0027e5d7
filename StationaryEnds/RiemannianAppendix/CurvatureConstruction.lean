module

public import StationaryEnds.RiemannianAppendix.CurvatureTower

/-!
# Construction of the covariant curvature tower

Each new tensor is obtained by differentiating the preceding tensor
and correcting its output and all its input slots with the connection.
Smoothness is checked on constant vectors in each slot.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric
open scoped ContDiff

variable {g : E3 → Bil3} (C : MetricConnection g)

abbrev Tensor (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E3) E3

namespace Tensor

variable {n : ℕ}

def scalar (v : E3) : Tensor 0 := (continuousMultilinearCurryFin0 ℝ E3 E3).symm v

theorem scalar_apply (v : E3) (w : Fin 0 → E3) : scalar v w = v := rfl

def cons (u : E3 → Tensor n) (ha : ∀ a b, u (a+b) = u a + u b)
    (hs : ∀ (r : ℝ) a, u (r • a) = r • u a) : Tensor (n+1) :=
  let L : E3 →ₗ[ℝ] Tensor n := {toFun := u, map_add' := ha, map_smul' := hs}
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E3) E3).symm
    L.toContinuousLinearMap

theorem cons_apply (u : E3 → Tensor n) (ha hs) (w : Fin (n+1) → E3) :
    cons u ha hs w = u (w 0) (Fin.tail w) := rfl

theorem smooth_of_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Tensor n}
    (h : ∀ v, ContDiff ℝ ∞ (fun x => f x v)) : ContDiff ℝ ∞ f := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ E3 E3
    have h₀ : ContDiff ℝ ∞ (e ∘ f) := h 0
    simpa [Function.comp_def] using e.symm.contDiff.comp h₀
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E3) E3
    have h₀ : ContDiff ℝ ∞ (e ∘ f) := by
      refine contDiff_clm_apply_iff.mpr fun a => ih (fun v => ?_)
      exact h (Fin.cons a v)
    simpa [Function.comp_def] using e.symm.contDiff.comp h₀

def input (T : Tensor n) (i : Fin n) (L : E3 →L[ℝ] E3) : Tensor n :=
  T.compContinuousLinearMap (Function.update (fun _ => ContinuousLinearMap.id ℝ E3) i L)

theorem input_apply (T : Tensor n) (i : Fin n) (L : E3 →L[ℝ] E3) (v : Fin n → E3) :
    T.input i L v = T (Function.update v i (L (v i))) := by
  rw [input,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  simp [h]

theorem input_add (T : Tensor n) (i : Fin n) (L M : E3 →L[ℝ] E3) :
    T.input i (L + M) = T.input i L + T.input i M := by
  ext v : 1
  simp only [input_apply, add_apply,
    ContinuousMultilinearMap.map_update_add]

theorem input_smul (T : Tensor n) (i : Fin n) (r : ℝ) (L : E3 →L[ℝ] E3) :
    T.input i (r • L) = r • T.input i L := by
  ext v : 1
  simp only [input_apply, smul_apply,
    ContinuousMultilinearMap.map_update_smul]

theorem smooth_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Tensor n} (h : ContDiff ℝ ∞ f) {v : E → Fin n → E3}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x => v x i)) :
    ContDiff ℝ ∞ (fun x => f x (v x)) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ E3 E3
    have he : (fun x => f x (v x)) = e ∘ f := by
      funext x
      change f x (v x) = f x (0 : Fin 0 → E3)
      rw [Subsingleton.elim (v x) (0 : Fin 0 → E3)]
    exact he ▸ e.contDiff.comp h
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E3) E3
    have hh := ih ((e.contDiff.comp h).clm_apply (hv 0))
      (v := fun x => Fin.tail (v x)) (fun i => hv i.succ)
    simpa only [e,Function.comp_apply,continuousMultilinearCurryLeftEquiv_apply,
      ContinuousMultilinearMap.curryLeft_apply,Fin.cons_self_tail] using hh

def action (T : Tensor n) (L : E3 →L[ℝ] E3) :=
  L.compContinuousMultilinearMap T - ∑ i, T.input i L

theorem action_add (T : Tensor n) (L M : E3 →L[ℝ] E3) :
    T.action (L+M) = T.action L + T.action M := by
  have he : (L+M).compContinuousMultilinearMap T =
      L.compContinuousMultilinearMap T + M.compContinuousMultilinearMap T := by
    ext v : 1
    rfl
  simp only [action,he,input_add,Finset.sum_add_distrib]
  abel

theorem action_smul (T : Tensor n) (r : ℝ) (L : E3 →L[ℝ] E3) :
    T.action (r • L) = r • T.action L := by
  have he : (r • L).compContinuousMultilinearMap T =
      r • L.compContinuousMultilinearMap T := by
    ext v : 1
    rfl
  simp only [action,he,input_smul,Finset.smul_sum,smul_sub]

theorem action_apply (T : Tensor n) (L : E3 →L[ℝ] E3) (v : Fin n → E3) :
    T.action L v = L (T v) - ∑ i, T (Function.update v i (L (v i))) := by
  have he : (∑ i, T.input i L) v = ∑ i, T (Function.update v i (L (v i))) := by
    change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E3) E3 v) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => input_apply _ _ _ _)
  rw [action,sub_apply,he]
  rfl

def covariant (T : E3 → Tensor n) (x : E3) : Tensor (n+1) :=
  cons (fun a => fderiv ℝ T x a + (T x).action (C.Γ x a))
    (fun a b => by rw [map_add,map_add,action_add];abel)
    (fun r a => by rw [map_smul,map_smul,action_smul,smul_add])

theorem covariant_cons (T : E3 → Tensor n) (x a : E3) (v : Fin n → E3) :
    covariant C T x (Fin.cons a v) = fderiv ℝ T x a v + C.Γ x a (T x v) -
      ∑ i, T x (Function.update v i (C.Γ x a (v i))) := by
  rw [covariant,cons_apply,Fin.cons_zero,Fin.tail_cons,add_apply,
    action_apply,add_sub_assoc]

theorem smooth_covariant {T : E3 → Tensor n} (h : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (covariant C T) := by
  apply smooth_of_apply
  intro w
  obtain ⟨a,v,rfl⟩ : ∃ a v, w = Fin.cons a v := ⟨w 0,Fin.tail w,(Fin.cons_self_tail w).symm⟩
  simp only [covariant_cons]
  have hd : ContDiff ℝ ∞ (fderiv ℝ T) := h.fderiv_right (by simp)
  have hv : ContDiff ℝ ∞ (fun x => T x v) := smooth_apply h (v := fun _ => v)
    (fun _ => contDiff_const)
  have hh : ContDiff ℝ ∞ (fun x => fderiv ℝ T x a v) :=
    smooth_apply (hd.clm_apply contDiff_const) (v := fun _ => v) (fun _ => contDiff_const)
  refine (hh.add ((C.smoothΓ.clm_apply contDiff_const).clm_apply hv)).sub ?_
  refine ContDiff.sum fun i _ => smooth_apply h
    (v := fun x => Function.update v i (C.Γ x a (v i))) (fun j => ?_)
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact (C.smoothΓ.clm_apply contDiff_const).clm_apply contDiff_const
  simp only [Function.update_of_ne hj]
  exact contDiff_const

def curvature1 (x a b : E3) : Tensor 1 :=
  cons (fun c => scalar (C.curvature x a b c))
    (fun u v => by
      ext w : 1
      simp only [scalar_apply,add_apply,curvature,map_add]
      abel)
    (fun r u => by
      ext w : 1
      simp only [scalar_apply,smul_apply,curvature,map_smul,smul_add,smul_sub])

theorem curvature1_apply (x a b : E3) (v : Fin 1 → E3) :
    curvature1 C x a b v = C.curvature x a b (v 0) := rfl

def curvature2 (x a : E3) : Tensor 2 :=
  cons (fun b => curvature1 C x a b)
    (fun u v => by
      ext w : 1
      simp only [curvature1_apply,add_apply,curvature,map_add]
      abel)
    (fun r u => by
      ext w : 1
      simp only [curvature1_apply,smul_apply,curvature,map_smul,smul_add,smul_sub])

theorem curvature2_apply (x a : E3) (v : Fin 2 → E3) :
    curvature2 C x a v = C.curvature x a (v 0) (v 1) := rfl

def curvatureTensor (x : E3) : Tensor 3 :=
  cons (fun a => curvature2 C x a)
    (fun u v => by
      ext w : 1
      simp only [curvature2_apply,add_apply,curvature,map_add]
      abel)
    (fun r u => by
      ext w : 1
      simp only [curvature2_apply,smul_apply,curvature,map_smul,smul_add,smul_sub])

theorem curvatureTensor_apply (x : E3) (v : Fin 3 → E3) :
    curvatureTensor C x v = C.curvature x (v 0) (v 1) (v 2) := rfl

theorem smooth_curvatureTensor : ContDiff ℝ ∞ (curvatureTensor C) := by
  apply smooth_of_apply
  intro v
  have hc := C.smoothΓ
  have hd (a b c : E3) : ContDiff ℝ ∞ (fun x => fderiv ℝ C.Γ x a b c) := by
    have h := (hc.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      ((contDiff_id (E := E3)).prodMk (contDiff_const (c := a)))
    exact (h.clm_apply contDiff_const).clm_apply contDiff_const
  have hh (a b c : E3) : ContDiff ℝ ∞ (fun x => C.Γ x a (C.Γ x b c)) :=
    (hc.clm_apply contDiff_const).clm_apply
      ((hc.clm_apply contDiff_const).clm_apply contDiff_const)
  simp only [curvatureTensor_apply,curvature]
  exact (((hd _ _ _).sub (hd _ _ _)).add (hh _ _ _)).sub (hh _ _ _)

def curvatureDeriv : ∀ k : ℕ, E3 → Tensor (k+3)
  | 0 => curvatureTensor C
  | k+1 => covariant C (curvatureDeriv k)

theorem smooth_curvatureDeriv (k : ℕ) : ContDiff ℝ ∞ (curvatureDeriv C k) := by
  induction k with
  | zero => exact smooth_curvatureTensor C
  | succ k ih => exact smooth_covariant C ih

end Tensor

/-- The full tower associated to a smooth metric connection. -/
def tower : CurvatureTower C where
  D := Tensor.curvatureDeriv C
  smooth := Tensor.smooth_curvatureDeriv C
  initial := by intros; rfl
  deriv := fun k x v V => Tensor.covariant_cons C _ x v V

theorem CurvatureTower.canonical {C : MetricConnection g} (J : CurvatureTower C) (k : ℕ) :
    J.D k = C.tower.D k := by
  induction k with
  | zero =>
    funext x
    ext V : 1
    have he : V = ![V 0,V 1,V 2] := by ext i : 1; fin_cases i <;> rfl
    conv_lhs => rw [he,J.initial]
    rfl
  | succ k ih =>
    funext x
    ext V : 1
    obtain ⟨a,v,rfl⟩ : ∃ a v, V = Fin.cons a v :=
      ⟨V 0,Fin.tail V,(Fin.cons_self_tail V).symm⟩
    rw [J.deriv,C.tower.deriv,ih]

theorem CurvatureTower.unique {C : MetricConnection g} (J K : CurvatureTower C) : J = K := by
  have he : J.D = K.D := funext fun k => (J.canonical k).trans (K.canonical k).symm
  cases J
  cases K
  congr

end StationaryEnds.RiemannianAppendix.MetricConnection
