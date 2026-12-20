module

public import StationaryEnds.RiemannianAppendix.OrbitLaplacian
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Horizontal differentiation of moving-frame components

The horizontal vector fields on pairs of a point and a linear frame
move along a frame column while parallel transporting every column.
On the orthonormal locus their sum of squares on a base function is
the metric Laplacian. No injectivity-radius lower bound is involved.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

abbrev Index := Fin 3
abbrev State := E3 × Frame
abbrev Field := State → ℝ

variable {g : E3 → Bil3} (C : MetricConnection g)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : Field} {z : State} {i j k : Index}

def base {F : Type} (f : E3 → F) (z : State) := f z.1

def column (i : Index) (z : State) := z.2 (axes i)

def horizontal (i : Index) (z : State) : State :=
  (column i z,-(C.Γ z.1 (column i z)).comp z.2)

def H (i : Index) (f : State → F) (z : State) : F :=
  fderiv ℝ f z (horizontal C i z)

def L (f : Field) (z : State) : ℝ := ∑ i, H C i (H C i f) z

def regular (g : E3 → Bil3) (z : State) : Prop := OrthonormalAt (g z.1) z.2

theorem smooth_column (i : Index) : ContDiff ℝ ∞ (column i) :=
  contDiff_snd.clm_apply contDiff_const

theorem smooth_horizontal (i : Index) : ContDiff ℝ ∞ (horizontal C i) :=
  (smooth_column i).prodMk (((C.smoothΓ.comp contDiff_fst).clm_apply
    (smooth_column i)).clm_comp contDiff_snd).neg

theorem smooth_H (i : Index) {f : State → F} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (H C i f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (smooth_horizontal C i).contDiffAt

theorem smooth_L (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (L C f) z :=
  ContDiffAt.sum fun i _ => smooth_H C i (smooth_H C i hf)

theorem H_sum {ι : Type} [Fintype ι] (i : Index) {f : ι → State → F}
    (hf : ∀ k, ContDiffAt ℝ ∞ (f k) z) :
    H C i (fun y => ∑ k, f k y) z = ∑ k, H C i (f k) z := by
  have h := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun k _ => ((hf k).differentiableAt (by simp)).hasFDerivAt)
  rw [H,h.fderiv,sum_apply]
  rfl

theorem H_mul (i : Index) (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z) :
    H C i (fun y => f y * h y) z = H C i f z * h z + f z * H C i h z := by
  change fderiv ℝ (f*h) z (horizontal C i z) = _
  rw [fderiv_mul (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,H,H]
  ring

theorem H_add (i : Index) {f h : State → F} (hf : ContDiffAt ℝ ∞ f z)
    (hh : ContDiffAt ℝ ∞ h z) :
    H C i (fun y => f y + h y) z = H C i f z + H C i h z := by
  change fderiv ℝ (f+h) z (horizontal C i z) = _
  rw [fderiv_add (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),add_apply]
  rfl

theorem H_sub (i : Index) {f h : State → F} (hf : ContDiffAt ℝ ∞ f z)
    (hh : ContDiffAt ℝ ∞ h z) :
    H C i (fun y => f y - h y) z = H C i f z - H C i h z := by
  change fderiv ℝ (f-h) z (horizontal C i z) = _
  rw [fderiv_sub (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),sub_apply]
  rfl

theorem smooth_base {f : E3 → F} (hf : ContDiffAt ℝ ∞ f z.1) :
    ContDiffAt ℝ ∞ (base f) z := hf.comp z contDiffAt_fst

theorem H_base (i : Index) {f : E3 → F} (hf : DifferentiableAt ℝ f z.1) :
    H C i (base f) z = fderiv ℝ f z.1 (column i z) := by
  change fderiv ℝ (f ∘ Prod.fst) z _ = _
  rw [fderiv_comp z hf differentiableAt_fst,fderiv_fst]
  rfl

theorem column_derivative (j : Index) (z p : State) :
    fderiv ℝ (column j) z p = p.2 (axes j) := by
  let T : State →L[ℝ] E3 := (ContinuousLinearMap.apply ℝ E3 (axes j)).comp
    (ContinuousLinearMap.snd ℝ E3 Frame)
  exact DFunLike.congr_fun (T.hasFDerivAt (x:=z)).fderiv p

theorem H_column (i j : Index) (z : State) :
    H C i (column j) z = -C.Γ z.1 (column i z) (column j z) := by
  rw [H,column_derivative]
  rfl

theorem H_hessian (i j : Index) {v : E3 → ℝ} (hv : ContDiffAt ℝ ∞ v z.1) :
    H C i (H C j (base v)) z = C.hessian v z.1 (column i z) (column j z) := by
  have he : H C j (base v) =ᶠ[𝓝 z]
      (fun y => base (fderiv ℝ v) y (column j y)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((hv.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy
    exact H_base C j (hy.differentiableAt one_ne_zero)
  have hd := ((hv.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
  rw [H,he.fderiv_eq,fderiv_clm_apply (smooth_base
    (z:=z) (hv.fderiv_right (m:=∞) (by simp)) |>.differentiableAt (by simp))
    ((smooth_column j).differentiable (by simp) z)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [C.hessian_eq hv]
  change fderiv ℝ v z.1 (H C i (column j) z) +
    H C i (base (fderiv ℝ v)) z (column j z) = _
  rw [H_base C i hd,H_column,map_neg]
  ring

theorem L_base {v : E3 → ℝ} (hv : ContDiffAt ℝ ∞ v z.1) (hz : regular g z) :
    L C (base v) z = C.laplace v z.1 := by
  rw [C.laplace_frame v z.1 hz,L]
  exact Finset.sum_congr rfl fun _ _ => H_hessian C _ _ hv

theorem H_neg (i : Index) {f : State → F} (z : State) :
    H C i (fun y => -f y) z = -H C i f z := by
  change fderiv ℝ (-f) z _ = _
  rw [fderiv_neg]
  rfl

theorem H_const (i : Index) (c : F) (z : State) : H C i (fun _ => c) z = 0 := by
  rw [H,fderiv_const_apply,zero_apply]

theorem H_local (i : Index) {f h : State → F} (he : f =ᶠ[𝓝 z] h) : H C i f z = H C i h z := by
  rw [H,H,he.fderiv_eq]

theorem along_state {f : State → F} (hf : DifferentiableAt ℝ f z) (p : State) :
    HasDerivAt (fun t : ℝ => f (z + t • p)) (fderiv ℝ f z p) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const p).const_add z)
  have h : DifferentiableAt ℝ f (z + (0:ℝ) • p) := by simpa
  simpa [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 hd

theorem H_div (i : Index) (hf : ContDiffAt ℝ ∞ f z) (hh : ContDiffAt ℝ ∞ h z)
    (hp : h z ≠ 0) :
    H C i (fun y => f y / h y) z = H C i f z / h z - f z * H C i h z / (h z)^2 := by
  have hd := along_state (hf.differentiableAt (by simp)) (horizontal C i z)
  have he := along_state (hh.differentiableAt (by simp)) (horizontal C i z)
  have hj := along_state ((hf.div hh hp).differentiableAt (by simp)) (horizontal C i z)
  have hk := hj.unique (hd.div he (by simp [hp]))
  simp only [zero_smul,add_zero] at hk
  change fderiv ℝ (f/h) z (horizontal C i z) = _
  rw [hk,H,H]
  field_simp

theorem H_square (i : Index) (hf : ContDiffAt ℝ ∞ f z) :
    H C i (fun y => f y ^ 2) z = 2 * f z * H C i f z := by
  simp only [sq,H_mul C i hf hf]
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
