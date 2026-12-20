module

public import StationaryEnds.ReverseReduction

/-!
# Mixed Einstein equations and the twist one-form

The mixed components of the spacetime Ricci tensor at a normalized
point are the curl of the metric dual of the shift curvature, up to
a constant factor. The second-jet calculation uses the symmetry of the
metric and commutation of mixed shift derivatives only.
-/

@[expose] public section

namespace StationaryEnds.Completion.Twist

open Matrix Filter Topology Set Eikonal
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- Curl components of a one-form with first derivatives indexed
by coordinate, then by one-form slot. -/
def curl (a : Fin 3 → Fin 3 → ℝ) : Point :=
  ![a 1 2 - a 2 1, a 2 0 - a 0 2, a 0 1 - a 1 0]

theorem curl_levi (a : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    a i j - a j i = ∑ k, levi i j k * curl a k := by
  fin_cases i <;> fin_cases j <;> simp [levi_eq,Fin.sum_univ_three,curl]

/-- At a normalized point, the derivative of the covector
`V² γ(curl α, ·) / √det γ`. -/
noncomputable def jet (dV : Point) (a : Fin 3 → Fin 3 → ℝ)
    (b d : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (2 * dV i - (1/2) * ∑ l, d l l i) * curl a j +
    (∑ k, d j k i * curl a k) + curl (b i) j

set_option maxHeartbeats 1800000 in
/-- The mixed Ricci components give the missing skew derivatives.
No twist potential or first-order twist equation is assumed. -/
theorem mixed_jet (dV : Point) (ddV a : Fin 3 → Fin 3 → ℝ)
    (b d : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hd : ∀ i j k, d i j k = d j i k)
    (hb : ∀ i j k, b i j k = b j i k) (i : Fin 3) :
    ricJet eta4 (dG4 dV a d) (d2G4 dV ddV a b d c) 0 i.succ =
      -(1/2:ℝ) * curl (jet dV a b d) i := by
  unfold ricJet ricAt riemAt dchrJet
  simp only [eta4_conj_dG4]
  fin_cases i <;>
    simp [chrAt,Fin.sum_univ_four,eta4,blk4,dG4,d2G4,jet,curl,
      Fin.sum_univ_three,Matrix.one_apply] <;>
    simp only [hd 1 0 0,hd 1 0 1,hd 1 0 2,hd 2 0 0,hd 2 0 1,hd 2 0 2,
      hd 2 1 0,hd 2 1 1,hd 2 1 2,hb 1 0 1,hb 2 0 2,hb 2 1 2] <;>
    ring

noncomputable def derivatives (α : Point → Point) (x : Point) (i j : Fin 3) : ℝ :=
  pd i (fun y => α y j) x

noncomputable def density (γ : Point → Eikonal.Mat) (V : Point → ℝ) (x : Point) : ℝ :=
  V x ^ 2 * (√((γ x).det))⁻¹

/-- The positive-coordinate Hodge dual of the shift curvature times
the squared norm. The physical orientation uses its negative. -/
noncomputable def dual (γ : Point → Eikonal.Mat) (V : Point → ℝ) (α : Point → Point) (x : Point) : Point :=
  density γ V x • (γ x *ᵥ curl (derivatives α x))

theorem dual_entry (γ : Point → Eikonal.Mat) (V : Point → ℝ) (α : Point → Point) (x : Point) (j : Fin 3) :
    dual γ V α x j = density γ V x * ∑ k, γ x j k * curl (derivatives α x) k := rfl

variable {α : Point → Point} {γ γi : Point → Eikonal.Mat} {V W : Point → ℝ} {x : Point}

theorem shift_identity (hi : γi x * γ x = 1) (hd : 0 < (γ x).det) (hv : V x ≠ 0)
    (hw : grad W x = dual γ V α x) (i j : Fin 3) :
    pd i (fun y => α y j) x - pd j (fun y => α y i) x = twistComp γ γi V W x i j := by
  have hB : γi x *ᵥ grad W x = density γ V x • curl (derivatives α x) := by
    rw [hw,dual,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
  have hh (k : Fin 3) : ∑ l, levi i j k * γi x k l * pd l W x =
      levi i j k * (density γ V x * curl (derivatives α x) k) := by
    have hc : (γi x *ᵥ grad W x) k = density γ V x * curl (derivatives α x) k := congrFun hB k
    rw [← hc]
    simp only [Matrix.mulVec,dotProduct,grad,Finset.mul_sum,mul_assoc]
  have hp := Real.sqrt_pos.mpr hd
  rw [twistComp]
  simp_rw [hh]
  rw [Finset.mul_sum]
  refine (curl_levi (derivatives α x) i j).trans (Finset.sum_congr rfl fun k _ => ?_)
  unfold density
  field_simp

theorem curl_smooth {m : WithTop ℕ∞} (h : ∀ j, ContDiffAt ℝ (m+1) (fun y => α y j) x)
    (j : Fin 3) : ContDiffAt ℝ m (fun y => curl (derivatives α y) j) x := by
  have hd (i j : Fin 3) := contDiffAt_pd (m:=m) (h j) le_rfl i
  fin_cases j <;> exact (hd _ _).sub (hd _ _)

theorem dual_smooth {m : WithTop ℕ∞} (h : ∀ j, ContDiffAt ℝ (m+1) (fun y => α y j) x)
    (hv : ContDiffAt ℝ m V x)
    (hg : ∀ i j, ContDiffAt ℝ m (fun y => γ y i j) x)
    (hp : 0 < (γ x).det) (j : Fin 3) :
    ContDiffAt ℝ m (fun y => dual γ V α y j) x := by
  have hd : ContDiffAt ℝ m (fun y => (γ y).det) x := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have hs : ContDiffAt ℝ m (density γ V) x :=
    (hv.pow 2).mul ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne')
  simp only [dual_entry]
  exact hs.mul (ContDiffAt.sum fun k _ => (hg j k).mul (curl_smooth h k))

theorem density_derivative (hg : MetricNear γ γi x) (h₀ : γ x = 1) (hv : V x = 1)
    (hd : DifferentiableAt ℝ V x) (i : Fin 3) :
    pd i (density γ V) x = 2 * pd i V x - (1/2) * (dMat γ i x).trace := by
  have hdet : (γ x).det = 1 := by rw [h₀,Matrix.det_one]
  have he : DifferentiableAt ℝ (fun y => (γ y).det) x := by
    have ha : DifferentiableAt ℝ (fun z p q => γ z p q) x :=
      differentiableAt_pi.mpr fun p => differentiableAt_pi.mpr (hg.diff p)
    exact (differentiable_detArr _).comp x ha
  have hsq := he.sqrt (show (γ x).det ≠ 0 by rw [hdet]; norm_num)
  have hp : pd i (fun y => √((γ y).det)) x = (1/2) * (dMat γ i x).trace := by
    rw [pd_of_hasFDerivAt (he.hasFDerivAt.sqrt (show (γ x).det ≠ 0 by rw [hdet]; norm_num))]
    simp only [_root_.smul_apply,smul_eq_mul,hdet,Real.sqrt_one]
    rw [← pd,pd_det hg.diff (by rw [hdet]; exact isUnit_one),hdet,h₀,
      inv_one,Matrix.one_mul]
    ring
  have hn : √((γ x).det) ≠ 0 := by rw [hdet]; norm_num
  have hf : DifferentiableAt ℝ (fun y => V y ^ 2) x := hd.pow 2
  have hk : DifferentiableAt ℝ (fun y => (√((γ y).det))⁻¹) x := hsq.inv hn
  unfold density
  rw [pd_mul hf hk,pd_inv_fun hsq hn,hp,
    show (fun y => V y ^ 2) = fun y => V y * V y from funext fun _ => sq _,
    pd_mul hd hd,hdet,Real.sqrt_one,hv]
  ring

theorem curl_derivative (h : ∀ j, ContDiffAt ℝ 2 (fun y => α y j) x) (i j : Fin 3) :
    pd i (fun y => curl (derivatives α y) j) x =
      curl (fun k l => pd i (pd k (fun y => α y l)) x) j := by
  have hd (k l : Fin 3) := differentiableAt_pd_of_c2 (h l) k
  fin_cases j <;> exact pd_sub (hd _ _) (hd _ _) i

theorem normal_derivative (hg : MetricC3 γ γi x) (h₀ : γ x = 1)
    (hv : V x = 1) (hd : DifferentiableAt ℝ V x)
    (ha : ∀ j, ContDiffAt ℝ 2 (fun y => α y j) x)
    (i j : Fin 3) :
    derivatives (dual γ V α) x i j = jet (grad V x) (derivatives α x)
      (fun m k l => pd m (pd k (fun y => α y l)) x)
      (fun k l m => pd m (fun y => γ y k l) x) i j := by
  have hdet : (γ x).det = 1 := by rw [h₀,Matrix.det_one]
  have he : DifferentiableAt ℝ (fun y => (γ y).det) x := by
    have hA : DifferentiableAt ℝ (fun z p q => γ z p q) x :=
      differentiableAt_pi.mpr fun p => differentiableAt_pi.mpr (hg.metricNear.diff p)
    exact (differentiable_detArr _).comp x hA
  have hρ : DifferentiableAt ℝ (density γ V) x :=
    (hd.pow 2).mul ((he.sqrt (by rw [hdet]; norm_num)).inv (by rw [hdet]; norm_num))
  have hc (k : Fin 3) : DifferentiableAt ℝ (fun y => curl (derivatives α y) k) x :=
    (curl_smooth (m:=1) (by norm_num; exact ha) k).differentiableAt one_ne_zero
  have hb (k : Fin 3) := (hg.metricNear.diff j k).fun_mul (hc k)
  have hρ₀ : density γ V x = 1 := by simp [density,hv,hdet]
  unfold derivatives
  simp only [dual_entry]
  rw [pd_mul hρ (DifferentiableAt.fun_sum fun k _ => hb k),density_derivative hg.metricNear h₀ hv hd,
    pd_sum _ (fun k _ => hb k)]
  simp only [pd_mul (hg.metricNear.diff _ _) (hc _),curl_derivative ha,hρ₀,
    h₀,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,jet,Matrix.trace,dMat,Matrix.diag,Matrix.of_apply,grad]
  unfold derivatives
  ring

theorem normal_closed {p : Fin 4 → ℝ}
    (hv : ContDiffAt ℝ 3 V (spat p))
    (ha : ∀ i, ContDiffAt ℝ 3 (fun y => α y i) (spat p)) (hg : MetricC3 γ γi (spat p))
    (hv₀ : V (spat p) = 1) (ha₀ : α (spat p) = 0) (hg₀ : γ (spat p) = 1)
    (hr : ∀ μ ν, ricci (stat4 V α γ) (stat4Inv V α γi) μ ν p = 0)
    (i j : Fin 3) :
    derivatives (dual γ V α) (spat p) i j = derivatives (dual γ V α) (spat p) j i := by
  have hi : γi (spat p) = 1 := by
    have h := hg.metricNear.inv_mul
    rw [hg₀,Matrix.mul_one] at h
    exact h
  have hc := metricC3_stat4 hv (show V (spat p) ≠ 0 by rw [hv₀]; norm_num) ha hg
  let x := spat p
  let a := derivatives α x
  let b := fun m k l => pd m (pd k (fun y => α y l)) x
  let d := fun k l m => pd m (fun y => γ y k l) x
  let c := fun k l m n => pd m (pd n (fun y => γ y k l)) x
  let ddV := fun m k => pd m (pd k V) x
  have ha₂ (k : Fin 3) : ContDiffAt ℝ 2 (fun y => α y k) x := (ha k).of_le (by norm_num)
  have hd (k l m : Fin 3) : d k l m = d l k m :=
    pd_congr (hg.symm.mono fun _ hy => symm_apply_of_transpose hy k l) m
  have hb (m k l : Fin 3) : b m k l = b k m l := pd_comm (ha₂ l) m k
  have hz (k : Fin 3) : curl (jet (grad V x) a b d) k = 0 := by
    have hm := mixed_jet (grad V x) ddV a b d c hd hb k
    have he := hr 0 k.succ
    rw [ricci_eq_ricJet hc,show stat4Inv V α γi p = eta4 by
      rw [stat4Inv,hv₀,ha₀,hi,stationaryMetric4DInv_normal],
      dMat_stat4_normal hv ha hg.smooth hv₀ ha₀ hg₀,
      d2Mat_stat4_normal hv ha hg.smooth hv₀ ha₀ hg₀] at he
    change ricJet eta4 (dG4 (grad V x) a d) (d2G4 (grad V x) ddV a b d c) 0 k.succ = 0 at he
    linarith
  have hh := normal_derivative hg hg₀ hv₀ (hv.differentiableAt (by norm_num)) ha₂
  apply sub_eq_zero.mp
  rw [hh,hh,curl_levi]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hz k)

end StationaryEnds.Completion.Twist
