module

public import StationaryEnds.RiemannianAppendix.HorizontalPaths
public import StationaryEnds.RiemannianAppendix.HorizontalBracket

/-!
# The stationary equations on the orthonormal frame bundle

Write A and B for the two pullbacks of the standard hyperbolic
coframe. Their horizontal divergence, curl, and vertical derivatives
are expressed entirely in terms of their components.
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

open Completion.Coupled.Ernst

variable {v w : E3 → ℝ}

def component (v f : E3 → ℝ) (i : Index) (z : State) : ℝ :=
  fderiv ℝ f z.1 (column i z) / v z.1

abbrev A (v : E3 → ℝ) := component v v

abbrev B (v w : E3 → ℝ) := component v w

theorem smooth_component (hv : ContDiffAt ℝ ∞ v z.1) (hw : ContDiffAt ℝ ∞ w z.1)
    (hp : 0 < v z.1) (j : Index) : ContDiffAt ℝ ∞ (component v w j) z :=
  ((smooth_base (z:=z) (hw.fderiv_right (m:=∞) (by simp))).clm_apply
    (smooth_column j).contDiffAt).div (smooth_base hv) hp.ne'

theorem smooth_A (ho : StationaryAt (chartMetric g) v w z.1) (j : Index) :
    ContDiffAt ℝ ∞ (A v j) z :=
  smooth_component ho.norm ho.norm ho.lapse j

theorem smooth_B (ho : StationaryAt (chartMetric g) v w z.1) (j : Index) :
    ContDiffAt ℝ ∞ (B v w j) z :=
  smooth_component ho.norm ho.potential ho.lapse j

theorem H_component (hv : ContDiffAt ℝ ∞ v z.1) (hw : ContDiffAt ℝ ∞ w z.1)
    (hp : 0 < v z.1) (i j : Index) :
    H C i (component v w j) z = C.hessian w z.1 (column i z) (column j z) / v z.1 -
      A v i z * component v w j z := by
  have he : component v w j =ᶠ[𝓝 z]
      (fun y => H C j (base w) y / base v y) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((hw.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy
    rw [H_base C j (hy.differentiableAt one_ne_zero)]
    rfl
  rw [H_local C i he,H_div C i (smooth_H C j (smooth_base hw)) (smooth_base hv) hp.ne',
    H_hessian C i j hw,H_base C j (hw.differentiableAt (by simp)),
    H_base C i (hv.differentiableAt (by simp))]
  simp only [A,component,base]
  ring

theorem vertical_component (hv : ContDiffAt ℝ ∞ v z.1) (hw : ContDiffAt ℝ ∞ w z.1)
    (hp : 0 < v z.1) (a b i : Index) :
    V a b (component v w i) z = if b = i then component v w a z else 0 := by
  have he (t : ℝ) : component v w i (z + t • vertical a b z) =
      component v w i z + t * (if b = i then component v w a z else 0) := by
    split <;> rename_i hi <;> simp [component,column,vertical,slot_apply,hi,add_div,mul_div_assoc]
  have hd := along_state ((smooth_component hv hw hp i).differentiableAt (by simp))
    (vertical a b z)
  simp_rw [he] at hd
  have hlin := ((hasDerivAt_id' (0:ℝ)).mul_const
    (if b = i then component v w a z else 0)).const_add (component v w i z)
  exact (hd.unique hlin).trans (one_mul _)

theorem component_commute (hv : ContDiffAt ℝ ∞ v z.1) (hw : ContDiffAt ℝ ∞ w z.1)
    (hp : 0 < v z.1) (hz : regular g z) (i j k : Index) :
    H C i (H C j (component v w k)) z - H C j (H C i (component v w k)) z =
      -(∑ a, R C i j k a z * component v w a z) := by
  rw [H_commute_frame C i j (smooth_component hv hw hp k) hz]
  simp [vertical_component hv hw hp,mul_ite,Finset.sum_ite_irrel]

theorem R_ricci (hz : regular g z) (j a : Index) :
    -(∑ i, R C i j i a z) = C.ricciPair z.1 (column j z) (column a z) := by
  rw [C.ricciPair_frame _ _ hz,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact neg_eq_iff_add_eq_zero.mpr (by
    rw [R]
    exact add_comm _ _ |>.trans (C.skew _ _ _ _ _))

theorem ricci_components (ho : StationaryAt (chartMetric g) v w z.1) (i j : Index) :
    C.ricciPair z.1 (column i z) (column j z) =
      (A v i z * A v j z + B v w i z * B v w j z)/2 := by
  rw [C.ricciPair_orbit ho]
  simp only [A,B,component]
  ring

theorem A_symm (ho : StationaryAt (chartMetric g) v w z.1) (i j : Index) :
    H C i (A v j) z = H C j (A v i) z := by
  rw [H_component C ho.norm ho.norm ho.lapse,H_component C ho.norm ho.norm ho.lapse,
    C.hessian_symm ho.norm]
  simp only [A,mul_comm]

theorem B_curl (ho : StationaryAt (chartMetric g) v w z.1) (i j : Index) :
    H C i (B v w j) z = H C j (B v w i) z + B v w i z * A v j z - B v w j z * A v i z := by
  rw [H_component C ho.norm ho.potential ho.lapse,H_component C ho.norm ho.potential ho.lapse,
    C.hessian_symm ho.potential]
  simp only [B]
  ring

theorem energy_frame (v w : E3 → ℝ) (hz : regular g z) :
    C.ernstEnergy v w z.1 = (∑ i, ((A v i z)^2 + (B v w i z)^2)) / 2 := by
  rw [ernstEnergy,C.gradientSq_frame v _ hz,C.gradientSq_frame w _ hz]
  simp only [A,B,component,column,div_pow,← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem div_A (ho : StationaryAt (chartMetric g) v w z.1) (hz : regular g z) :
    (∑ i, H C i (A v i) z) = -(∑ i, (B v w i z)^2) := by
  have hp := ho.lapse
  have hd := C.laplace_norm ho
  rw [C.laplace_frame _ _ hz,C.gradientSq_frame _ _ hz,C.gradientSq_frame _ _ hz] at hd
  simp only [A,H_component C ho.norm ho.norm hp]
  simp only [component,column,B,Finset.sum_sub_distrib,
    ← sq,div_pow,← Finset.sum_div]
  rw [hd]
  field_simp
  ring

theorem div_B (ho : StationaryAt (chartMetric g) v w z.1) (hz : regular g z) :
    (∑ i, H C i (B v w i) z) = ∑ i, A v i z * B v w i z := by
  have hp := ho.lapse
  have hd := C.laplace_twist ho
  rw [C.laplace_frame _ _ hz,C.gradient_product _ _ _ hz] at hd
  simp only [B,H_component C ho.norm ho.potential hp]
  simp only [A,component,column,
    Finset.sum_sub_distrib,div_mul_div_comm,← Finset.sum_div]
  rw [hd]
  field_simp
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
