module

public import StationaryEnds.RiemannianAppendix.RegularPhase

/-!
# A polynomial parametrization of the half-space and its boundary
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

namespace Phase

variable (P : Phase k D)

theorem Lv : P.L P.v = 1 := P.unit

theorem decompose (x : E3) : x - P.T x = P.proj x + P.f x • P.v := by
  simp only [T,proj,sub_smul]
  abel

@[simp] theorem L_proj (x : E3) : P.L (P.proj x) = 0 := by
  simp [proj,P.Lv]

@[simp] theorem proj_proj (x : E3) : P.proj (P.proj x) = P.proj x := by
  change P.proj x - P.L (P.proj x) • P.v = P.proj x
  rw [P.L_proj,zero_smul,sub_zero]

theorem proj_bound (hk : 2 ≤ k) (hD : 1 ≤ D) (x : E3) :
    ‖P.proj x‖ ≤ (1+D^2) * ‖x‖ := by
  have hp := zero_lt_one.trans_le hD
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have h := P.L.le_of_opNorm_le (P.L_norm hk) x
  have ht := mul_le_mul h P.bound (norm_nonneg _) (by positivity)
  nlinarith

def half (b : Bool) (x : E3) : E3 :=
  P.proj x - (if b then 0 else (P.L x)^2) • P.v

theorem half_zero (b : Bool) : P.half b 0 = 0 := by simp [half,proj]

theorem L_half (b : Bool) (x : E3) :
    P.L (P.half b x) = -(if b then 0 else (P.L x)^2) := by
  rw [half,map_sub,P.L_proj,map_smul,P.Lv,smul_eq_mul,mul_one,zero_sub]

lemma half_jets_fixed (hk : 2 ≤ k) (hD : 1 ≤ D) (b : Bool) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (P : Phase k D), ∀ x ∈ closedBall (0:E3) 3,
      JetAt k B (P.half b) x := by
  obtain ⟨A,hA,ha⟩ := JetAt.compact (isCompact_closedBall (0:E3) 3)
    (f := id) (fun _ _ => contDiffAt_id) k
  let M := max A D
  have hm : 1 ≤ M := hD.trans (le_max_right _ _)
  let f : ((E3 →L[ℝ] ℝ) × E3 × E3) → E3 :=
    fun w => (w.2.2 - w.1 w.2.2 • w.2.1) -
      (if b then 0 else (w.1 w.2.2)^2) • w.2.1
  have hf : ContDiff ℝ ∞ f := by cases b <;> simp only [f,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  obtain ⟨B,_,hc⟩ := JetAt.compose_compact (E := E3) (isCompact_closedBall 0 M)
    (b := f) (fun _ _ => hf.contDiffAt) k hm
  refine ⟨max B 1,le_max_right _ _,fun P x hx => ?_⟩
  have hj := ((JetAt.constant k x P.L).mono le_rfl ((P.L_norm hk).trans
    (le_max_right A D))).pair (((JetAt.constant k x P.v).mono le_rfl
      (P.bound.trans (le_max_right A D))).pair
    ((ha x hx).mono le_rfl (le_max_left A D)))
  exact (hc _ x hj (by rw [mem_closedBall,dist_zero_right]; exact hj.value)).mono
    le_rfl (le_max_left _ _)

theorem half_jets (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (P : Phase k D) (b : Bool), ∀ x ∈ closedBall (0:E3) 3,
      JetAt k B (P.half b) x := by
  obtain ⟨A,hA,ha⟩ := half_jets_fixed hk hD true
  obtain ⟨B,_,hb⟩ := half_jets_fixed hk hD false
  refine ⟨max A B,hA.trans (le_max_left _ _),fun P b x hx => ?_⟩
  cases b
  · exact (hb P x hx).mono le_rfl (le_max_right _ _)
  · exact (ha P x hx).mono le_rfl (le_max_left _ _)

end Phase

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
