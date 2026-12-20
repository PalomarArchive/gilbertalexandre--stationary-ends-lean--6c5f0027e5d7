module

public import StationaryEnds.Completeness.AtlasBochner
public import StationaryEnds.Completeness.AtlasSubcritical
public import StationaryEnds.Completeness.LapseDecay

/-!
# Lapse growth on an arbitrary complete end

The Bochner estimate controls the final half of a minimizing segment
from the collapsed core. The index estimate controls its middle, with
the remaining initial values bounded on a compact annulus.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

variable {D : Core A} {L : X → ℝ} {p : ℝ} {γ : ℝ → Point G D}

variable [T2Space X] [PreconnectedSpace X] {N : X → ℝ} {P : Point G D}

lemma VacuumTail.unit [ProperSpace (Point G D)] (h : VacuumTail G D N)
    (C : MetricConnection g) (hm : Matches G F g v)
    (hP : F v = P.val) (hp : P ≠ base G D) (hw : g v w w = 1) :
    dist P (base G D) * |fderiv ℝ (lapseLog N ∘ F) v w| ≤ 15 := by
  have hx : F v ∉ D.carrier := by rw [hP]; exact (outside_iff _).mpr hp
  obtain ⟨V,W,he,hs,hh⟩ := h.energy_near C hm hx
  have h' := hs.self_of_nhds
  have he' : C.ernstEnergy V W v = energy G P.val :=
    hh.self_of_nhds.symm.trans (congrArg _ hP)
  have h₁ := (unit_bound C (logLapse V) hw).trans (C.logLapse_bound W h'.norm h'.lapse)
  rw [he'] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (h.decay P hp)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_abs,(lapseLog_eq he).fderiv_eq]
  linarith

lemma VacuumTail.final_half [ProperSpace (Point G D)] (h : VacuumTail G D N)
    (hb : 0 < b) (hγ : UnitArc γ (Icc b (2*b)))
    (hd : ∀ t ∈ Icc b (2*b), dist (γ t) (base G D) = t) :
    |lapseLog N (γ (2*b)).val - lapseLog N (γ b).val| ≤ 15 := by
  have hn (t : ℝ) (ht : t ∈ Icc b (2*b)) : γ t ≠ base G D :=
    dist_pos.mp ((hb.trans_le ht.1).trans_eq (hd t ht).symm)
  have ht : b < 2*b := by linarith
  obtain ⟨F,g,C,H⟩ := hγ.minimizing_tube ht hn
  let f := lapseLog N ∘ F
  have hu := H.geodesic
  have ha := along_regular (ℓ := f) hu
    (fun _ ht => (h.ricci C (H.agreement _ ht) (H.away ht)).1)
  have hf (t : ℝ) (ht : t ∈ Ico b (2*b)) :
      ‖alongDerivative f axis (fun _ => axes 0) t‖ ≤ 15 / b := by
    have ht' := Ico_subset_Icc_self ht
    have hh := h.unit C (H.agreement _ ht') (H.central _ ht') (hn _ ht') (hu.unit _ ht')
    rw [hd _ ht'] at hh
    rw [Real.norm_eq_abs,le_div_iff₀ hb,mul_comm]
    exact (mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)).trans hh
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (ha.1 t ht).hasDerivWithinAt) hf (2*b) (right_mem_Icc.mpr ht.le)
  rw [Real.norm_eq_abs,show 2*b-b = b by ring,div_mul_cancel₀ _ hb.ne'] at hh
  simpa only [Function.comp_apply,f,H.central _ (left_mem_Icc.mpr ht.le),
    H.central _ (right_mem_Icc.mpr ht.le)] using hh

def Growth (G : Riemannian A) (D : Core A) (L : X → ℝ) (M : ℝ) :=
  ∀ P : Point G D, 1 ≤ dist P (base G D) → |L P.val| ≤ M + log (1 + dist P (base G D))/2

theorem VacuumTail.growth [ProperSpace (Point G D)] (h : VacuumTail G D N) :
    ∃ M, Growth G D (lapseLog N) M := by
  let o := base G D
  let L := lapseLog N
  let K := closedBall o 2 ∩ {P | 1 ≤ dist P o}
  have hk : IsCompact K := (isCompact_closedBall o 2).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hc : ContinuousOn (fun P : Point G D => L P.val) K := by
    intro P hp
    have hn : P ≠ base G D := dist_pos.mp (zero_lt_one.trans_le hp.2)
    exact ((h.control.smooth.continuousAt (D.outside ((outside_iff _).mpr hn))).comp
      (continuous_val hn)).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  have hm (P : Point G D) (hp : 1 ≤ dist P o) (hp' : dist P o ≤ 2) : |L P.val| ≤ M :=
    (Real.norm_eq_abs _).symm.le.trans (hM P ⟨hp',hp⟩)
  refine ⟨M+18,fun P hp => ?_⟩
  change |L P.val| ≤ M+18+log (1+dist P o)/2
  by_cases hd : dist P o ≤ 2
  · have hn := Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ))
      (dist_nonneg (x := P) (y := o)))
    linarith [hm _ hp hd]
  let b := dist P o / 2
  have hb : 1 ≤ b := by unfold b; linarith
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨γ,hγ,h₀,h₁⟩ := unit_arc (intermediate G D) o P
  rw [dist_comm o P,show dist P o = 2*b by unfold b; ring] at hγ h₁
  have hd (t : ℝ) (ht : t ∈ Icc 0 (2*b)) : dist (γ t) o = t := by
    have he := hγ t ht 0 (left_mem_Icc.mpr (by linarith))
    rwa [h₀,sub_zero,abs_of_nonneg ht.1] at he
  have h₂ : Icc b (2*b) ⊆ Icc 0 (2*b) := Icc_subset_Icc hb'.le le_rfl
  have hf := h.final_half hb' (hγ.mono h₂) (fun _ ht => hd _ (h₂ ht))
  rw [h₁] at hf
  have h₃ : Icc (1/2) (2*b) ⊆ Icc 0 (2*b) := Icc_subset_Icc (by norm_num) le_rfl
  have hn (t : ℝ) (ht : t ∈ Icc (1/2) (2*b)) : γ t ≠ o := by
    apply dist_pos.mp
    rw [hd t (h₃ ht)]
    linarith [ht.1]
  have hu := h.control.log_bound zero_lt_one hb (hγ.mono h₃) hn
  rw [div_one] at hu
  have hv := hd 1 ⟨zero_le_one,by linarith⟩
  have hw := hm (γ 1) hv.ge (hv.le.trans (by norm_num))
  have hh : log b ≤ log (1+dist P o) := Real.log_le_log hb' (by unfold b at *; linarith)
  change |L P.val - L (γ b).val| ≤ 15 at hf
  change |L (γ b).val - L (γ 1).val| ≤ log b/2+3 at hu
  rw [abs_le] at hf hu hw ⊢
  constructor <;> linarith

lemma Growth.exp_lower {M : ℝ} (h : Growth G D L M) (hp : |p| ≤ 2)
    (x : X) (hx : 1 ≤ G.distance D x D.center) :
    exp (-(2*M)) / (1 + G.distance D x D.center) ≤ exp (-p * L x) := by
  have hy : x ∉ D.carrier := by
    intro hh
    rw [G.core_distance hh D.contains] at hx
    exact not_le_of_gt zero_lt_one hx
  have hd : dist (project G D x) (base G D) = G.distance D x D.center := by
    rw [← project_core G D.contains,dist_project]
  have hl := h (project G D x) (hx.trans_eq hd.symm)
  rw [project_outside G hy,hd] at hl
  have h₁ : 0 < 1 + G.distance D x D.center := by linarith
  have hi := mul_le_mul_of_nonneg_right hp (abs_nonneg (L x))
  have ht : p * L x ≤ 2*M + log (1 + G.distance D x D.center) := by
    rw [← abs_mul] at hi
    linarith [le_trans (le_abs_self _) hi]
  have he : exp (p * L x) ≤ exp (2*M) * (1+G.distance D x D.center) := by
    simpa only [Real.exp_add,Real.exp_log h₁] using Real.exp_le_exp.mpr ht
  rw [neg_mul,Real.exp_neg,Real.exp_neg,div_eq_mul_inv,← mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) he

end StationaryEnds.Completeness.Full
