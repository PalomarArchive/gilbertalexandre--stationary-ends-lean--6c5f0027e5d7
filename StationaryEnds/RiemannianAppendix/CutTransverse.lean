module

public import StationaryEnds.RiemannianAppendix.ResizedCut

/-!
# A uniform transverse derivative for the cut at the scale of the piece
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)

open Kernel Straighten

variable {b : ℝ}

def levelChart (i : J.Index) (E : C.Exponential Φ x) (b : ℝ) :=
  J.defining i ∘ Φ ∘ chart E b (decade n J.k)

theorem levelChart_eq (hx : x ∈ J.surface i) (E : C.Exponential Φ x) (b : ℝ) :
    J.levelChart i E b = J.direction i •
      (fun y => J.raisedCut i E b y + -(J.raisedCut i E b 0)) := by
  have he := J.vanishes hx
  rw [phase,sub_eq_zero] at he
  funext z
  simp only [levelChart,Function.comp_apply,defining,phase,raisedCut,raised,
    RegularCut.pull,chart_zero,he,Pi.smul_apply,smul_eq_mul]
  ring

theorem levelChart_jets (E : C.Exponential Φ x) (hE :
    (A.T (J.level i)).φ x = Φ ∘ chart E a (decade n (J.level i)))
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ J.surface i) (hw' : w ≤ 1)
    (hu : ∀ z ∈ closedBall (0:E3) 1, Φ (chart E b (decade n J.k) z) ∈ J.narrow i) :
    ∀ z ∈ closedBall (0:E3) 1, JetAt liftOrder (2*D) (J.levelChart i E b) z := by
  intro z hz
  have hj := J.resized E hE ha hb hba hx hw' hz (hu z hz)
  have hm := (J.resized E hE ha hb hba hx hw' (mem_closedBall_self zero_le_one)
    (hu 0 (mem_closedBall_self zero_le_one))).value
  rw [J.levelChart_eq hx]
  exact ((hj.add_const (-(J.raisedCut i E b 0))).smul (J.direction i)).mono le_rfl
    (by rw [J.factor,norm_neg]; linarith)

theorem transverse (E : C.Exponential Φ x) (hb : 0 < b) (hD : 0 < D)
    (hx : x ∈ J.surface i) (hw' : w ≤ 1) :
    ∃ v, fderiv ℝ (J.levelChart i E b) 0 v = 1 ∧ ‖v‖ ≤ 10*D / (b*w) := by
  let T := A.T (J.level i)
  let R := decade n J.k
  let U := decade n (J.level i)
  let f := T.pull Φ
  have hU : 0 < U := decade_pos _ _
  have h₁ : E.F 0 ∈ T.strip Φ := by
    rw [show E.F 0 = Φ.symm x from Φ.injective (by rw [E.base,Φ.apply_symm_apply])]
    exact J.surface_strip hx
  have h₂ : ContDiffAt ℝ ∞ f (E.F 0) :=
    (A.normal (J.level i)).band_smooth hU hw' h₁
  have h₃ : ContDiffAt ℝ ∞ (J.raisedCut i E b) 0 := by
    have hf : ContDiffAt ℝ ∞ f (chart E b R 0) := by simpa [chart] using h₂
    exact ((contDiffAt_const (c := (10:ℝ))).mul
      (hf.comp _ (chart_smooth E b R).contDiffAt)).sub contDiffAt_const
  obtain ⟨u,hu,he⟩ := unit_axis E f 2
  let d := fderiv ℝ (J.levelChart i E b) 0 u
  have hd : b*w ≤ |d| * (10*D) := by
    have hd₀ : d = J.direction i * (10*(b*R*√(C.gradientSq f (E.F 0)))) := by
      unfold d
      rw [J.levelChart_eq hx]
      have h₄ := ((((h₃.differentiableAt (by simp)).hasFDerivAt).add_const
        (-(J.raisedCut i E b 0))).const_smul (J.direction i)).fderiv
      rw [h₄,smul_apply,smul_eq_mul,raisedCut,
        raised_first E h₂,he,← C.gradient_pair,C.normal_pair,ite_eq_left rfl]
    have hh := T.band (Φ (E.F 0)) h₁
    rw [(A.normal (J.level i)).band_grad hU hw' h₁] at hh
    have hm : w ≤ 10*(U*√(C.gradientSq f (E.F 0)))*D := hh
    have hR : U ≤ 10*R := (J.scale_bound i).2
    rw [hd₀,abs_mul,J.factor,one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left hm hb.le, mul_le_mul_of_nonneg_right hR
      (show 0 ≤ b * √(C.gradientSq f (E.F 0)) * D by positivity)]
  have hd' : 0 < |d| := pos_of_mul_pos_left ((mul_pos hb hw).trans_le hd) (by positivity)
  refine ⟨d⁻¹ • u,?_,?_⟩
  · rw [map_smul,smul_eq_mul,show fderiv ℝ _ 0 u = d from rfl,inv_mul_cancel₀
      (abs_pos.mp hd')]
  · rw [norm_smul,hu,mul_one,norm_inv,Real.norm_eq_abs,le_div_iff₀ (mul_pos hb hw),
      inv_mul_le_iff₀ hd']
    exact hd

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
