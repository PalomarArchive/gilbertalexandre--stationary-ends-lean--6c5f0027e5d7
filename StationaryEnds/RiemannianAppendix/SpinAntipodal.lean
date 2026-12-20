module

public import StationaryEnds.RiemannianAppendix.SpinAngle

/-!
# The half-period flip on the secant circle

At half a period the normalized chord is antipodal. Transporting a
frame around it gives a precise parity for the integral of its angular
form, without selecting a spanning disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

lemma anti_product {u v : E3} {q r : ℍ} (hq : Lift u v q) (hr : vec (-u) * r = r * i) :
    i * (revQ q * r) = -(revQ q * r * i) := by
  rw [revQ_unit hq.unit]
  apply mul_left_cancel₀ hq.nonzero
  rw [← mul_assoc,← hq.axis,mul_assoc,mul_inv_cancel_left₀ hq.nonzero,
    mul_neg,← mul_assoc,mul_inv_cancel_left₀ hq.nonzero,← hr,map_neg,neg_mul,neg_neg]

def projJ : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ (-1) 0 (-1))
def projK : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ (-1) 0 (-1))

lemma flip_form {q : ℍ} (h : i * q = -(q * i)) :
    q = ⟨0,0,projJ q,projK q⟩ := by
  have h₁ := congrArg QuaternionAlgebra.re h
  have h₂ := congrArg QuaternionAlgebra.imI h
  simp [i] at h₁ h₂
  exact Quaternion.ext _ _ (by change q.re = 0; linarith)
    (by change q.imI = 0; linarith) rfl rfl

lemma flip_length {q : ℍ} (h : i * q = -(q * i)) (hu : ‖q‖ = 1) :
    (projJ q)^2 + (projK q)^2 = 1 := by
  have hh := normSq_eq_norm_mul_self q
  rw [hu,flip_form h,normSq_def'] at hh
  simpa using hh

lemma flip_reverse {q : ℍ} (h : i * q = -(q * i)) (hu : ‖q‖ = 1) :
    q⁻¹ = -q := by
  rw [← revQ_unit hu]
  change star q = -q
  rw [flip_form h]
  ext <;> simp

lemma flip_eq {q : ℍ} {t : ℝ} (h : i * q = -(q * i))
    (h₁ : projJ q = cos t) (h₂ : projK q = sin t) : q = spin t * j := by
  rw [flip_form h,h₁,h₂]
  ext <;> simp [spin,i,j]

lemma flip_turn {n m u v : E3} {q r : ℍ} {t : ℝ}
    (hq : Lift n m q) (hr : Lift u v r) (he : revQ q * r = spin t * j) :
    v = turn n m (2*t) := by
  rw [revQ_unit hq.unit] at he
  have hh : r = q * spin t * j := by rw [mul_assoc,← he,mul_inv_cancel_left₀ hq.nonzero]
  have ht : act r j = v := congrArg Prod.snd hr.recover
  unfold turn
  rw [← ht,← hq.turn_second t,orient_act (by rw [norm_mul,hq.unit,norm_spin,one_mul]),hh]
  rw [act,act,mul_inv_rev,mul_assoc _ j (j⁻¹ * _),mul_inv_cancel_left₀ (norm_ne_zero_iff.mp
    ((pure_norm jj).trans_ne one_ne_zero))]

variable {n m : ℝ → E3} {q : ℝ → ℍ} {k : ℤ}

lemma flip_phase (hn : ∀ t : ℝ, n (t+1/2) = -n t)
    (hQ : ContDiff ℝ 1 q) (hl : ∀ t, Lift (n t) (m t) (q t))
    (hp : ∀ t, q (t+1) = (-1:ℝ)^k • q t) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 1 θ ∧
      (∀ t, m (t+1/2) = turn (n t) (m t) (2*θ t)) ∧
      ∃ l : ℤ, θ (1/2) - θ 0 = (l:ℝ) * π ∧ (-1:ℝ)^l = -(-1:ℝ)^k := by
  let p := fun t : ℝ => revQ (q t) * q (t+1/2)
  have hs : ContDiff ℝ 1 p := by unfold p; fun_prop
  have ha (t) : i * p t = -(p t * i) :=
    anti_product (hl t) (by rw [← hn]; exact (hl _).axis)
  have hu (t) : ‖p t‖ = 1 := by
    unfold p
    rw [revQ_unit (hl t).unit,norm_mul,norm_inv,(hl _).unit,(hl _).unit,inv_one,one_mul]
  obtain ⟨θ,hθ,hx,hy⟩ := angular_lift
    (projJ.contDiff.comp hs) (projK.contDiff.comp hs) (fun t => flip_length (ha t) (hu t))
  refine ⟨θ,hθ,fun t => flip_turn (hl t) (hl _) (flip_eq (ha t) (hx t) (hy t)),?_⟩

  have he : p (1/2) = (-(-1:ℝ)^k) • p 0 := by
    rw [neg_smul,← smul_neg,← flip_reverse (ha 0) (hu 0)]
    unfold p
    rw [zero_add,show (1/2+1/2:ℝ) = 0+1 by norm_num,hp,
      revQ_unit (hl _).unit,revQ_unit (hl _).unit,mul_inv_rev,inv_inv,mul_smul_comm]
  apply endpoint_increment
  · rw [← hx,← hx]
    simp only [Function.comp_apply,he,map_smul,smul_eq_mul]
  · rw [← hy,← hy]
    simp only [Function.comp_apply,he,map_smul,smul_eq_mul]

lemma translated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Differentiable ℝ f) (s t : ℝ) :
    fderiv ℝ (fun u => f (u + t)) s = fderiv ℝ f (s+t) := by
  change fderiv ℝ (f ∘ fun u : ℝ => u + t) s = _
  rw [fderiv_comp s (hf _) (show DifferentiableAt ℝ (fun u => u + t) s by fun_prop)]
  simp

lemma alpha_flip {θ : ℝ → ℝ} (hn : Differentiable ℝ n) (hm : Differentiable ℝ m)
    (hθ : Differentiable ℝ θ)
    (he : ∀ t : ℝ, n (t+1/2) = -n t)
    (hu : ∀ t : ℝ, m (t+1/2) = turn (n t) (m t) (2*θ t))
    (hp : ∀ t, Pair (n t) (m t)) (t : ℝ) :
    alpha n m t 1 + alpha n m (t+1/2) 1 = -2 * deriv θ t := by

  have ha := alpha_turn (θ := fun y => 2*θ y) ((hθ t).const_mul 2)
    (hn t) (hm t) (Eventually.of_forall hp) (1:ℝ)
  have hx (u v : E3) : cross (-u) v = -cross u v := by simp [cross_eq]
  rw [← funext hu,fderiv_const_mul (hθ t) 2] at ha
  unfold alpha at ha ⊢
  rw [translated hm] at ha
  rw [he,hx,inner_neg_left]
  simp only [smul_apply,smul_eq_mul] at ha
  change _ = -2 * (fderiv ℝ θ t 1)
  linarith

theorem antipodal_period (hn : ContDiff ℝ 1 n) (hm : ContDiff ℝ 1 m)
    (he : ∀ t : ℝ, n (t+1/2) = -n t) (hQ : Continuous q)
    (hl : ∀ t, Lift (n t) (m t) (q t))
    (hp : ∀ t, q (t+1) = (-1:ℝ)^k • q t) :
    ∃ l : ℤ, (∫ s in (0:ℝ)..1, alpha n m s 1) = -2 * π * l ∧
      (-1:ℝ)^l = -(-1:ℝ)^k := by
  have hs : ContDiff ℝ 1 q := contDiff_iff_contDiffAt.mpr fun x =>
    smooth_lift hQ.continuousAt hn.contDiffAt hm.contDiffAt
      (Eventually.of_forall hl) (Eventually.of_forall fun _ => (hl _).pair) (by simp)
  obtain ⟨θ,hθ,hu,l,hl',hs'⟩ := flip_phase he hs hl hp
  refine ⟨l,?_,hs'⟩
  let f := fun s : ℝ => alpha n m s 1
  have hf : Continuous f := by
    have hc := hm.continuous_fderiv one_ne_zero
    have h₁ := hn.continuous
    have h₂ := hm.continuous
    unfold f alpha
    simp_rw [cross_eq]
    fun_prop

  have ht : (∫ s in (0:ℝ)..1/2, f s + f (s+1/2)) = -2 * π * l := by
    have h : (fun s => f s + f (s+1/2)) = fun s => -2 * deriv θ s :=
      funext (alpha_flip (hn.differentiable one_ne_zero) (hm.differentiable one_ne_zero)
        (hθ.differentiable one_ne_zero) he hu (fun _ => (hl _).pair))
    rw [h,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun _ _ => hθ.differentiable one_ne_zero _)
        ((hθ.continuous_deriv le_rfl).intervalIntegrable _ _),hl']
    ring
  have hg : Continuous (fun s => f (s+1/2)) := by fun_prop
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right f,zero_add,
    show (1/2+1/2:ℝ) = 1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)] at ht
  exact ht

end Spin

end StationaryEnds.RiemannianAppendix.Cut
