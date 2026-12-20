module

public import StationaryEnds.MomentRadius

/-!
# Uniqueness for the radial metric equation with fixed potentials

At degree `n+2` the right hand side of the radial metric equation only
depends on lower-order metric terms. The scalar Euler inversion raises
the vanishing order one step. The potentials need not solve any PDE.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Highest

open Set Filter Topology XSpace
open scoped ContDiff


open Theorem1 CoordinateHansen Unrestricted MomentRadius Matrix

variable {r ρ : ℝ} {g G : V → H} {u v a b : V → ℝ} {U : Pot2}


structure MetricData (g : V → H) (u v : V → ℝ) : Prop where
  analytic_g : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0
  analytic_u : AnalyticAt ℝ u 0
  analytic_v : AnalyticAt ℝ v 0
  order : ∀ i j, IsO (fun x => g x i j - (1:H) i j) 2
  radial : ∀ᶠ x in 𝓝 (0:V),
    eulerMat (eulerMat g) x - eulerMat g x = metricRHS u v (g x) (eulerMat g x) x

namespace MetricData

variable (h : MetricData g u v) (k : MetricData G a b)
variable {n : ℕ}

lemma at_zero (h : MetricData g u v) : g 0 = 1 := by
  ext i j
  have ha : AnalyticAt ℝ (fun x => g x i j - (1:H) i j) 0 :=
    (h.analytic_g i j).sub analyticAt_const
  have hz := (isO_iff_jets ha).mp (h.order i j) 0 (by norm_num)
  have he := congrArg (fun z => z (fun _ => (0:V))) hz
  simpa [iteratedFDeriv_zero_apply,sub_eq_zero] using he

lemma pd_small (h : MetricData g u v) (i j l : Fin 3) :
    IsO (pd l (fun x => g x i j)) 1 := by
  have ha : AnalyticAt ℝ (fun x => g x i j - (1:H) i j) 0 :=
    (h.analytic_g i j).sub analyticAt_const
  exact (isO_pd ha (h.order i j) l).congr (Eventually.of_forall fun x => by
    rw [pd,fderiv_sub_const]; rfl)

lemma continuous (h : MetricData g u v) : ContinuousAt g 0 :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (h.analytic_g i j).continuousAt

lemma inv_cont (h : MetricData g u v) (i j : Fin 3) :
    ContinuousAt (fun x => (g x)⁻¹ i j) 0 := by
  have h₀ : ContinuousAt Ring.inverse (g 0).det := by
    rw [h.at_zero,det_one]
    exact NormedRing.inverse_continuousAt (1 : ℝˣ)
  have hi := (continuousAt_matrix_inv (g 0) h₀).comp h.continuous
  exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hi)

lemma invertible (h : MetricData g u v) :
    ∀ᶠ x in 𝓝 (0:V), (g x)⁻¹ * g x = 1 ∧ g x * (g x)⁻¹ = 1 := by
  have hd : ContinuousAt (fun x => (g x).det) 0 := continuous_id.matrix_det.continuousAt.comp h.continuous
  filter_upwards [hd.eventually_ne (show (g 0).det ≠ 0 by rw [h.at_zero,det_one]; norm_num)]
    with x hx
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hx
  exact ⟨nonsing_inv_mul _ hu,mul_nonsing_inv _ hu⟩

include h k

lemma inverse_pair (hδ : ∀ i j, IsO (fun x => g x i j - G x i j) n) :
    MPairO (fun x => (g x)⁻¹) (fun x => (G x)⁻¹) 0 n := by
  intro i j
  refine ⟨isO_zero_of_continuousAt (h.inv_cont i j),isO_zero_of_continuousAt (k.inv_cont i j),?_⟩
  have hd : IsO (fun x => ∑ q, (∑ l, (g x)⁻¹ i l * (g x l q - G x l q)) * (G x)⁻¹ q j)
      (0+n+0) := IsO.sum _ fun q _ => (IsO.sum _ fun l _ =>
    (isO_zero_of_continuousAt (h.inv_cont i l)).mul (hδ l q)).mul
      (isO_zero_of_continuousAt (k.inv_cont q j))
  rw [zero_add,add_zero] at hd
  apply hd.neg.congr
  filter_upwards [h.invertible,k.invertible] with x hx hy
  have he : -((g x)⁻¹ * (g x - G x) * (G x)⁻¹) = (g x)⁻¹ - (G x)⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hx.1,Matrix.one_mul,Matrix.mul_assoc,hy.2,Matrix.mul_one,
      neg_sub]
  simpa only [Matrix.neg_apply,Matrix.sub_apply,Matrix.mul_apply] using
    congrArg (fun A : H => A i j) he

lemma velocity_pair (hδ : ∀ i j, IsO (fun x => g x i j - G x i j) (n+1)) :
    MPairO (eulerMat g) (eulerMat G) 2 (n+1) := by
  intro i j
  have hD (l : Fin 3) : PairO (pd l fun x => g x i j) (pd l fun x => G x i j) 1 n :=
    ⟨h.pd_small i j l,k.pd_small i j l,isO_pd_sub (h.analytic_g i j)
      (k.analytic_g i j) (hδ i j) l⟩
  have ht := PairO.sum Finset.univ fun l _ =>
    (PairO.coord l (n+1)).mul (hD l) (e := n+1) (by omega) (by omega)
  exact ht.congr_fun (fun x => by simp [eulerMat_apply,pd]) (fun x => by simp [eulerMat_apply,pd])

def source (u v : V → ℝ) (g : V → H) (x : V) := metricRHS u v (g x) (eulerMat g x) x

lemma source_pair (hδ : ∀ i j, IsO (fun x => g x i j - G x i j) (n+2))
    (hu : u =ᶠ[𝓝 0] a) (hv : v =ᶠ[𝓝 0] b) :
    MPairO (source u v g) (source a b G) 0 (n+3) := by
  have du : IsO (fun x => u x-a x) (n+2) :=
    (isO_zero _).congr (hu.mono fun _ hx => (sub_eq_zero.mpr hx).symm)
  have dv : IsO (fun x => v x-b x) (n+2) :=
    (isO_zero _).congr (hv.mono fun _ hx => (sub_eq_zero.mpr hx).symm)
  have hp := pair_piF h.analytic_u h.analytic_v k.analytic_u k.analytic_v du dv
  have hH := pair_HF h.analytic_u h.analytic_v k.analytic_u k.analytic_v du dv
  have hG : MPairO g G 0 (n+2) := fun i j =>
    pair_of_analytic (h.analytic_g i j) (k.analytic_g i j) (hδ i j)
  have hi := h.inverse_pair k hδ
  have hW := h.velocity_pair k hδ
  have hK := pair_radialKF hG hi hH
  have h₁ := (MPairO.smul hp (pair_sg_xx hG) (e := n+3) (by omega) (by omega)).mono
    (e := 0) (by omega) le_rfl
  have h₂ := ((MPairO.smul (PairO.sqR (n+3)) hK (e := n+3)
    (by omega) (by omega)).const_smul 2).mono (e := 0) (by omega) le_rfl
  have h₃ := MPairO.mul hW hi (e := n+2) (by omega) (by omega)
  have h₄ := (MPairO.mul h₃ hW (e := n+3) (by omega) (by omega)).const_smul (1/2)
  exact (((h₁.add h₂).const_smul (-2)).add (h₄.mono (e := 0)
    (by omega) le_rfl)).congr_fun (fun _ => rfl) (fun _ => rfl)

lemma improve (hδ : ∀ i j, IsO (fun x => g x i j - G x i j) (n+2))
    (hu : u =ᶠ[𝓝 0] a) (hv : v =ᶠ[𝓝 0] b) (i j : Fin 3) :
    IsO (fun x => g x i j - G x i j) (n+3) := by
  have hr := (h.source_pair k hδ hu hv i j).diff
  have hg := h.analytic_g i j
  have hG := k.analytic_g i j
  have he := eulerF_sub_eventually hg hG
  have he' := (eulerF_congr he).trans
    (eulerF_sub_eventually (analyticAt_eulerF hg) (analyticAt_eulerF hG))
  refine isO_succ_of_euler (f := fun x => g x i j - G x i j) (hg.sub hG) (by omega)
    (hδ i j) (hr.congr ?_)
  filter_upwards [h.radial,k.radial,he,he'] with x hx hy he₁ he₂
  rw [he₂,he₁,source,source,← hx,← hy,Matrix.sub_apply,Matrix.sub_apply,
    eulerMat_eulerMat_apply,eulerMat_eulerMat_apply]
  ring

theorem unique (hu : u =ᶠ[𝓝 0] a) (hv : v =ᶠ[𝓝 0] b) : g =ᶠ[𝓝 0] G := by
  have hδ (n : ℕ) : ∀ i j, IsO (fun x => g x i j - G x i j) (n+2) := by
    induction n with
    | zero =>
      intro i j
      apply ((h.order i j).sub (k.order i j)).congr
      exact Eventually.of_forall fun _ => by ring
    | succ n ih => exact h.improve k ih hu hv
  have hm (i j : Fin 3) : ∀ᶠ x in 𝓝 (0:V), g x i j = G x i j := by
    have hh := eventuallyEq_zero_of_isO_all ((h.analytic_g i j).sub (k.analytic_g i j))
      (fun n => (hδ n i j).mono (by omega))
    exact hh.mono fun _ hx => sub_eq_zero.mp hx
  exact (eventually_all.mpr fun i => eventually_all.mpr (hm i)).mono
    fun _ hx => Matrix.ext hx

end MetricData
end StationaryEnds.Highest
