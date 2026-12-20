module

public import StationaryEnds.Completion.OutgoingProfiles

/-!
# Decay under straightening and the geodesic identity

The displacement has order −1/2. Its first derivative and the deviation
of the pulled-back metric from the Euclidean metric both have order −3/2.
We also derive the radial Koszul identity from the geodesic equation.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

section Perturbations

variable {X Y Z W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {S : Scale X} {n : ℕ} {p : ℝ} {f : X → Y} {g : X → Z} {u : Y} {v : Z}

theorem Estimate.of_difference (hf : Estimate S n p (fun x => f x - u)) (hp : p ≤ 0) :
    Estimate S n 0 f := by
  apply ((hf.weaken hp).add (Estimate.const S n u)).congr
  exact Eventually.of_forall fun _ => sub_add_cancel _ _

theorem Estimate.delta_map (hf : Estimate S n p (fun x => f x - u)) (L : Y →L[ℝ] Z) :
    Estimate S n p (fun x => L (f x) - L u) := by
  apply (hf.map L).congr
  exact Eventually.of_forall fun _ => map_sub L _ _

theorem Estimate.delta_bilinear (hf : Estimate S n p (fun x => f x - u))
    (hg : Estimate S n p (fun x => g x - v)) (hp : p ≤ 0)
    (L : Y →L[ℝ] Z →L[ℝ] W) :
    Estimate S n p (fun x => L (f x) (g x) - L u v) := by
  have ha := hf.bilinear (hg.of_difference hp) L
  rw [add_zero] at ha
  apply (ha.add (hg.map (L u))).congr
  exact Eventually.of_forall fun x => by simp only [map_sub, sub_apply]; abel

theorem Estimate.delta_comp {a : X → Z →L[ℝ] W} {b : X → Y →L[ℝ] Z}
    {a₀ : Z →L[ℝ] W} {b₀ : Y →L[ℝ] Z}
    (ha : Estimate S n p (fun x => a x - a₀)) (hb : Estimate S n p (fun x => b x - b₀))
    (hp : p ≤ 0) :
    Estimate S n p (fun x => a x ∘L b x - a₀ ∘L b₀) :=
  ha.delta_bilinear hb hp (ContinuousLinearMap.compL ℝ Y Z W)

theorem Estimate.delta_flip {a : X → Y →L[ℝ] Z →L[ℝ] W} {a₀ : Y →L[ℝ] Z →L[ℝ] W}
    (ha : Estimate S n p (fun x => a x - a₀)) :
    Estimate S n p (fun x => (a x).flip - a₀.flip) :=
  ha.delta_map (ContinuousLinearMap.flipₗᵢ ℝ Y Z W).toContinuousLinearEquiv.toContinuousLinearMap

end Perturbations

/-- Metric coefficients as a Euclidean bilinear form. -/
abbrev SpatialForm := E3 →L[ℝ] E3 →L[ℝ] ℝ

noncomputable def flatForm : SpatialForm := innerSL ℝ

noncomputable def pullForm (γ : E3 → SpatialForm) (Y : E3 → E3) (x : E3) : SpatialForm :=
  (((γ (Y x) ∘L fderiv ℝ Y x).flip) ∘L fderiv ℝ Y x).flip

theorem pullForm_apply (γ : E3 → SpatialForm) (Y : E3 → E3) (x v u : E3) :
    pullForm γ Y x v u = γ (Y x) (fderiv ℝ Y x v) (fderiv ℝ Y x u) := rfl

variable {γ : E3 → SpatialForm} {Γ : E3 → Acceleration} {Y w : E3 → E3} {n : ℕ}

namespace Straightens

variable (h : Straightens (n + 1) Γ w)

include h

theorem estimate_change : Estimate cartesian (n + 1) 1 (displaced w) :=
  (Estimate.cartesian_id _).add (h.decay.weaken (by norm_num))

theorem jacobian :
    Estimate cartesian n (-(3 / 2)) (fun x => fderiv ℝ (displaced w) x - 1) := by
  have hd := h.decay.derivative
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num] at hd
  apply hd.congr
  filter_upwards [h.decay.smooth] with x hx
  have he := ((hasFDerivAt_id x).add (hx.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [show fderiv ℝ (displaced w) x = 1 + fderiv ℝ w x from he, add_sub_cancel_left]

theorem grows : ∀ᶠ x in infinity, ‖x‖ / 2 ≤ ‖displaced w x‖ := by
  filter_upwards [ADM.eventually_gt 2,
    (h.decay.tendsToZero (by norm_num)).eventually (ball_mem_nhds _ zero_lt_one)] with x hx hw
  have hw' : ‖w x‖ < 1 := by simpa [mem_ball] using hw
  have hn := norm_sub_norm_le x (-w x)
  rw [norm_neg, sub_neg_eq_add] at hn
  unfold displaced
  linarith

theorem sends : Tendsto (displaced w) infinity infinity := by
  rw [infinity, tendsto_comap_iff, Filter.tendsto_atTop]
  intro R
  filter_upwards [ADM.eventually_gt (2 * R), h.grows] with x hx hg
  exact le_trans (by linarith : R ≤ ‖x‖ / 2) hg

theorem compose {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : E3 → Z} {p : ℝ} {m : ℕ} (hm : m ≤ n + 1) (hp : p ≤ 0)
    (ha : Estimate cartesian m p a) :
    Estimate cartesian m p (fun x => a (displaced w x)) :=
  ha.comp (h.estimate_change.of_le hm) hp h.sends h.grows

theorem metric (hg : Estimate cartesian n (-(3 / 2)) (fun x => γ x - flatForm)) :
    Estimate cartesian n (-(3 / 2)) (fun x => pullForm γ (displaced w) x - flatForm) := by
  have ht := h.compose (p := -(3 / 2)) (Nat.le_succ n) (by norm_num) hg
  have h₁ := ht.delta_comp h.jacobian (by norm_num)
  have h₂ := (h₁.delta_flip.delta_comp h.jacobian (by norm_num)).delta_flip
  exact h₂

end Straightens

/-- Hessian along an outgoing ray. -/
theorem GeodesicChange.radial_acceleration (hg : GeodesicChange Γ Y)
    (hs : ∀ᶠ x in infinity, ContDiffAt ℝ 2 Y x) :
    ∀ᶠ x in infinity, fderiv ℝ (fderiv ℝ Y) x x x =
      -Γ (Y x) (fderiv ℝ Y x x) (fderiv ℝ Y x x) := by
  obtain ⟨r, _, hr⟩ := ADM.eventually_iff.mp hg
  filter_upwards [hs, ADM.eventually_gt (2 * r)] with x hx hrx
  let u := (2 : ℝ)⁻¹ • x
  have hu : r < ‖u‖ := by
    rw [show u = _ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hux : (2 : ℝ) • u = x := smul_inv_smul₀ two_ne_zero x
  have ha := hr u hu 2 (by norm_num)
  have hv : HasDerivAt (fun s : ℝ => s • u) u 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).smul_const u
  have hd : DifferentiableAt ℝ (fderiv ℝ Y) ((2 : ℝ) • u) := by
    rw [hux]
    exact (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb := (hd.hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ Y) 2 hv).clm_apply
    (hasDerivAt_const (2 : ℝ) u)
  have he := hb.unique ha
  simp only [Function.comp_apply, hux, map_zero, add_zero] at he
  have h₁ : fderiv ℝ (fderiv ℝ Y) x ((2 : ℝ) • u) ((2 : ℝ) • u) =
      -Γ (Y x) (fderiv ℝ Y x ((2 : ℝ) • u)) (fderiv ℝ Y x ((2 : ℝ) • u)) := by
    simp only [map_smul, _root_.smul_apply, he, smul_neg]
  rwa [hux] at h₁

theorem pullForm_derivative {x : E3} (hy : ContDiffAt ℝ 2 Y x)
    (hg : DifferentiableAt ℝ γ (Y x)) (hp : DifferentiableAt ℝ (pullForm γ Y) x)
    (w u v : E3) :
    fderiv ℝ (pullForm γ Y) x w u v =
      fderiv ℝ γ (Y x) (fderiv ℝ Y x w) (fderiv ℝ Y x u) (fderiv ℝ Y x v) +
      γ (Y x) (fderiv ℝ (fderiv ℝ Y) x w u) (fderiv ℝ Y x v) +
      γ (Y x) (fderiv ℝ Y x u) (fderiv ℝ (fderiv ℝ Y) x w v) := by
  have hd := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := ((hg.hasFDerivAt.comp x (hy.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x))).clm_apply
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x))
  have h₂ := (hp.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v x)
  have he := DFunLike.congr_fun (h₂.unique h₁) w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, Function.comp_apply, zero_add] at he
  rw [he]
  ring

/-- Local version of the Koszul identity on a tail. -/
def TailConnection (γ : E3 → SpatialForm) (Γ : E3 → Acceleration) : Prop :=
  ∀ᶠ x in infinity, DifferentiableAt ℝ γ x ∧ (∀ u v, γ x u v = γ x v u) ∧
    ∀ u v z, 2 * γ x (Γ x u v) z =
      fderiv ℝ γ x u v z + fderiv ℝ γ x v u z - fderiv ℝ γ x z u v

/-- The radial component of the connection vanishes after straightening. -/
def RadialKoszul (g : E3 → SpatialForm) : Prop :=
  ∀ᶠ x in infinity, DifferentiableAt ℝ g x ∧ (∀ u v, g x u v = g x v u) ∧
    ∀ v, 2 * fderiv ℝ g x x x v = fderiv ℝ g x v x x

theorem Straightens.radial_koszul (h : Straightens (n + 2) Γ w)
    (hg : Estimate cartesian (n + 1) (-(3 / 2)) (fun x => γ x - flatForm))
    (hc : TailConnection γ Γ) :
    RadialKoszul (pullForm γ (displaced w)) := by
  let Y := displaced w
  have hs : ∀ᶠ x in infinity, ContDiffAt ℝ 2 Y x :=
    by simpa [Y, cartesian] using (h.estimate_change.of_le (show 2 ≤ n + 2 by omega)).smooth
  have hp := ((h.metric hg).of_difference (by norm_num)).smooth
  filter_upwards [hs, hp, h.sends.eventually hc, h.geodesic.radial_acceleration hs]
    with x hy hpx hx ha
  have hd := hpx.differentiableAt (by simp)
  refine ⟨hd, fun u v => hx.2.1 _ _, fun v => ?_⟩
  have hsnd := hy.isSymmSndFDerivAt (by simp)
  have h₁ := pullForm_derivative hy hx.1 hd x x v
  have h₂ := pullForm_derivative hy hx.1 hd v x x
  change fderiv ℝ (fderiv ℝ Y) x x x =
      -Γ (Y x) (fderiv ℝ Y x x) (fderiv ℝ Y x x) at ha
  have hsym : ∀ u v, γ (Y x) u v = γ (Y x) v u := hx.2.1
  rw [ha, map_neg, neg_apply] at h₁
  rw [hsnd.eq v x, hsym (fderiv ℝ (fderiv ℝ Y) x x v)] at h₂
  have hk : 2 * γ (Y x) (Γ (Y x) (fderiv ℝ Y x x) (fderiv ℝ Y x x)) (fderiv ℝ Y x v) =
      fderiv ℝ γ (Y x) (fderiv ℝ Y x x) (fderiv ℝ Y x x) (fderiv ℝ Y x v) +
      fderiv ℝ γ (Y x) (fderiv ℝ Y x x) (fderiv ℝ Y x x) (fderiv ℝ Y x v) -
      fderiv ℝ γ (Y x) (fderiv ℝ Y x v) (fderiv ℝ Y x x) (fderiv ℝ Y x x) :=
    hx.2.2 _ _ _
  change 2 * fderiv ℝ (pullForm γ Y) x x x v = fderiv ℝ (pullForm γ Y) x v x x
  linarith only [h₁, h₂, hk]

end StationaryEnds.Completion
