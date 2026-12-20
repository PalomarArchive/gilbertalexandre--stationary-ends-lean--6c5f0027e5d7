module

public import StationaryEnds.RiemannianAppendix.PhaseAmbient
public import StationaryEnds.RiemannianAppendix.CutSegments
public import StationaryEnds.RiemannianAppendix.RadialDifferential

/-!
# Differential lower bounds from physical Lipschitz lifts

A minimizing vector in the ambient exponential compares an arbitrary
differentiable scalar with its tangent linearization. This controls
the derivative of its circle-valued pullback through a Lipschitz lift.
For a boundary lift first subtract the normal component.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.PhasePatch

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
variable {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} (C : MetricConnection g)
variable {x : E3} {u : E3 → ℝ} {ε : ℝ}

theorem local_gradient (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hu : DifferentiableAt ℝ u x) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |u y - u x| ≤ (√(C.gradientSq u x) + ε) * dist (Φ y) (Φ x) := by
  obtain ⟨A⟩ := Exponential.nonempty h C (Φ x)
  have he : A.F 0 = x := Φ.injective A.base
  have hd : DifferentiableAt ℝ u (A.F 0) := he.symm ▸ hu
  have hs := A.smooth.differentiable (by simp) 0
  have ht := (hd.comp (0:E3) hs).hasFDerivAt.isLittleO.bound hε
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [Φ.continuous.continuousAt (ball_mem_nhds _ hr)] with y hy
  obtain ⟨v,hv',hn⟩ := A.reach (A.reaches h ha) (Φ y)
  have hh := hv (show v ∈ ball (0:E3) r by rw [mem_ball,dist_zero_right,← hn]; exact hy)
  change ‖(u ∘ A.F) v - (u ∘ A.F) 0 - fderiv ℝ (u ∘ A.F) 0 (v - 0)‖ ≤ ε * ‖v - 0‖ at hh
  rw [sub_zero,fderiv_comp _ hd hs,ContinuousLinearMap.comp_apply,
    Function.comp_apply,Function.comp_apply,he,Φ.injective hv',Real.norm_eq_abs] at hh
  have ho : g x (fderiv ℝ A.F 0 v) (fderiv ℝ A.F 0 v) = ‖v‖^2 := by
    simpa only [Exponential.ray,Exponential.vel,zero_smul,he] using A.speed v 0
  have hc := Real.sqrt_le_sqrt (C.cauchy x (C.gradient u x) (fderiv ℝ A.F 0 v))
  rw [C.gradient_pair,ho,Real.sqrt_sq_eq_abs,Real.sqrt_mul (C.nonneg _ _),
    Real.sqrt_sq (norm_nonneg _)] at hc
  rw [hn,gradientSq,add_mul]
  linarith [abs_sub_abs_le_abs_sub (u y - u x) (fderiv ℝ u x (fderiv ℝ A.F 0 v))]


variable {v : E3 → ℝ} {p : E3} {φ : E3 → E3} {B : ℝ}

theorem pull_gradient (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hu : DifferentiableAt ℝ u (φ p)) (hv : DifferentiableAt ℝ v p)
    (he : ∀ᶠ q in 𝓝 p, (v q : Circle) = (u (φ q) : Circle))
    (hc : ContinuousAt φ p) (hB : 0 < B)
    (hl : ∀ᶠ q in 𝓝 p, dist (Φ (φ q)) (Φ (φ p)) ≤ B * dist q p) :
    ‖fderiv ℝ v p‖ ≤ √(C.gradientSq u (φ p)) * B := by
  refine le_of_forall_pos_le_add fun ε hε => hv.hasFDerivAt.le_of_lip' (by positivity) ?_
  have hh : ∀ᶠ q in 𝓝 p, |v q - v p| < |(1:ℝ)|/2 :=
    (hv.continuousAt.sub continuousAt_const).abs (gt_mem_nhds (by simp))
  filter_upwards [hh,he,hl,hc.eventually (local_gradient C h ha hu
    (by positivity : 0 < ε/B))] with q hq hq' hl' hs
  have hv' : dist (v q : Circle) (v p : Circle) = ‖v q - v p‖ := by
    rw [dist_eq_norm,← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hq.le,Real.norm_eq_abs]
  rw [← hv',hq',he.self_of_nhds,← dist_eq_norm]
  refine (Sard.circle_dist _ _).trans ?_
  rw [Real.dist_eq]
  refine hs.trans ((mul_le_mul_of_nonneg_left hl' (by positivity)).trans_eq ?_)
  field_simp


theorem unit_direction (hq : 0 < √(C.gradientSq u x)) :
    ∃ w, g x w w = 1 ∧ fderiv ℝ u x w = √(C.gradientSq u x) ∧
      ∀ l : E3 →L[ℝ] ℝ, l (C.gradient u x) = 0 → l w = 0 := by
  let q := √(C.gradientSq u x)
  refine ⟨q⁻¹ • C.gradient u x,?_,?_,?_⟩
  · rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← gradientSq,
      ← Real.sq_sqrt (C.gradientSq_nonneg u x)]
    change q⁻¹ * (q⁻¹ * q^2) = 1
    have : 0 < q := hq
    field_simp
  · conv_lhs => rw [map_smul,smul_eq_mul,C.gradientPair_self,
                    ← Real.sq_sqrt (C.gradientSq_nonneg u x)]
    change q⁻¹ * q^2 = q
    have : 0 < q := hq
    field_simp
  intro l hl
  rw [map_smul,hl,smul_zero]


theorem unit_of_pull (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hu : DifferentiableAt ℝ u (φ p)) (hv : DifferentiableAt ℝ v p)
    (he : ∀ᶠ q in 𝓝 p, (v q : Circle) = (u (φ q) : Circle))
    (hc : ContinuousAt φ p) {R W D : ℝ} (hR : 0 < R) (hW : 0 < W) (hD : 0 < D)
    (hl : ∀ᶠ q in 𝓝 p, dist (Φ (φ q)) (Φ (φ p)) ≤ R * D * dist q p)
    (hw : W ≤ ‖fderiv ℝ v p‖) :
    ∃ z, g (φ p) z z = 1 ∧ W / D ≤ R * |fderiv ℝ u (φ p) z| ∧
      ∀ l : E3 →L[ℝ] ℝ, l (C.gradient u (φ p)) = 0 → l z = 0 := by
  have hh := hw.trans (pull_gradient C h ha hu hv he hc (mul_pos hR hD) hl)
  have hq := pos_of_mul_pos_left (hW.trans_le hh) (mul_pos hR hD).le
  obtain ⟨z,hz,hd,ht⟩ := unit_direction C hq
  refine ⟨z,hz,?_,ht⟩
  rw [hd,abs_of_pos hq,div_le_iff₀ hD]
  exact hh.trans_eq (by ring)


include C in
theorem tangent_of_pull (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hu : DifferentiableAt ℝ u (φ p)) (hv : DifferentiableAt ℝ v p)
    (he : ∀ᶠ q in 𝓝 p, (v q : Circle) = (u (φ q) : Circle))
    (hc : ContinuousAt φ p) {R W D : ℝ} (hR : 0 < R) (hW : 0 < W) (hD : 0 < D)
    (hl : ∀ᶠ q in 𝓝 p, dist (Φ (φ q)) (Φ (φ p)) ≤ R * D * dist q p)
    (hw : W ≤ ‖fderiv ℝ v p‖)
    {l : E3 → ℝ} (hd : DifferentiableAt ℝ l (φ p)) (hn : fderiv ℝ l (φ p) ≠ 0)
    (hz : ∀ᶠ q in 𝓝 p, l (φ q) = 0) :
    ∃ z, g (φ p) z z = 1 ∧ fderiv ℝ l (φ p) z = 0 ∧ W / D ≤ R * |fderiv ℝ u (φ p) z| := by
  have hp : 0 < C.gradientSq l (φ p) :=
    C.pos _ _ (fun h₀ => hn (by ext z; rw [← C.gradient_pair,h₀,map_zero]))
  let b := fderiv ℝ u (φ p) (C.normalized l (φ p))
  let a := fun y => u y - b • l y
  have hd' : DifferentiableAt ℝ a (φ p) := hu.sub (hd.const_smul b)
  have he' : ∀ᶠ q in 𝓝 p, (v q : Circle) = (a (φ q) : Circle) := by
    filter_upwards [he,hz] with q hq hq'
    rw [hq]
    simp [a,hq']
  have ha' (z : E3) : fderiv ℝ a (φ p) z = fderiv ℝ u (φ p) z - b * fderiv ℝ l (φ p) z := by
    unfold a
    erw [fderiv_fun_sub hu (hd.const_smul b),fderiv_const_smul hd b,
      sub_apply,smul_apply,smul_eq_mul]
  have ht : fderiv ℝ l (φ p) (C.gradient a (φ p)) = 0 := by
    have hb : fderiv ℝ a (φ p) (C.normalized l (φ p)) = 0 := by
      rw [ha',C.normalized_speed hp,mul_one]
      exact sub_self _
    rw [normalized,map_smul,smul_eq_mul] at hb
    rw [← C.gradient_pair,C.symm,C.gradient_pair]
    exact (mul_eq_zero.mp hb).resolve_left (inv_ne_zero hp.ne')
  obtain ⟨z,hg,hw',ht'⟩ := unit_of_pull C h ha hd' hv he' hc hR hW hD hl hw
  have hz' := ht' (fderiv ℝ l (φ p)) ht
  rw [ha',hz',mul_zero,sub_zero] at hw'
  exact ⟨z,hg,hz',hw'⟩

end Cut.PhasePatch

end StationaryEnds.RiemannianAppendix
