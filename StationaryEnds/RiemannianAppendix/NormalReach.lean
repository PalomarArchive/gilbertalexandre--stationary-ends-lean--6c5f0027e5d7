module

public import StationaryEnds.RiemannianAppendix.RadialDifferential
public import StationaryEnds.RiemannianAppendix.IntrinsicDistance

/-!
# The geodesic exponential realizes all sufficiently short distances

The inverse function theorem supplies a lift. Almost minimizing curves
stay in its domain by the distance upper bound on each subarc. Integrating
the Gauss bound on the lift proves the reverse distance inequality.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} {C : MetricConnection g}

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X}
namespace Exponential
variable (A : C.Exponential Φ x)

theorem lifted_length {q u : ℝ → E3} (hq : IndexForm.Admissible 0 1 q u)
    {B : E3 → E3} (hb : B (q 0) = 0)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ B (q t) ∧
      (A.F ∘ B) =ᶠ[𝓝 (q t)] id) :
    ‖B (q 1)‖ ≤ ∫ t in (0:ℝ)..1, √(g (q t) (u t) (u t)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := B ∘ q
  let v (t : ℝ) := fderiv ℝ B (q t) (u t)
  let r (t : ℝ) := √(‖b t‖^2 + ε^2)
  let w (t : ℝ) := 2 * ⟪b t,v t⟫ / (2 * r t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt b (v t) t :=
    (hi t ht).1.hasFDerivAt.comp_hasDerivAt t (hq.1 t ht)
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt r (w t) t :=
    ((hd t ht).norm_sq.add_const (ε ^ 2)).sqrt (by dsimp; positivity)
  have hw (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      w t ≤ √(g (q t) (u t) (u t)) := by
    obtain ⟨hc,he⟩ := hi t (Ioo_subset_Icc_self ht)
    have hm : A.F (b t) = q t := he.self_of_nhds
    have he' : fderiv ℝ A.F (b t) (v t) = u t := by
      have hh := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (A.smooth.differentiable (by simp) _) hc, fderiv_id] at hh
      exact DFunLike.congr_fun hh (u t)
    have h := A.derivative_bound (b t) (v t) hε
    rw [hm,he'] at h
    exact h
  have hint := (Physical.speed_cont C.smooth.continuous hq).integrableOn_Icc (μ := volume)
  have hi' := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := r) (g' := w) zero_le_one
    (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hr t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) hint hw
  have h₀ : r 0 = ε := by simp [r,b,hb,Real.sqrt_sq hε.le]
  have h₁ : ‖B (q 1)‖ ≤ r 1 :=
    (Real.sqrt_sq (norm_nonneg (b 1))).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  rw [h₀] at hi'
  exact h₁.trans (sub_le_iff_le_add.mp hi')

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
  (ha : LengthApprox Φ g)

include h ha in
theorem local_reach :
    ∃ R > (0 : ℝ), ∀ y : X, dist y x < R → ∃ v, Φ (A.F v) = y ∧ dist y x = ‖v‖ := by
  obtain ⟨B,hb,hi⟩ := A.normal_near
  have hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ B (Φ.symm y) ∧
      A.F ∘ B =ᶠ[𝓝 (Φ.symm y)] id := by
    have he : Φ.symm x = A.F 0 := Φ.symm_apply_eq.mpr A.base.symm
    rw [← he] at hi
    exact Φ.symm.continuous.continuousAt.eventually hi
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨R,hR,?_⟩
  intro y hy
  let v := B (Φ.symm y)
  have hev : A.F v = Φ.symm y := (hr hy).2.self_of_nhds
  have hend : Φ (A.F v) = y := by rw [hev,Φ.apply_symm_apply]
  refine ⟨v,hend, le_antisymm ?_ ?_⟩
  · simpa only [hend,zero_smul,A.base,sub_zero,one_mul] using A.length h v 0 zero_le_one
  rw [dist_comm]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd := lt_min (show dist x y < R from (dist_comm _ _).trans_lt hy)
    (lt_add_of_pos_right (dist x y) hε)
  obtain ⟨q,u,hq,hx,hy',hl⟩ := ha x y _ hd
  have h₀ : q 0 = A.F 0 := Φ.injective (hx.trans A.base.symm)
  have h₁ : B (q 1) = v := by simp [v,← hy']
  rw [← h₁]
  apply le_trans _ (hl.le.trans (min_le_right _ _))
  refine A.lifted_length hq (by rw [h₀,hb]) ?_
  intro t ht
  have hlt := ((split_length h hq ht).trans_lt hl).trans_le (min_le_left _ _)
  have hx' : dist (Φ (q t)) x < R := by
    rw [← hx]
    exact lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) hlt
  simpa only [Φ.symm_apply_apply] using hr hx'

end Exponential

end MetricConnection
end StationaryEnds.RiemannianAppendix
