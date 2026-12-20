module

public import StationaryEnds.Completion.FiniteVacuum
public import StationaryEnds.Completion.FlatGeometry

/-!
# Uniqueness of the normalized exterior twist

The shift curvature determines the gradient by a pointwise inverse
Hodge identity. Two vacuum twists differ by one constant on the
whole exterior, which vanishes under Hansen decay.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix

variable {Q : MetricField} {v w u : Scalar} {α : Coords → Coords} {x : R3} {n m : ℕ}

theorem VacuumAt.gradient_eq (h : VacuumAt Q v w α x) (h' : VacuumAt Q v u α x) :
    fderiv ℝ w x = fderiv ℝ u x := by
  let I := (Q x)⁻¹
  have hn : √((Q x).det) * (v x ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr h.positive.det_pos).ne'
      (inv_ne_zero (pow_ne_zero _ h.lapse.ne'))
  have he (i j : Fin 3) : (∑ k, ∑ l, levi i j k * I k l * pd l (inCoords w) (vec x)) =
      ∑ k, ∑ l, levi i j k * I k l * pd l (inCoords u) (vec x) :=
    mul_left_cancel₀ hn (neg_injective ((h.twist i j).symm.trans (h'.twist i j)))
  have hg : I *ᵥ grad (inCoords w) (vec x) = I *ᵥ grad (inCoords u) (vec x) := by
    ext k
    fin_cases k
    · simpa [levi_eq,Fin.sum_univ_three,Matrix.mulVec,dotProduct,grad] using he 1 2
    · simpa [levi_eq,Fin.sum_univ_three,Matrix.mulVec,dotProduct,grad] using he 2 0
    · simpa [levi_eq,Fin.sum_univ_three,Matrix.mulVec,dotProduct,grad] using he 0 1
  have hm : Q x * I = 1 := Matrix.mul_nonsing_inv _ h.positive.det_pos.ne'.isUnit
  have hh := congrArg (fun z => Q x *ᵥ z) hg
  simp only [mulVec_mulVec,hm,one_mulVec] at hh
  apply Components.linear_ext
  intro i
  have hd := congrFun hh i
  simp only [grad,pd_inCoords] at hd
  exact hd

theorem VacuumAt.twist_constant (h : ∀ᶠ y in infinity, VacuumAt Q v w α y)
    (h' : ∀ᶠ y in infinity, VacuumAt Q v u α y) :
    ∃ c : ℝ, ∀ᶠ y in infinity, w y - u y = c := by
  have hd : ∀ᶠ y in infinity, HasFDerivAt (fun x => w x - u x) (0 : R3 →L[ℝ] ℝ) y := by
    filter_upwards [h,h'] with y hy hz
    have hb := (hy.potential.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hz.potential.differentiableAt (by norm_num)).hasFDerivAt
    rw [hy.gradient_eq hz,sub_self] at hb
    exact hb
  obtain ⟨R,hR,he⟩ := ADM.eventually_iff.mp hd
  obtain ⟨c,hc⟩ := exists_limit_of_deriv_decay (norm_ev 0) (norm_ev 1) inner_single_e3_01
    (K:=0) 0 (by positivity : 0 < R+1)
    (fun x hx => (he x (by linarith)).differentiableAt) (fun x hx => by
      rw [(he x (by linarith)).fderiv]; simp)
  refine ⟨c,?_⟩
  filter_upwards [ADM.eventually_gt (2 * (R+1))] with y hy
  simpa [sub_eq_zero] using hc y hy.le

theorem VacuumExterior.twist_unique (h : VacuumExterior n Q v w α)
    (h' : VacuumExterior m Q v u α) : w =ᶠ[infinity] u := by
  obtain ⟨c,hc⟩ := VacuumAt.twist_constant h.vacuum h'.vacuum
  have ht : Tendsto (fun x => w x - u x) infinity (𝓝 (0:ℝ)) := by
    simpa using! (h.norm_twist.2.tendsToZero (by norm_num)).sub
      (h'.norm_twist.2.tendsToZero (by norm_num))
  let _ : infinity.NeBot := by rw [infinity_eq_cocompact]; infer_instance
  have he : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hc.mono fun _ hx => hx.symm)) ht
  exact hc.mono fun _ hx => sub_eq_zero.mp (hx.trans he)

end StationaryEnds.Completion.Coupled.Ernst
