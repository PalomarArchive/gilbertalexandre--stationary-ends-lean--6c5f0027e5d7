module

public import StationaryEnds.Completeness.AuxiliaryMetric

/-!
# Exponential maps on the auxiliary metric

Conserved kinetic energy and uniform coercivity yield Euclidean
phase-space bounds through time one. The smooth flow therefore
defines the exponential on the entire tangent space.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


lemma coercive_bounds (C : MetricConnection g) (hc : Coercive g) :
    Evolutions.LocalBounds C.spray 1 := by
  obtain ⟨M,hM,hv⟩ := hc
  intro p
  let A := closedBall p 1
  have ha : IsCompact A := isCompact_closedBall _ _
  obtain ⟨K,hK⟩ := ha.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨L,hL⟩ := ha.exists_bound_of_continuousOn C.continuous_normAt.continuousOn
  have hp : p ∈ A := mem_closedBall_self zero_le_one
  have h₀ : 0 ≤ K := (norm_nonneg _).trans (hK _ hp)
  have h₁ : 0 ≤ L := (norm_nonneg _).trans (hL _ hp)
  have h₂ := mul_nonneg hM h₁
  refine ⟨A,closedBall_mem_nhds _ one_pos,K + M*L + 1,
    fun v h => (hK _ h).trans_lt (by linarith),?_⟩
  intro v h t ht y hy hd
  have hg := C.geodesic_of_spray hd
  have hv' (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(y s).2‖ ≤ M*L := by
    have he : normAt g (y s) = normAt g v := by
      rw [← hy]
      exact congrArg Real.sqrt (hg.speed hs (left_mem_Icc.mpr ht.1))
    exact (hv _ _).trans (mul_le_mul_of_nonneg_left
      (he.trans_le ((le_abs_self _).trans (hL _ h))) hM)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hg.tangent s hs).hasDerivWithinAt) (fun s hs => hv' s (Ico_subset_Icc_self hs))
    t (right_mem_Icc.mpr ht.1)
  have hs : ‖(y t).1 - v.1‖ ≤ M * L := by
    rw [hy,sub_zero] at he
    exact he.trans (mul_le_of_le_one_right h₂ ht.2)
  have hv₁ := (norm_fst_le v).trans (hK v h)
  rw [Prod.norm_def]
  refine max_lt ?_ ((hv' _ (right_mem_Icc.mpr ht.1)).trans_lt (by linarith))
  linarith [norm_sub_norm_le (y t).1 v.1]

lemma coercive_endpoint (C : MetricConnection g) (hc : Coercive g) :
    Nonempty (Endpoint C) := by
  obtain ⟨Y,hy,hd,hs⟩ := Evolutions.smooth_solution_of_local_bounds zero_le_one
    C.spray_smooth (coercive_bounds C hc)
  refine ⟨⟨fun z => (Y z 1).1,(hs 1 (right_mem_Icc.mpr zero_le_one)).fst,?_⟩⟩
  intro x v
  exact ⟨_,_,C.geodesic_of_spray (hd (x,v)),congrArg Prod.fst (hy (x,v)),
    congrArg Prod.snd (hy (x,v)),rfl⟩

omit [MeasurableSpace X] in
theorem coercive_exponential (C : MetricConnection g) (hc : Coercive g)
    (Φ : E3 ≃ₜ X) (x : X) {B : Frame} (hB : OrthonormalAt (g (Φ.symm x)) B) :
    ∃ A : C.Exponential Φ x, fderiv ℝ A.F 0 = B := by
  obtain ⟨P⟩ := coercive_endpoint C hc
  have he := P.exp_zero (Φ.symm x) B
  have hd := P.derivative_exp (Φ.symm x) B
  exact ⟨⟨P.exp _ B, P.smooth_exp _ _, by rw [he,Φ.apply_symm_apply],by rw [he,hd]; exact hB,
    P.equation _ _⟩,hd⟩

end StationaryEnds.Completeness
