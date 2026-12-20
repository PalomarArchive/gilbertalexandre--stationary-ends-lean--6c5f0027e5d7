module

public import StationaryEnds.RiemannianAppendix.CalibrationAngular
public import StationaryEnds.RiemannianAppendix.CalibrationTubeMass
public import StationaryEnds.RiemannianAppendix.PhysicalStokes
public import StationaryEnds.RiemannianAppendix.PhysicalIntegration
public import StationaryEnds.RiemannianAppendix.SpinCompact

/-!
# The compact-side cost

The angular transgression estimate supplies a fixed lower bound.
The bulk and boundary estimates give an upper bound in terms of
the area of the incoming face and the inverse square volume moment.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Calibration.Derivatives MetricConnection Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    {o : X} {Φ : E3 ≃ₜ X} {μ : Measure X} {R a D w L M K b : ℝ}
    {T : RegularCut o R a D w} {P : Side T.core}
    {g : E3 → Bil3} {C : MetricConnection g} {B : MetricFace C Φ μ P}
    {u v : E3 → ℝ} {d : Stokes.Form E3}


theorem Derivatives.Bounds.enlarge {x : E3} {N r : ℝ} (h : Bounds C u x M r)
    (hM : M ≤ N) (hR : 0 < R) (hr : R ≤ r) : Bounds C u x N R := by
  have hn := (Real.sqrt_nonneg _).trans (h.sqrt_bound.trans hM)
  refine ⟨h.smooth,fun v => (h.differential v).trans ?_,
    fun v w => (h.hessian v w).trans ?_,fun W hW i j => (h.trace W hW i j).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div₀ hn hM hR hr)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact div_le_div₀ hn hM (pow_pos hR 2) (pow_le_pow_left₀ hR.le hr 2)

def radius (Φ : E3 ≃ₜ X) (o : X) (x : E3) := dist (Φ x) o

abbrev Interior (_B : MetricFace C Φ μ P) (v : E3 → ℝ) (d : Stokes.Form E3) (M K : ℝ) :=
  Controlled C (Φ ⁻¹' closure P.U) v d (radius Φ o) M K

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem face_bounds (H : Interior B v d M K)
    (hr : ∀ x ∈ closure P.U, R ≤ dist x o) : FaceBounds B v d M :=
  ⟨fun _ hx => H.smooth _ (frontier_subset_closure hx),H.M_nonneg,fun _ hx u hu =>
    (H.derivatives _ (frontier_subset_closure hx) u hu).enlarge le_rfl
      B.scale (hr _ (frontier_subset_closure hx))⟩

omit [PreconnectedSpace X] in
theorem edge_estimate (Q : Truncation.Controls g Φ D L)
    (hb : T.Bounds C Φ L) (H : FaceBounds B v d M) (Z : Angles Φ P) :
    Spin.BoundaryBound C Z.u (threshold T Φ) d
      (fun z => (speedFactor D w L * M/R) * Spin.areaElement g Z.u z) := by
  intro z _ u hu m hm
  have hh := H.derivatives _ (Z.mem z) u hu
  have ht : normAt g (Z.u z,m) = 1 := by rw [normAt,hm.1,Real.sqrt_one]
  have h₁ := hh.hessian m m
  rw [ht,mul_one,mul_one] at h₁
  have h₂ := Z.unit_second_form B Q hb z hm.1
  dsimp only at h₂
  dsimp only
  rw [mul_comm (speedFactor D w L * M/R)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (add_le_add h₁ (mul_le_mul hh.sqrt_bound h₂
    (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) H.nonneg)).trans_eq
      (by unfold speedFactor; ring)

variable [IsFiniteMeasureOnCompacts μ]

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem physical_moment (H : Interior B v d M K) :
    (∫ x in Φ ⁻¹' closure P.U, density (g x) * (1 / (radius Φ o x)^2)) =
      ∫ y in closure P.U, Narrow.inverseWeight o y ∂μ := by
  have hk : IsCompact (closure P.U) := by
    simpa only [image_preimage_eq _ Φ.surjective] using H.compact.image Φ.continuous
  have hc : ContinuousOn (Narrow.inverseWeight o) (closure P.U) := by
    intro y hy
    have hp := H.positive (Φ.symm y) (by simpa)
    rw [radius,Φ.apply_symm_apply] at hp
    exact (continuousAt_const.div ((continuousAt_id.dist continuousAt_const).pow 2)
      (pow_pos hp 2).ne').continuousWithinAt
  have hμ : IntegrableOn (Narrow.inverseWeight o) (closure P.U) μ :=
    hc.integrableOn_compact hk
  have he := B.physical.lintegral_chart H.compact.measurableSet
    (fun y => ENNReal.ofReal (Narrow.inverseWeight o y))
  rw [image_preimage_eq _ Φ.surjective] at he
  have hl := ofReal_integral_eq_lintegral_ofReal H.weighted_volume_integrable.integrable
    (ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _) (by positivity)))
  have hr := ofReal_integral_eq_lintegral_ofReal hμ.integrable
    (ae_of_all _ (Narrow.weight_nonneg o))
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => mul_nonneg
    (show 0 ≤ density (g x) from Real.sqrt_nonneg _) (by positivity)) (integral_nonneg (Narrow.weight_nonneg o))).mp
  rw [hl,hr,he]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

variable [ProperSpace X] {c : ℝ}

omit [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem speed_flux (H : Interior B v d M K) (hr : ∀ x ∈ closure P.U, R ≤ dist x o)
    (Z : OrientedFace B c) (hc : c < 0) (hk : Bornology.IsBounded P.U)
    (δ : ℝ) (hδ : 0 < δ) :
    (∫ x in Φ ⁻¹' closure P.U, density (g x) * C.laplace (speed C d δ) x) ≤
      M/R * ∫ z in square, Spin.areaElement g Z.A.u z := by
  have HF := face_bounds H hr
  refine Spin.laplace_flux C H.compact Z.A.smooth (fun z => frontier_subset_closure (Z.A.mem z))
    (s := 1) (by simp) (Z.boundaryStokes hc hk) (fun _ hx => H.speed_regular hx hδ) ?_
  intro z w
  obtain ⟨u,hu,hh⟩ := HF.lift (Z.A.mem z)
  exact hh.speed_differential hu hδ w

omit [PreconnectedSpace X] in
theorem cost_bound (Q : Truncation.Controls g Φ D L) (hb : T.Bounds C Φ L)
    (H : Interior B v d M K) (hr : ∀ x ∈ closure P.U, R ≤ dist x o)
    (Z : OrientedFace B c) (hc : c < 0) (hk : Bornology.IsBounded P.U)
    (hz : ∀ z, (v (Z.A.u z) : Circle) = (z.1 : Circle))
    (A : FaceAtlas Φ P) {N : ℝ} (hn : 0 < N) (hs : Spin.CompactEstimate C N) :
    Real.pi^2 ≤ N * ((1 + speedFactor D w L)*M*R*(A.area g).real univ +
      ((3+K)*M)*(∫ y in closure P.U, Narrow.inverseWeight o y ∂μ)) := by
  obtain ⟨W,hW,hi,hp,hw⟩ := H.bulk_bound (speed_flux H hr Z hc hk)
  have he := edge_estimate Q hb (face_bounds H hr) Z.A
  have ht := (Spin.areaElement_integrable C Z.A.smooth).integrable.const_mul
    (speedFactor D w L*M/R)
  have hR := B.scale
  have hM := H.M_nonneg
  have hF := speedFactor_pos Q.D_pos B.regular Q.L_pos
  have h := hs H.compact (Z.frontier_null hc hk) (Z.A.defining B) (s := 1) (by simp)
    (Z.boundaryStokes hc hk) H.smooth hz hW he hi ht hp
    (fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [physical_moment H] at hw
  refine h.trans (mul_le_mul_of_nonneg_left ((add_le_add_left hw _).trans_eq ?_) hn.le)
  rw [integral_const_mul,angular_area B A Z.A]
  field_simp
  ring

end StationaryEnds.RiemannianAppendix.Cut.Calibration
