module

public import StationaryEnds.RiemannianAppendix.SmoothEvolution
public import StationaryEnds.RiemannianAppendix.GeodesicExponential

/-!
# Completeness and smooth dependence for the geodesic spray

Conservation of speed bounds the projection of each finite-time trajectory
in a compact metric ball. Uniform positivity of the metric on the unit
sphere over that compact set then controls the coordinate velocity.
The bounds are uniform in a neighborhood of each initial position and
velocity, which suffices for the smooth compact-interval solution theorem.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} (C : MetricConnection g)

/-- Length of a coordinate tangent vector in the metric. -/
def normAt (g : E3 → Bil3) (p : E3 × E3) := Real.sqrt (g p.1 p.2 p.2)

include C in
theorem continuous_normAt : Continuous (normAt g) :=
  (((C.smooth.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
    continuous_snd).sqrt

theorem normAt_smul {c : ℝ} (hc : 0 ≤ c) (x v : E3) :
    normAt g (x,c • v) = c * normAt g (x,v) := by
  simp only [normAt, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

include C in
theorem velocity_bound {S : Set E3} (hs : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ v, ‖v‖ ≤ M * normAt g (x,v) := by
  let K := S ×ˢ sphere (0 : E3) 1
  have hk : IsCompact K := hs.prod (isCompact_sphere _ _)
  have hp (p : E3 × E3) (h : p ∈ K) : 0 < normAt g p := by
    have hv : ‖p.2‖ = 1 := by simpa [mem_sphere] using h.2
    exact Real.sqrt_pos.mpr (C.pos _ _ (norm_pos_iff.mp (by rw [hv]; norm_num)))
  have hcont : ContinuousOn (fun p => (normAt g p)⁻¹) K :=
    C.continuous_normAt.continuousOn.inv₀ fun p h => (hp p h).ne'
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hcont
  refine ⟨max 0 M, le_max_left _ _, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hn := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hu : (x,w) ∈ K := by
    refine ⟨hx, ?_⟩
    simp [w, norm_smul, hn.ne']
  have h1 : (normAt g (x,w))⁻¹ ≤ max 0 M :=
    (le_abs_self _).trans ((hM (x,w) hu).trans (le_max_right _ _))
  have h2 := (inv_le_iff_one_le_mul₀ (hp _ hu)).mp h1
  have hw : ‖v‖ • w = v := smul_inv_smul₀ hn.ne' _
  have he : normAt g (x,v) = ‖v‖ * normAt g (x,w) := by
    rw [← normAt_smul hn.le, hw]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h2 hn.le]

theorem geodesic_of_spray {a b : ℝ} {y : ℝ → E3 × E3}
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (C.spray (y t)) t) :
    C.Geodesic a b (fun t => (y t).1) (fun t => (y t).2) := by
  constructor
  · exact fun t ht => (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (hy t ht)
  · exact fun t ht => (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t (hy t ht)

theorem Geodesic.spray_curve {C : MetricConnection g} {a b : ℝ} {q u : ℝ → E3}
    (h : C.Geodesic a b q u) : ∀ t ∈ Icc a b,
    HasDerivAt (fun s => (q s,u s)) (C.spray (q t,u t)) t :=
  fun t ht => (h.tangent t ht).prodMk (h.motion t ht)

theorem Geodesic.unique {C : MetricConnection g} {a b : ℝ} {q u p v : ℝ → E3}
    (h : C.Geodesic a b q u) (h' : C.Geodesic a b p v)
    (hq : q a = p a) (hu : u a = v a) :
    EqOn q p (Icc a b) ∧ EqOn u v (Icc a b) := by
  have he := Evolutions.solution_unique C.spray_smooth h.spray_curve h'.spray_curve
    (Prod.ext hq hu)
  exact ⟨fun _ ht => congrArg Prod.fst (he ht), fun _ ht => congrArg Prod.snd (he ht)⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

theorem spray_distance (h : Physical μ Φ g) {t : ℝ} (ht : 0 ≤ t) {y : ℝ → E3 × E3}
    (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (C.spray (y s)) s) :
    dist (Φ (y t).1) (Φ (y 0).1) ≤ t * normAt g (y 0) := by
  have hg := C.geodesic_of_spray hy
  have he : EqOn (fun s => normAt g (y s)) (fun _ => normAt g (y 0)) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact fun _ hs => congrArg Real.sqrt (hg.speed hs (left_mem_Icc.mpr ht))
  have hh : dist (Φ (y t).1) (Φ (y 0).1) ≤ ∫ s in (0:ℝ)..t, normAt g (y s) :=
    h.segment_length ht hg.admissible
  rwa [intervalIntegral.integral_congr he, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hh

variable [ProperSpace X]

/-- Uniform containment in phase space up to any fixed finite time.
No coordinate growth condition on the Christoffel symbols is needed. -/
theorem spray_local_bounds (h : Physical μ Φ g) {T : ℝ} (hT : 0 ≤ T) :
    Evolutions.LocalBounds C.spray T := by
  intro p
  let A := closedBall p 1
  have ha : IsCompact A := isCompact_closedBall _ _
  obtain ⟨D, hD⟩ := ha.exists_bound_of_continuousOn
    (f := fun z => dist (Φ z.1) (Φ p.1))
    ((Φ.continuous.comp continuous_fst).dist continuous_const).continuousOn
  obtain ⟨L, hL⟩ := ha.exists_bound_of_continuousOn C.continuous_normAt.continuousOn
  let S := Φ.symm '' closedBall (Φ p.1) (T * L + D)
  have hs : IsCompact S := (isCompact_closedBall _ _).image Φ.symm.continuous
  obtain ⟨M, hM, hv⟩ := C.velocity_bound hs
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨R, hR⟩ := ha.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine ⟨A, closedBall_mem_nhds _ one_pos, max R (max B (M * L)) + 1, ?_, ?_⟩
  · exact fun z hz => ((hR z hz).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  intro z hz t ht y hy hd
  have hl : normAt g z ≤ L := (le_abs_self _).trans (hL z hz)
  have hd₀ : dist (Φ z.1) (Φ p.1) ≤ D := (le_abs_self _).trans (hD z hz)
  have hpos : 0 ≤ normAt g z := Real.sqrt_nonneg _
  have he := C.spray_distance h ht.1 hd
  rw [hy] at he
  have hx : (y t).1 ∈ S := by
    refine ⟨Φ (y t).1, ?_, Φ.symm_apply_apply _⟩
    rw [mem_closedBall]
    exact (dist_triangle _ (Φ z.1) _).trans (add_le_add
      (he.trans (mul_le_mul ht.2 hl hpos hT)) hd₀)
  have hu : normAt g (y t) = normAt g z := by
    rw [← hy]
    exact congrArg Real.sqrt ((C.geodesic_of_spray hd).speed
      (right_mem_Icc.mpr ht.1) (left_mem_Icc.mpr ht.1))
  have hu' : ‖(y t).2‖ ≤ M * L :=
    (hv _ hx _).trans (mul_le_mul_of_nonneg_left (hu.trans_le hl) hM)
  rw [Prod.norm_def]
  exact ((max_le_max (hB _ hx) hu').trans (le_max_right _ _)).trans_lt (lt_add_one _)

/-- Smooth finite-time geodesic flow for arbitrary initial position
and velocity. Every interval has the same local solution by uniqueness. -/
theorem smooth_spray (h : Physical μ Φ g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : E3 × E3 → ℝ → E3 × E3, (∀ v, y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (y v) (C.spray (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun v => y v t) :=
  Evolutions.smooth_solution_of_local_bounds hT C.spray_smooth (C.spray_local_bounds h hT)

end StationaryEnds.RiemannianAppendix.MetricConnection
