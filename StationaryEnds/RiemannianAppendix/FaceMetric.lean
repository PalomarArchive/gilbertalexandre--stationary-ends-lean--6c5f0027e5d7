module

public import StationaryEnds.RiemannianAppendix.SurfaceDistance

/-!
# Intrinsic metric and smooth parameters on a cut face

The distance is the infimum over chains of smooth arcs in physical
coordinates. Smooth parameters are Lipschitz on compact convex sets
in this metric by integrating along straight parameter segments.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

/-- Physical data of one face, with its specified normal flow. -/
structure MetricFace (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (P : Side T.core) where
  F : GradientFlow C Φ T
  physical : Physical μ Φ g
  scale : 0 < R
  regular : 0 < w

namespace MetricFace

variable (B : MetricFace C Φ μ P)

structure Point (_B : MetricFace C Φ μ P) where
  x : E3
  mem : Φ x ∈ frontier P.U

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

instance metric : MetricSpace B.Point where
  dist x y := T.distance g Φ (Φ x.x) (Φ y.x)
  dist_self x := B.F.distance_refl B.scale B.regular B.physical x.mem
  dist_comm x y := B.F.distance_symm B.scale B.regular x.mem y.mem
  dist_triangle x y z := B.F.distance_triangle B.scale B.regular B.physical x.mem y.mem z.mem
  eq_of_dist_eq_zero := by
    intro x y h
    have hh := B.F.distance_lower B.scale B.regular B.physical x.mem y.mem
    change T.distance g Φ (Φ x.x) (Φ y.x) = 0 at h
    rw [h,div_le_iff₀ B.scale,zero_mul] at hh
    have he := Φ.injective (dist_le_zero.mp hh)
    cases x
    cases y
    cases he
    rfl

theorem physical_distance (x y : B.Point) :
    dist x y = T.distance g Φ (Φ x.x) (Φ y.x) := rfl

theorem ambient_distance (x y : B.Point) :
    dist (Φ x.x) (Φ y.x) ≤ R * dist x y := by
  rw [mul_comm]
  exact (div_le_iff₀ B.scale).mp (B.F.distance_lower B.scale B.regular B.physical x.mem y.mem)

theorem ambient_continuous : Continuous (fun x : B.Point => Φ x.x) := by
  have h : LipschitzWith R.toNNReal (fun x : B.Point => Φ x.x) := by
    apply LipschitzWith.of_dist_le_mul
    simpa [Real.coe_toNNReal _ B.scale.le] using B.ambient_distance
  exact h.continuous

theorem coordinates_continuous : Continuous (fun x : B.Point => x.x) := by
  simpa [Function.comp_def] using Φ.symm.continuous.comp B.ambient_continuous

end MetricFace

variable {u : Plane → E3} {K : Set Plane}

theorem speed_bound (C : MetricConnection g) (hu : ContDiff ℝ 2 u) (hK : IsCompact K) :
    ∃ M > (0:ℝ), ∀ z ∈ K, ∀ v, normAt g (u z,fderiv ℝ u z v) ≤ M * ‖v‖ := by
  let S := K ×ˢ sphere (0:Plane) 1
  let f (p : Plane × Plane) := normAt g (u p.1,fderiv ℝ u p.1 p.2)
  have hc : Continuous f := C.continuous_normAt.comp
    ((hu.continuous.comp continuous_fst).prodMk
      (((hu.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd))
  obtain ⟨m,hm⟩ := (hK.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 m,lt_max_of_lt_left one_pos,fun z hz v => ?_⟩
  by_cases h : v = 0
  · simp [h,normAt]
  have hn := norm_pos_iff.mpr h
  let q := ‖v‖⁻¹ • v
  have he : ‖v‖ • q = v := smul_inv_smul₀ hn.ne' _
  have hs : (z,q) ∈ S := ⟨hz,by simp [q,norm_smul,hn.ne']⟩
  have hb : f (z,q) ≤ max 1 m :=
    (le_abs_self _).trans ((hm (z,q) hs).trans (le_max_right _ _))
  have hh := mul_le_mul_of_nonneg_left hb hn.le
  dsimp only [f] at hh
  rw [← normAt_smul hn.le,← map_smul,he,mul_comm] at hh
  exact hh

namespace MetricFace

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable (B : MetricFace C Φ μ P) (hu : ContDiff ℝ 2 u)
variable (he : ∀ z, Φ (u z) ∈ frontier P.U)

def param (u : Plane → E3) (he : ∀ z, Φ (u z) ∈ frontier P.U) (z : Plane) : B.Point :=
  ⟨u z,he z⟩

include hu in
theorem lipschitz (hc : IsCompact K) (hv : Convex ℝ K) :
    ∃ L > (0:ℝ), ∀ x ∈ K, ∀ y ∈ K,
      dist (B.param u he x) (B.param u he y) ≤ L * dist x y := by
  obtain ⟨M,hM,hm⟩ := speed_bound C hu hc
  refine ⟨M/R,div_pos hM B.scale,fun x hx y hy => ?_⟩
  let L (t : ℝ) := x + t • (y-x)
  have hL (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ K := by
    have h := hv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
    rwa [show L t = (1-t) • x + t • y by unfold L; module]
  let γ := u ∘ L
  have hγ : ContDiff ℝ 1 γ := (hu.of_le (by norm_num)).comp (by unfold L; fun_prop)
  have hd (t : ℝ) : deriv γ t = fderiv ℝ u (L t) (y-x) := by
    have hh : HasDerivAt L (y-x) t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    exact (((hu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hh).deriv
  have hr : FaceRoute g Φ (frontier P.U) (Φ (u x)) (Φ (u y)) (arcLength g γ) := by
    have h := FaceRoute.arc (g := g) (Φ := Φ) (S := frontier P.U) γ
      (fun _ _ => hγ.contDiffAt) (fun _ _ => he _)
    simpa [γ,L] using h
  have hb : arcLength g γ ≤ M * dist x y := by
    have hint := FaceRoute.arc_integrable C (γ := γ) (fun _ _ => hγ.contDiffAt)
    have hh : ∀ t ∈ Icc (0:ℝ) 1, normAt g (γ t,deriv γ t) ≤ M * dist x y := by
      intro t ht
      rw [hd,dist_comm,dist_eq_norm]
      exact hm _ (hL _ ht) _
    simpa [arcLength] using intervalIntegral.integral_mono_on zero_le_one hint
      intervalIntegrable_const hh
  rw [div_mul_eq_mul_div]
  exact (B.F.distance_le B.scale B.regular B.physical (he x) (he y) hr).trans
    (div_le_div_of_nonneg_right hb B.scale.le)

include hu in
theorem param_continuous : Continuous (B.param u he) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨L,hL,hl⟩ := B.lipschitz hu he (isCompact_closedBall x 1) (convex_closedBall x 1)
  refine ⟨min 1 (ε/L),lt_min one_pos (div_pos hε hL),fun y hy => ?_⟩
  have hm := lt_min_iff.mp hy
  exact (hl y (mem_closedBall.mpr hm.1.le) x (mem_closedBall_self zero_le_one)).trans_lt
    ((lt_div_iff₀' hL).mp hm.2)

end MetricFace

end Cut

end StationaryEnds.RiemannianAppendix
