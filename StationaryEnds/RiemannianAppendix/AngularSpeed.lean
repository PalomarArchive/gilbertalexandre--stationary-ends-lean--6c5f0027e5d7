module

public import StationaryEnds.RiemannianAppendix.AngularArea
public import StationaryEnds.RiemannianAppendix.TangentPartition

/-!
# Lipschitz bounds in angular coordinates with no aspect ratio assumption
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {Y : Type} [MetricSpace Y] {K : ℝ}
    (J : Collar Y (A.surface B).torus K)

lemma speed (hK : 0 ≤ K) (z v : Plane) (hv : v ≠ 0) :
    SpeedBound ((A.surface B).parameter J).φ z v
      (K * (2 * normAt g (A.u z,fderiv ℝ A.u z v) / R)) := by
  let f (t : ℝ) := normAt g (A.u (z+t • v),fderiv ℝ A.u (z+t • v) v)
  have hf : Continuous f := C.continuous_normAt.comp
    ((A.smooth.continuous.comp (by fun_prop : Continuous (fun t : ℝ => z+t • v))).prodMk
      (((A.smooth.continuous_fderiv (by simp)).comp (by fun_prop :
        Continuous (fun t : ℝ => z+t • v))).clm_apply continuous_const))
  let c := normAt g (A.u z,fderiv ℝ A.u z v)
  have hp : 0 < c := sqrt_pos.mpr (C.pos _ _ fun he =>
    hv (A.immersion z (he.trans (map_zero _).symm)))
  have hR := B.scale
  refine ⟨mul_nonneg hK (div_nonneg (mul_nonneg (by norm_num) hp.le) hR.le),?_⟩
  have h0 : f 0 = c := by simp [f,c]
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually
    (gt_mem_nhds (show f 0 < 2*c by linarith)))
  filter_upwards [ball_mem_nhds 0 hr] with t ht
  let L (s : ℝ) := z+(s*t) • v
  let γ := A.u ∘ L
  have hγ : ContDiff ℝ 1 γ := (A.smooth.of_le (by norm_num)).comp (by unfold L; fun_prop)
  have hd (s : ℝ) : deriv γ s = t • fderiv ℝ A.u (L s) v := by
    have hh : HasDerivAt L (t • v) s := by
      simpa [L] using (((hasDerivAt_id' s).mul_const t).smul_const v).const_add z
    rw [← map_smul]
    exact (((A.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hh).deriv
  have he : FaceRoute g Φ (frontier P.U) (Φ (A.u z)) (Φ (A.u (z+t • v))) (arcLength g γ) := by
    have h := FaceRoute.arc (g := g) (Φ := Φ) (S := frontier P.U) γ
      (fun _ _ => hγ.contDiffAt) (fun _ _ => A.mem _)
    simpa [γ,L] using h
  have hs : arcLength g γ ≤ 2 * c * ‖t‖ := by
    have hh : ∀ s ∈ Icc (0:ℝ) 1, normAt g (γ s,deriv γ s) ≤ 2*c*‖t‖ := by
      intro s hs
      have hh : dist (s*t) 0 < r := by
        rw [dist_zero_right,norm_mul,Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
          (by simpa using (mem_ball.mp ht))
      have hm : f (s*t) ≤ 2*c := (hb hh).le
      rw [hd,show normAt g (γ s,t • fderiv ℝ A.u (L s) v) = ‖t‖ * f (s*t) by
        simp only [γ,Function.comp_apply,f,L,normAt,map_smul,smul_apply,
          smul_eq_mul,← mul_assoc,← sq,sqrt_mul (sq_nonneg t),sqrt_sq_eq_abs,Real.norm_eq_abs]]
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    simpa [arcLength] using intervalIntegral.integral_mono_on zero_le_one
      (FaceRoute.arc_integrable C (γ := γ) (fun _ _ => hγ.contDiffAt)) intervalIntegrable_const hh
  change dist (J.ι (A.chart B (flatTorus.φ (z+t • v)))) (J.ι (A.chart B (flatTorus.φ z))) ≤ _
  apply (J.lip.dist_le_mul _ _).trans
  rw [Real.coe_toNNReal _ hK,mul_assoc,div_mul_eq_mul_div,A.chart_apply,A.chart_apply]
  change K * dist (A.point B (z+t • v)) (A.point B z) ≤ _
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_left ((B.F.distance_le B.scale B.regular B.physical
    (A.mem z) (A.mem _) he).trans (div_le_div_of_nonneg_right hs hR.le)) hK

theorem speed_area (hK : 0 ≤ K) :
    ((A.surface B).parameter J).SpeedArea (4*K^2) := by
  intro z _
  let v : Plane := (1,0)
  let a := g (A.u z) (A.du z) (A.du z)
  let c := g (A.u z) (A.du z) (A.dv z) / a
  let w : Plane := (0,1) - c • v
  have hv : v ≠ 0 := by simp [v]
  have hw : w ≠ 0 := by
    intro h
    have : w.2 = 0 := congrArg Prod.snd h
    simp [v,w] at this
  have ha : 0 < a := C.pos _ _ (fun h => hv (A.immersion z (h.trans (map_zero _).symm)))
  let b := g (A.u z) (fderiv ℝ A.u z w) (fderiv ℝ A.u z w)
  have he : a * b = A.gram2 g z := by
    have hd : fderiv ℝ A.u z w = A.dv z - c • A.du z := by
      unfold w
      rw [map_sub,map_smul]
      rfl
    unfold b gram2
    rw [hd]
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,C.symm (A.u z) (A.dv z) (A.du z)]
    unfold c a
    unfold a at ha
    field_simp
    ring
  refine ⟨_,_,c,A.speed B J hK z v hv,A.speed B J hK z w hw,?_⟩
  change K * (2 * √a / R) * (K * (2 * √b / R)) ≤ 4*K^2 * (√(A.gram2 g z) / R^2)
  rw [← he,sqrt_mul ha.le]
  exact le_of_eq (by ring)

end Cut.Angles

end StationaryEnds.RiemannianAppendix
