module

public import StationaryEnds.RiemannianAppendix.CalibrationPrimitive
public import StationaryEnds.RiemannianAppendix.CalibrationBulk
public import StationaryEnds.RiemannianAppendix.SpinSecondForm
public import StationaryEnds.RiemannianAppendix.SurfaceGradientNorm

/-!
# Derivative bounds on intrinsic face routes

Circle lengths are computed using continuous lifts on each arc.
Subdivision then controls the original winding-to-length ratio after
an arbitrary single-valued correction.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open MetricConnection Blowdown

variable {P : Type*} [MetricSpace P]

theorem sharp_arc {F : C(P,Circle)} {M : ℝ}
    (hm : 0 ≤ M) (hl : ∀ x y, dist (F x) (F y) ≤ M * dist x y)
    {δ : ℝ} (hu : ∀ ⦃x y⦄, dist x y < δ → dist (F x) (F y) < 1/2)
    (n : ℕ) {d : ℝ} {p : ℝ → P} {u : ℝ → ℝ}
    (A : Arc F d p u) (hd : d < 2^n*δ) : |u 1 - u 0| ≤ M*d := by
  induction n generalizing d p u with
  | zero =>
    simp at hd
    have he := hl (p 1) (p 0)
    rw [← A.lift.coe _ (right_mem_Icc.mpr zero_le_one),
      ← A.lift.coe _ (left_mem_Icc.mpr zero_le_one),dist_eq_norm,← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
        (by rw [abs_one]; exact (A.small hu hd).le)] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hm)
    simpa using A.speed 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  | succ n ih =>
    rw [pow_succ] at hd
    have ha := ih A.left (by linarith)
    have hb := ih A.right (by linarith)
    rw [zero_div] at ha
    rw [zero_div,add_zero,show (1:ℝ)/2 + 1/2 = 1 by norm_num] at hb
    exact (abs_sub_le (u 1) (u (1/2)) (u 0)).trans
      ((add_le_add hb ha).trans_eq (by ring))

theorem optimum_le_adjustment [CompactSpace P] {F : C(P,Circle)} (x : P)
    (w : C(P,ℝ)) {M : ℝ} (hm : 0 ≤ M)
    (hl : ∀ x y, dist (adjusted F w x) (adjusted F w y) ≤ M * dist x y) :
    optimum F ≤ M := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (adjusted F w).continuous)
      (1/2) (by norm_num)
  apply csSup_le ⟨_,rates_zero F x⟩
  rintro _ ⟨y,d,r,hd,h,rfl⟩
  obtain ⟨p,u,A,h₀,h₁,rfl⟩ := arc_of_way F.continuous h
  have A' : Arc (adjusted F w) d p (fun t => u t + w (p t)) :=
    ⟨A.nonneg,A.speed,adjusted_lift A.lift A.cont w⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/δ) (by norm_num : (1:ℝ) < 2)
  have hh := sharp_arc hm hl hu n A' ((div_lt_iff₀ hδ).mp hn)
  rw [h₀,h₁,add_sub_add_right_eq_sub] at hh
  exact (div_le_iff₀ hd).mpr ((le_abs_self _).trans hh)

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {S : Set X}
    {g : E3 → Bil3} (C : MetricConnection g)
    {γ : ℝ → E3} {A : ℝ} {x y : X} {l : ℝ}

theorem route_distance {f : E3 → P} (hr : FaceRoute g Φ S x y l)
    (h : ∀ γ : ℝ → E3, (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) →
      (∀ t ∈ Icc (0:ℝ) 1, Φ (γ t) ∈ S) →
      dist (f (γ 0)) (f (γ 1)) ≤ A * arcLength g γ) :
    dist (f (Φ.symm x)) (f (Φ.symm y)) ≤ A * l := by
  induction hr with
  | point => simp
  | arc γ hc hs => simpa using h γ hc hs
  | rev _ ih => rwa [dist_comm]
  | add _ _ ih jk => rw [mul_add]; exact (dist_triangle _ _ _).trans (add_le_add ih jk)

include C in
theorem route_integral (hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ u t ∧
      ‖deriv u t‖ ≤ A * normAt g (γ t,deriv γ t)) :
    ‖u 1 - u 0‖ ≤ A * arcLength g γ := by
  unfold arcLength
  rw [←intervalIntegral.integral_const_mul]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hu
    (fun t ht => (hd t ht).1.differentiableWithinAt)
    (Eventually.of_forall fun t ht => (hd t ht).2)
    ((FaceRoute.arc_integrable C hc).const_mul _)

include C in
theorem real_route {f : E3 → ℝ} (hr : FaceRoute g Φ S x y l)
    (hd : ∀ z, Φ z ∈ S → DifferentiableAt ℝ f z ∧
      ∀ v, |fderiv ℝ f z v| ≤ A * normAt g (z,v)) :
    dist (f (Φ.symm x)) (f (Φ.symm y)) ≤ A * l := by
  apply route_distance hr
  intro γ hc hs
  have he (t : ℝ) (ht : t ∈ Icc 0 1) :=
    (hd (γ t) (hs t ht)).1.hasFDerivAt.comp_hasDerivAt t
      ((hc t ht).differentiableAt one_ne_zero).hasDerivAt
  rw [dist_comm,dist_eq_norm]
  refine route_integral C hc (u := f ∘ γ)
    (fun t ht => (he t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨(he t ht').differentiableAt,?_⟩
  rw [(he t ht').deriv,Real.norm_eq_abs]
  exact (hd _ (hs _ ht')).2 _

include C in
theorem circle_route {f : E3 → Circle} (hr : FaceRoute g Φ S x y l)
    (hd : ∀ z, Φ z ∈ S → ∃ u : E3 → ℝ, DifferentiableAt ℝ u z ∧
      (∀ᶠ y in 𝓝 z, Φ y ∈ S → f y = (u y : Circle)) ∧
      ∀ v, |fderiv ℝ u z v| ≤ A * normAt g (z,v)) :
    dist (f (Φ.symm x)) (f (Φ.symm y)) ≤ A * l := by
  apply route_distance hr
  intro γ hc hs
  have he (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∃ u : E3 → ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t ∧
        (∀ᶠ s in 𝓝[Icc 0 1] t, f (γ s) = (u (γ s) : Circle)) ∧
        |fderiv ℝ u (γ t) (deriv γ t)| ≤ A * normAt g (γ t,deriv γ t) := by
    obtain ⟨u,hu,hf,hm⟩ := hd _ (hs t ht)
    have hγ := (hc t ht).differentiableAt one_ne_zero
    refine ⟨u,hu.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt,?_,hm _⟩
    filter_upwards [self_mem_nhdsWithin,hγ.continuousAt.continuousWithinAt.tendsto.eventually hf]
      with s h h' using h' (hs s h)
  have hf : ContinuousOn (f ∘ γ) (Icc 0 1) := by
    intro t ht
    obtain ⟨u,hu,he,_⟩ := he t ht
    exact ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp
      hu.continuousAt).continuousWithinAt.congr_of_eventuallyEq_of_mem he ht
  obtain ⟨w,hw⟩ := Lift.exists_lift hf (continuous_id (X := Circle))
  have heq (s : ℝ) (hs : s ∈ Icc 0 1) : (w s : Circle) = f (γ s) := hw.coe s hs
  rw [dist_comm,← heq _ (right_mem_Icc.mpr zero_le_one),
    ← heq _ (left_mem_Icc.mpr zero_le_one),dist_eq_norm,←AddCircle.coe_sub]
  refine (show ‖((w 1 - w 0 : ℝ) : Circle)‖ ≤ ‖w 1 - w 0‖ from
    QuotientAddGroup.norm_mk_le_norm).trans (route_integral C hc hw.cont (fun t ht => ?_))
  have ht' := Ioo_subset_Icc_self ht
  have hmem := Icc_mem_nhds ht.1 ht.2
  obtain ⟨u,hu,hue,hum⟩ := he t ht'
  rw [nhdsWithin_eq_nhds.mpr hmem] at hue
  have hi : ∀ᶠ s in 𝓝 t, (w s : Circle) = (u (γ s) : Circle) := by
    filter_upwards [hmem,hue] with s hs hs' using (heq s hs).trans hs'
  have hh := Stokes.difference (hw.cont.continuousAt hmem) hu.continuousAt hi
  have ht'' := (hu.add_const (w t - u (γ t))).congr_of_eventuallyEq hh
  exact ⟨ht''.differentiableAt,by rw [ht''.deriv,Real.norm_eq_abs]; exact hum⟩

variable [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  {μ : Measure X} {o : X} {R a D w : ℝ} {T : RegularCut o R a D w} {V : Side T.core}
  {C} (B : MetricFace C Φ μ V)

theorem face_control {f : E3 → P} (hA : 0 ≤ A)
    (hd : ∀ {x y l}, FaceRoute g Φ (frontier V.U) x y l →
      dist (f (Φ.symm x)) (f (Φ.symm y)) ≤ A*l) (p q : B.Point) :
    dist (f p.x) (f q.x) ≤ A * (dist p q * R) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlt : sInf {l | FaceRoute g Φ (frontier V.U) (Φ p.x) (Φ q.x) l} <
      dist p q * R + ε / (A+1) := by
    rw [B.physical_distance,B.F.distance_eq B.scale B.regular p.mem q.mem,
      div_mul_cancel₀ _ B.scale.ne']
    exact lt_add_of_pos_right _ (by positivity)
  have hn : {l | FaceRoute g Φ (frontier V.U) (Φ p.x) (Φ q.x) l}.Nonempty :=
    B.F.route B.scale B.regular p.mem q.mem
  obtain ⟨l,hl,hl'⟩ := exists_lt_of_csInf_lt hn hlt
  have hh := hd (show FaceRoute g Φ (frontier V.U) (Φ p.x) (Φ q.x) l from hl)
  rw [Φ.symm_apply_apply,Φ.symm_apply_apply] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hl'.le hA).trans ?_)
  rw [mul_add]
  apply add_le_add_right
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end StationaryEnds.RiemannianAppendix.Cut.Calibration
