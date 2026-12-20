module

public import StationaryEnds.RiemannianAppendix.SheetLift
public import StationaryEnds.RiemannianAppendix.CurvatureCharts

/-!
# Metric control on a normal sheet

A local inverse has an upper metric derivative bound because its
pullback is uniformly positive. Applying the bound to minimizing
radial vectors gives a distance estimate in a neighborhood of the
basepoint. No injectivity radius bound is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection BoundaryEvolution
open Cut.Kernel
open scoped ContDiff NNReal

variable {P : Type} [MetricSpace P] {K : ℝ}

theorem global_on_ball {f : E3 → P} (hK : 0 < K)
    (h : ∀ z ∈ ball (0:E3) 1, ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ K * dist y z) :
    LipschitzOnWith K.toNNReal f (ball 0 1) := by
  have hc : ContinuousOn f (ball 0 1) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (h z hz)
    refine ⟨min r (ε/K),lt_min hr (by positivity),fun y hy => ?_⟩
    exact (hh (lt_min_iff.mp hy).1).trans_lt ((lt_div_iff₀' hK).mp (lt_min_iff.mp hy).2)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let u := AffineMap.lineMap y x (k := ℝ)
  have hu : MapsTo u (Icc 0 1) (ball (0:E3) 1) :=
    fun _ ht => (convex_ball _ _).lineMap_mem hy hx ht
  have hl : LipschitzWith (nndist y x) u := lipschitzWith_lineMap _ _
  let S := {t ∈ Icc (0:ℝ) 1 | dist (f (u t)) (f y) ≤ K * (dist x y * t)}
  have hs : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le ?_ ?_) (fun _ ht => ht.1)
    · exact fun t ht => (hc.comp hl.continuous.continuousOn hu t ht).dist continuousWithinAt_const
    fun_prop
  obtain ⟨t,⟨ht,hb⟩,hmax⟩ := hs.exists_isMaxOn
    (show S.Nonempty from ⟨0,left_mem_Icc.mpr zero_le_one,by simp [u]⟩)
    (continuous_id.continuousOn)
  by_cases ht₁ : t = 1
  · simpa [ht₁,u,Real.coe_toNNReal _ hK.le] using hb
  have hl' : t < 1 := lt_of_le_of_ne ht.2 ht₁
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp
    ((hl.continuous.tendsto t).eventually (h (u t) (hu ht)))
  let s := min 1 (t + η/2)
  have hts : t < s := lt_min hl' (by linarith)
  have hd : dist s t < η := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hts.le)]
    linarith [show s ≤ t + η/2 from min_le_right _ _]
  have hd' := hl.dist_le_mul s t
  rw [coe_nndist,dist_comm y x,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hts.le)] at hd'
  apply (hts.not_ge (isMaxOn_iff.mp hmax s ?_)).elim
  refine ⟨⟨ht.1.trans hts.le,min_le_left _ _⟩,?_⟩
  linarith [dist_triangle (f (u s)) (f (u t)) (f y),hη' hd,
    mul_le_mul_of_nonneg_left hd' hK.le]

variable {g : E3 → Bil3} {C : MetricConnection g} {ε a R : ℝ} {ψ : E3 → E3}

theorem transition_lipschitz (A : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) {u : E3}
    (hu : ‖u‖ ≤ 1/10) (hψ : ψ 0 = ψ u) :
    ∃ T : E3 → E3, T 0 = u ∧ LipschitzWith 4 T ∧ ∀ z, ‖z‖ ≤ 1/10 → ψ (T z) = ψ z := by
  obtain ⟨F⟩ := exists_family he h
  obtain ⟨T,hT,_,_,_,hv,ht⟩ := change_sheet A hR ha hs he h F (by norm_num) hu hψ
  refine ⟨T,hT,LipschitzWith.of_dist_le_mul fun y z => ?_,ht⟩
  have hd (x v w : E3) : ‖F.log (x,v) - F.log (x,w) - (v-w)‖ ≤ (1/4)*‖v-w‖ := by
    rw [show F.log (x,v) - F.log (x,w) - (v-w) = F.remainder x v - F.remainder x w by
      unfold Family.remainder; abel]
    exact F.remainder_delta x v w
  have h₁ := hd 0 y z
  have h₂ := hd u (T y) (T z)
  rw [norm_sub_rev] at h₂
  have hh := h.lower he.2.1 (centers_inside (show u ∈ centers by
    rw [mem_ball,dist_zero_right]; linarith)) (F.log (u,T y)-F.log (u,T z))
  have hh' := (abs_le.mp (quad_estimate
    ((h 0 (mem_closedBall_self (by norm_num))).value.trans he.2.1)
    (F.log (0,y)-F.log (0,z)))).2
  rw [scaledPullback_apply,map_sub,hv,hv,←hψ] at hh
  rw [scaledPullback_apply,map_sub] at hh'
  have hw : ‖F.log (u,T y)-F.log (u,T z)‖ ≤ 2 * ‖F.log (0,y)-F.log (0,z)‖ := by
    nlinarith [norm_nonneg (F.log (0,y)-F.log (0,z))]
  rw [dist_eq_norm,dist_eq_norm]
  norm_num
  linarith [norm_le_norm_sub_add (T y - T z) (F.log (u,T y)-F.log (u,T z)),
    norm_le_norm_sub_add (F.log (0,y)-F.log (0,z)) (y-z),norm_nonneg (y-z)]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

theorem inverse_distance (h : Physical μ Φ g) (hlen : LengthApprox Φ g)
    (hR : 0 < R) (ha : 0 < a) (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (hj : Near (scaledPullback g (a*R) ψ) ε) {u : E3} (hu : u ∈ centers)
    (A : C.Exponential Φ (Φ (ψ u)))
    {β : E3 → E3} (hb : β (ψ u) = u) (hd : DifferentiableAt ℝ β (ψ u))
    (hi : ψ ∘ β =ᶠ[𝓝 (ψ u)] id) :
    ∀ᶠ y in 𝓝 (Φ (ψ u)), dist (β (Φ.symm y)) u ≤ (3/(a*R)) * dist y (Φ (ψ u)) := by
  let G := β ∘ A.F
  have h₀ : A.F 0 = ψ u := Φ.injective A.base
  have hG : DifferentiableAt ℝ G 0 := (show DifferentiableAt ℝ β (A.F 0) by rwa [h₀]).comp 0
    (A.smooth.differentiable (by simp) _)
  have hG₀ : G 0 = u := by simp only [G,Function.comp_apply,h₀,hb]
  let D := fderiv ℝ G 0
  have hD (v : E3) : fderiv ℝ ψ u (D v) = fderiv ℝ A.F 0 v := by
    have hb' : Tendsto A.F (𝓝 0) (𝓝 (ψ u)) := by
      simpa only [h₀] using A.smooth.continuous.tendsto 0
    have heq : ψ ∘ G =ᶠ[𝓝 0] A.F := hi.comp_tendsto hb'
    have he' := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hs.differentiable (by simp) _) hG,hG₀] at he'
    exact DFunLike.congr_fun he' v
  have hp := mul_pos ha hR
  have hv (v : E3) : ‖D v‖ ≤ (2/(a*R)) * ‖v‖ := by
    have h₁ := hj.lower he.2.1 (centers_inside hu) (D v)
    have h₂ := A.speed v 0
    simp only [Exponential.ray,Exponential.vel,zero_smul,h₀] at h₂
    rw [scaledPullback_apply,hD,h₂,le_inv_mul_iff₀ (by positivity)] at h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith [norm_nonneg v]
  have hsmall : ∀ᶠ v in 𝓝 (0:E3), ‖G v - u - D v‖ ≤ (1/(a*R))*‖v‖ := by
    simpa only [hG₀,sub_zero] using hG.hasFDerivAt.isLittleO.def
      (show 0 < 1/(a*R) by positivity)
  obtain ⟨s,hs',hs''⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨r,hr,hh⟩ := A.local_reach h hlen
  filter_upwards [ball_mem_nhds _ (lt_min hs' hr)] with y hy
  obtain ⟨hy',hy''⟩ := lt_min_iff.mp (mem_ball.mp hy)
  obtain ⟨v,hv',ht⟩ := hh y hy''
  rw [ht] at hy' ⊢
  have heq : Φ.symm y = A.F v := by rw [←hv',Φ.symm_apply_apply]
  rw [heq,dist_eq_norm]
  change ‖G v - u‖ ≤ _
  have hs₁ := hs'' (show dist v 0 < s by rwa [dist_zero_right])
  have he₃ : (3/(a*R))*‖v‖ = (1/(a*R))*‖v‖ + (2/(a*R))*‖v‖ := by ring
  exact (norm_le_norm_sub_add _ (D v)).trans ((add_le_add hs₁ (hv v)).trans_eq he₃.symm)

theorem local_section [ProperSpace X] (C : MetricConnection g) (h : Physical μ Φ g)
    (hlen : LengthApprox Φ g) (hR : 0 < R) (ha : 0 < a) (hs : ContDiff ℝ ∞ ψ)
    (he : Threshold ε) (hj : Near (scaledPullback g (a*R) ψ) ε)
    {u : E3} (hu : u ∈ centers) :
    ∃ σ : X → E3, σ (Φ (ψ u)) = u ∧ ∀ᶠ y in 𝓝 (Φ (ψ u)), ContinuousAt σ y ∧
      Φ (ψ (σ y)) = y ∧ dist (σ y) u ≤ (3/(a*R)) * dist y (Φ (ψ u)) := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ u).toLinearMap
    (near_full he hj u hu)).toContinuousLinearEquiv
  have hd : HasFDerivAt ψ (L : E3 →L[ℝ] E3) u :=
    (hs.differentiable (by simp) u).hasFDerivAt
  have h₀ := hs.contDiffAt (x := u)
  let β := h₀.localInverse hd (by simp)
  have hb : β (ψ u) = u := h₀.localInverse_apply_image hd (by simp)
  have hs' : ContDiffAt ℝ 1 β (ψ u) := (h₀.to_localInverse hd (by simp)).of_le (by simp)
  have hi : ψ ∘ β =ᶠ[𝓝 (ψ u)] id :=
    (h₀.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  obtain ⟨A⟩ := Exponential.nonempty h C (Φ (ψ u))
  have hh := inverse_distance h hlen hR ha hs he hj hu A hb
    (hs'.differentiableAt (by simp)) hi
  have ht : Tendsto Φ.symm (𝓝 (Φ (ψ u))) (𝓝 (ψ u)) := by
    simpa using Φ.symm.continuous.tendsto (Φ (ψ u))
  refine ⟨β ∘ Φ.symm,by simp [hb],?_⟩
  filter_upwards [hh,ht.eventually hi,ht.eventually (hs'.eventually (by simp))]
    with y hy hy' hy''
  refine ⟨hy''.continuousAt.comp Φ.symm.continuous.continuousAt,?_,hy⟩
  exact (congrArg Φ hy').trans (Φ.apply_symm_apply _)

end StationaryEnds.RiemannianAppendix.Lift
