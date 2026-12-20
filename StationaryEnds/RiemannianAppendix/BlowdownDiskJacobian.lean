module

public import StationaryEnds.RiemannianAppendix.BlowdownAffineTransport

/-!
# Weighted Jacobian of the limiting radial contraction

Use the inverse radial formula only for continuity at the target.
One differentiability point at the source therefore suffices for the
Jacobian identity in the smooth limiting metric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

open MetricConnection

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {v r₀ : ℝ}
  {x : E3} {C : MetricConnection g} {i : Fin D.m}

theorem jacobian_at (hS : Tendsto S atTop atTop)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (hp : Physical μ Φ g)
    (i : Fin D.m) {K : Set E3} {ρ l : ℝ} {f j : E3 → E3}
    (hk : IsCompact K) (hk' : K ⊆ ball 0 8) (hx : K ∈ 𝓝 x)
    (hy : K ∈ 𝓝 (f x))
    (hρ : 0 < ρ)
    (hv : ∀ᶠ n in atTop, ball (Φ (D.F n i x)) (ρ * S n) ⊆ (Φ ∘ D.F n i) '' K)
    (hl : 1/2 ≤ l) (hl' : l < 1)
    (ht : |l/1-1| < ρ/64) (ht' : |1/l-1| < ρ/64)
    (hs : D.sep i (f x) x < ρ/4)
    (hm : ∀ u ∈ K, ∀ w ∈ K, D.Calibrated i 1 l u w → w = f u ∧ u = j w)
    (hj : j (f x) = x) (hc : ContinuousAt j (f x))
    {A : E3 ≃L[ℝ] E3} (hd : HasFDerivAt f A.toContinuousLinearMap x) :
    density (D.H i (f x)) * |A.toContinuousLinearMap.det| = l^3 * density (D.H i x) := by
  have hx' := hk' (mem_of_mem_nhds hx)
  have hy' := hk' (mem_of_mem_nhds hy)
  have h₀ : 0 < l := by linarith
  have h₁ := D.region_growth hp hS i hx' (ContinuousLinearEquiv.refl ℝ E3)
  have hdet : (ContinuousLinearEquiv.refl ℝ E3).toContinuousLinearMap.det = 1 := by
    change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
    exact LinearMap.det_id
  rw [hdet,abs_one,one_mul] at h₁
  have h₂ := D.region_growth hp hS i hy' A
  have h₃ := D.region_window hS i r₀ hx' (ContinuousLinearEquiv.refl ℝ E3)
    (by norm_num : (32:ℝ) ≤ 64)
  have h₄ := D.region_window hS i r₀ hy' A (by linarith : 32 ≤ l*64)
  have hw : ∀ᶠ q in mesh, D.region i (f x) A q ⊆ window o r₀ (l*(64*S q.2)) := by
    simp_rw [← mul_assoc l]
    exact h₄.mono fun _ h => h.2
  have he : 2*π*(|A.toContinuousLinearMap.det| * density (D.H i (f x))) =
      l^3*(2*π*density (D.H i x)) := by
    refine transport_tangent hS hvol hal h₀ hl' (by norm_num : (0:ℝ) < 64) h₁ h₂ h₃ hw ?_ ?_
    · intro B hB
      obtain ⟨k,hk₀,hk₁⟩ := exists_between hB
      have hs₀ : D.sep i x x < ρ/4 := by rw [sep,dist_self]; positivity
      refine D.capture hS i r₀ (ball_subset_closedBall hx') hρ hk
        (hk'.trans ball_subset_closedBall) hv h₀ ht hx' hs₀
        (zero_lt_one.trans hk₀) hk₁ ?_
      filter_upwards [hx,tangent_cells hd hk₀] with u hu h w hw hh
      rw [(hm u hu w hw hh).1]
      exact h.1
    · intro B hB
      obtain ⟨k,hk₀,hk₁⟩ := exists_between hB
      refine D.capture hS i r₀ (ball_subset_closedBall hx') hρ hk
        (hk'.trans ball_subset_closedBall) hv one_pos ht' hy' hs
        (zero_lt_one.trans hk₀) hk₁ ?_
      have h' := hc.tendsto
      rw [hj] at h'
      filter_upwards [h'.eventually (tangent_cells hd hk₀),
        hy] with w hw hwm u hu hh
      obtain ⟨he,he'⟩ := hm u hu w hwm hh.symm
      rw [← he'] at hw
      rw [he]
      exact hw.2
  apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
  linarith

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma calibrated_neighborhood {D : Disks P g} {i : Fin D.m}
    (hx : x ∈ ball 0 4) (h : D.Radial C i x) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ ball 0 4 ∧
      ∀ u ∈ K, ∀ w ∈ K, ∀ a b : ℝ, 0 < b → D.Calibrated i a b u w →
        w = D.shift C i (b/a-1) u := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h.realize
  let K := closedBall x (r/2) ∩ closedBall 0 ((4+‖x‖)/2)
  have hx' : ‖x‖ < 4 := by simpa only [mem_ball,dist_zero_right] using hx
  refine ⟨K,inter_mem (closedBall_mem_nhds x (half_pos hr))
    (mem_of_superset (isOpen_ball.mem_nhds (by rw [mem_ball,dist_zero_right]; linarith))
      ball_subset_closedBall),
    (isCompact_closedBall _ _).inter_right isClosed_closedBall,
    inter_subset_right.trans (closedBall_subset_ball (by linarith)),?_⟩
  intro u hu w hw a b hb hm
  have hm' : (u,w) ∈ ball (x,x) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hu.1).trans_lt (half_lt_self hr),
      (mem_closedBall.mp hw.1).trans_lt (half_lt_self hr)⟩
  refine hh hm' _ ?_ hm.2
  have he := (div_eq_iff hb.ne').mp hm.1
  dsimp only
  rw [he]
  ring

private lemma shifts_near {ρ r : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), 1/2 ≤ 1+t ∧ 1+t < 1 ∧
      |(1+t)/1-1| < ρ/64 ∧ |1/(1+t)-1| < ρ/64 ∧ |(1+t)*r-r| < ρ/4 := by
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), |(1+t)/1-1| < ρ/64 :=
    (show ContinuousAt (fun t : ℝ => |(1+t)/1-1|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp; positivity))
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), |1/(1+t)-1| < ρ/64 :=
    (show ContinuousAt (fun t : ℝ => |1/(1+t)-1|) 0 by fun_prop (disch := norm_num)).eventually
      (gt_mem_nhds (by simp; positivity))
  have h₃ : ∀ᶠ t in 𝓝 (0:ℝ), |(1+t)*r-r| < ρ/4 :=
    (show ContinuousAt (fun t : ℝ => |(1+t)*r-r|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp; positivity))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    h₃.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : (-1:ℝ)/2 < 0)).filter_mono nhdsWithin_le_nhds]
    with t ht he hf hneg hlo
  change t < 0 at hneg
  exact ⟨by linarith,by linarith,ht,he,hf⟩

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma shift_continuous (hS : Tendsto S atTop atTop)
    (C : MetricConnection g) (i : Fin D.m) (hx : x ∈ ball 0 8) (hr : D.Radial C i x)
    (t : ℝ) : ContinuousAt (D.shift C i t) x := by
  obtain ⟨K,hK,k,hk⟩ := hr.locally_lipschitz hS hx
  have he := hk.continuousOn.continuousAt hK
  exact (D.endpoint C i).smooth.continuous.continuousAt.comp
    (continuousAt_id.prodMk (show ContinuousAt (fun y => t • D.euler C i y) x by fun_prop))

theorem jacobian (C : MetricConnection g) (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hd : DifferentiableAt ℝ (D.euler C i) x) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), density (Extension.metric (D.H i) (D.shift C i t x)) *
      |(fderiv ℝ (D.shift C i t) x).det| = (1+t)^3 * density (Extension.metric (D.H i) x) := by
  have hh := D.radial C hp hS hb hvol hal hg i hx
  obtain ⟨K,hK,hk,hk',hm⟩ := calibrated_neighborhood hx hh
  have h₈ : K ⊆ ball 0 8 := hk'.trans (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8))
  have hx' := h₈ (mem_of_mem_nhds hK)
  have hx₈ := ball_subset_closedBall hx'
  have hpos : 0 < D.radius i x := lt_of_lt_of_le (by norm_num) (D.interior_band hS i hx₈).1
  obtain ⟨ρ,hρ,hv⟩ := D.physical_cover hg hS i hx' hK
  have ht : Tendsto (fun t => D.shift C i t x) (𝓝 0) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (D.shift C i 0 x) by rw [D.shift_zero]]
    exact (D.endpoint C i).smooth.continuous.continuousAt.tendsto.comp
      (show ContinuousAt (fun t : ℝ => (x,t • D.euler C i x)) 0 by fun_prop).tendsto
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), D.shift C i t x ∈ interior K :=
    ht.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK))
  filter_upwards [shifts_near (r:=D.radius i x) hρ,hu.filter_mono nhdsWithin_le_nhds,
    (shift_invertible hd).filter_mono nhdsWithin_le_nhds] with t he hti hA
  obtain ⟨hl,hl',ht₁,ht₂,hs⟩ := he
  have hy := interior_subset hti
  have hty := mem_interior_iff_mem_nhds.mp hti
  have hl₀ : 0 < 1+t := by linarith
  obtain ⟨y,hy',hz,hw⟩ := D.radial_step hS hb hvol hal i hx₈ hx₈ (mul_pos hl₀ hpos)
    (by nlinarith) hk (h₈.trans ball_subset_closedBall) hv (by
      rw [sep,dist_self,zero_add]; linarith)
  have hcal : D.Calibrated i 1 (1+t) x y := by
    constructor
    · rw [hz,mul_div_cancel_left₀ _ hl₀.ne',div_one]
    · rw [hz,hw]
  have hyx : y = D.shift C i t x := by
    simpa only [div_one,add_sub_cancel_left] using hm _ (mem_of_mem_nhds hK) _ hy' _ _ hl₀ hcal
  subst y
  obtain ⟨A,hA⟩ := hA
  have hD : HasFDerivAt (D.shift C i t) A.toContinuousLinearMap x := by
    rw [hA]
    exact (shift_derivative hd t).differentiableAt.hasFDerivAt
  have hne {u : E3} (hu : u ∈ K) : ‖u‖ ≤ 6 := by
    have hh := hk' hu
    rw [mem_ball,dist_zero_right] at hh
    linarith
  rw [Extension.inside _ (hne hy),Extension.inside _ (hne (mem_of_mem_nhds hK)),hD.fderiv]
  have hj := hm _ hy _ (mem_of_mem_nhds hK) _ _ one_pos hcal.symm
  have hsep : D.sep i (D.shift C i t x) x < ρ/4 := by
    rw [sep,dist_comm]
    exact hw.trans_lt hs
  refine D.jacobian_at hS hvol hal hp i hk h₈ hK hty hρ hv hl hl' ht₁ ht₂ hsep ?_
    hj.symm (D.shift_continuous hS C i (h₈ hy)
      (D.radial C hp hS hb hvol hal hg i (hk' hy)) _) hD
  intro u hu w hw h
  exact ⟨by simpa only [div_one,add_sub_cancel_left] using hm u hu w hw _ _ hl₀ h,
    hm w hw u hu _ _ one_pos h.symm⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
