module

public import StationaryEnds.RiemannianAppendix.CalibrationRegion

/-!
# Uniform collar geometry on the actual incoming face

Use the sign of the regular cut for the two sides and the gradient
flow for normal displacement. The Hessian and vertical length estimates
retain the powers of the physical cut radius.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MetricConnection Blowdown GradientFlow Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] [LocallyConnectedSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X} {R a D w L τ : ℝ}
    {g : E3 → Bil3} {C : MetricConnection g} {T : RegularCut o R a D w}
    {P : Side T.core} (B : MetricFace C Φ μ P) (Q : Controls g Φ D L)
    (hb : T.Bounds C Φ L)
    {x y : X}

def cost (D w : ℝ) := 10*D/w

def windowSize (D w L : ℝ) := min (reach w L/4) (1/(144*cost D w*L))

theorem cost_pos (hD : 0 < D) (hw : 0 < w) : 0 < cost D w := by unfold cost; positivity

theorem window_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) :
    0 < windowSize D w L := by
  have := cost_pos hD hw
  exact lt_min (by exact div_pos (reach_pos hw hL) (by norm_num)) (by positivity)

def levelGap (T : RegularCut o R a D w) (y : X) := T.f o y - T.t

def normalHeight (T : RegularCut o R a D w) (y : X) := cost D w * R * levelGap T y

include B

omit [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] in
theorem tip (y : X) : B.F.toFlow.H (levelGap T y) (B.F.foot y) = y := by
  rw [GradientFlow.foot,B.F.toFlow.add,show levelGap T y + (T.t - T.f o y) = 0 by unfold levelGap; ring,
    B.F.toFlow.zero]

omit [ProperSpace X] [LocallyConnectedSpace X] [BorelSpace X] in
theorem vertical_speed (hD : 0 < D) {z : E3} (hz : z ∈ T.strip Φ) :
    normAt g (z,B.F.V z) ≤ cost D w * R := by
  have hq := B.F.q_positive z hz
  have hp := B.F.positive z hz
  have hR := B.scale
  have hw := B.regular
  have he := T.band _ hz
  rw [(B.F.agree z hz).eq_of_nhds,normAt,Real.sqrt_le_iff]
  refine ⟨mul_nonneg (cost_pos hD hw).le hR.le,?_⟩
  dsimp only
  rw [normalized,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← gradientSq,inv_mul_cancel₀ hp.ne',mul_one,inv_le_iff_one_le_mul₀ hp]
  have hs : 1 ≤ cost D w * T.q (Φ z) := by
    rw [cost,div_mul_eq_mul_div,le_div_iff₀ hw]
    linarith
  have h₂ := one_le_pow₀ hs (n := 2)
  rw [mul_pow,B.F.q_sq hz] at h₂
  linarith

include Q hb

theorem tube_data (hx : x ∈ frontier P.U) (hd : dist x y ≤ 3*(windowSize D w L*R)) :
    |levelGap T y| ≤ width w/2 ∧ B.F.foot y ∈ frontier P.U := by
  obtain ⟨p⟩ := Segment.exists_of_length C B.physical Q.length x y
  refine B.F.from_face B.scale B.regular Q.L_pos hb p hx (hd.trans ?_)
  have hw := reach_pos B.regular Q.L_pos
  have hd' : windowSize D w L ≤ reach w L/4 := min_le_left _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) B.scale.le

theorem level_side (hx : x ∈ frontier P.U) (hd : dist x y ≤ 3*(windowSize D w L*R)) :
    y ∈ closure P.U ↔ 0 ≤ levelGap T y := by
  obtain ⟨h₁,h₂⟩ := tube_data B Q hb hx hd
  have he := B.F.toFlow.signed_side B.regular B.scale h₂
    (show |levelGap T y| ≤ width w by linarith [width_pos B.regular])
  rwa [tip B] at he

def vertical (t : ℝ) (y : X) := B.F.toFlow.H (t*levelGap T y) (B.F.foot y)

omit Q hb [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] in
theorem vertical_cont : Continuous (Function.uncurry (vertical B)) := by
  have hm : Continuous (levelGap T) := T.cont.sub continuous_const
  exact B.F.toFlow.cont.comp
    ((continuous_fst.mul (hm.comp continuous_snd)).prodMk
      (B.F.foot_continuous.comp continuous_snd))

omit Q hb [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] in
theorem vertical_start (y : X) : vertical B 0 y = B.F.foot y := by
  rw [vertical,zero_mul,B.F.toFlow.zero]

omit Q hb [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] in
theorem vertical_tip (y : X) : vertical B 1 y = y := by
  rw [vertical,one_mul,tip B]

theorem vertical_info (hx : x ∈ frontier P.U) (hd : dist x y ≤ 3*(windowSize D w L*R))
    (hy : y ∈ closure P.U) (t : ℝ) (ht : t ∈ Icc 0 1) :
    vertical B t y ∈ closure P.U ∧ Φ.symm (vertical B t y) ∈ T.strip Φ := by
  obtain ⟨h₁,h₂⟩ := tube_data B Q hb hx hd
  have hl := (level_side B Q hb hx hd).mp hy
  have hp := mul_nonneg ht.1 hl
  have he : |t*levelGap T y| ≤ width w := by
    rw [abs_of_nonneg hp]
    exact (mul_le_of_le_one_left hl ht.2).trans
      (by linarith [le_abs_self (levelGap T y),width_pos B.regular])
  refine ⟨(B.F.toFlow.signed_side B.regular B.scale h₂ he).mpr hp,?_⟩
  apply narrow_strip B.regular
  rw [RegularCut.pull,Function.comp_apply,Φ.apply_symm_apply,vertical,
    B.F.toFlow.face_level B.regular B.scale (P.frontier_subset (T.closed B.scale) h₂) he,
    add_sub_cancel_left]
  exact he

theorem vertical_bound (hx : x ∈ frontier P.U) (hd : dist x y ≤ 3*(windowSize D w L*R))
    (hy : y ∈ closure P.U) :
    eVariationOn (fun t => vertical B t y) (Icc 0 1) ≤ ENNReal.ofReal (normalHeight T y) := by
  let p (t : ℝ) := B.F.Y.map (Φ.symm (B.F.foot y),t*levelGap T y)
  let v (t : ℝ) := levelGap T y • B.F.V (p t)
  have hl := (level_side B Q hb hx hd).mp hy
  have hp : Continuous p := B.F.Y.smooth.continuous.comp
    (show Continuous (fun t : ℝ => (Φ.symm (B.F.foot y),t*levelGap T y)) by fun_prop)
  have hc : Continuous v := (continuous_const (y := levelGap T y)).smul
    (B.F.smooth.continuous.comp hp)
  have ht (s : ℝ) : HasDerivAt p (v s) s := by
    simpa only [p,v,one_mul,Function.comp_def] using
      (B.F.Y.solve (Φ.symm (B.F.foot y)) (s*levelGap T y)).scomp s
        ((hasDerivAt_id' s).mul_const (levelGap T y))
  have he (t : ℝ) (ht' : t ∈ Icc 0 1) : normAt g (p t,v t) ≤ normalHeight T y := by
    have hs : p t ∈ T.strip Φ := by
      have hh := (vertical_info B Q hb hx hd hy _ ht').2
      change Φ.symm (Φ (p t)) ∈ _ at hh
      rwa [Φ.symm_apply_apply] at hh
    unfold v
    rw [normAt_smul hl,normalHeight,mul_comm _ (levelGap T y)]
    exact mul_le_mul_of_nonneg_left (vertical_speed B Q.D_pos hs) hl
  refine (variation_bound (p := Φ ∘ p) (u := fun t => t*normalHeight T y) ?_).trans_eq (by simp)
  intro s hs t ht' hst
  have h₁ : IndexForm.Admissible s t p v := ⟨fun t _ => ht t,hc.continuousOn⟩
  refine (B.physical.segment_length hst h₁).trans ?_
  have hi : Continuous (fun t => normAt g (p t,v t)) :=
    C.continuous_normAt.comp ((continuous_iff_continuousAt.mpr
      (fun t => (ht t).continuousAt)).prodMk hc)
  have hle := intervalIntegral.integral_mono_on hst (hi.intervalIntegrable s t (μ := volume))
    intervalIntegrable_const (fun t ht => he _ (Icc_subset_Icc hs.1 ht'.2 ht))
  simpa only [normAt,intervalIntegral.integral_const,smul_eq_mul,sub_mul] using hle

end StationaryEnds.RiemannianAppendix.Cut.Calibration
