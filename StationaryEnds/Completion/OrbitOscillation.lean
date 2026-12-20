module

public import StationaryEnds.Completion.StationaryOrbit

/-! # Oscillation of the norm and twist over large annuli

The coordinate derivative estimates hold relative to the norm of the
Killing field. A maximum on each of two non-obtuse chords gives relative
oscillation without a prescribed normalization at infinity.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Orbit

variable {v w : Scalar} {Q : MetricField} {x y : R3} {R K δ : ℝ}

/-- The fixed ray used to normalize the orbit equations. -/
noncomputable def axis (R : ℝ) : R3 := R • ev 0

theorem norm_axis (hR : 0 ≤ R) : ‖axis R‖ = R := by
  rw [axis,norm_smul,norm_ev,mul_one,Real.norm_of_nonneg hR]

theorem axis_tendsto : Tendsto axis atTop ADM.infinity := by
  rw [ADM.infinity,tendsto_comap_iff]
  exact tendsto_id.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ hR => (norm_axis hR).symm)

theorem chord (hR : 0 < R) (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖)
    (hxy : 0 ≤ ⟪x,y⟫) {z : R3} (hz : z ∈ segment ℝ x y) : R / 2 ≤ ‖z‖ := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
  have h1 : (s * R)^2 ≤ (s * ‖x‖)^2 := by gcongr
  have h2 : (t * R)^2 ≤ (t * ‖y‖)^2 := by gcongr
  have h3 : 0 ≤ s * (t * ⟪x,y⟫) := by positivity
  nlinarith [sq_nonneg (s*R - t*R),congrArg (fun u : ℝ => (u*R)^2) hst]

private structure Control (v w : Scalar) (R K δ : ℝ) : Prop where
  radius : 0 < R
  factor : 1 ≤ K
  small : δ ∈ Ioc 0 1
  pos : ∀ z : R3, R / 2 ≤ ‖z‖ → 0 < v z
  first : ∀ z : R3, R / 2 ≤ ‖z‖ →
    DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖ ≤ δ * v z / (4*K*R)
  second : ∀ z : R3, R / 2 ≤ ‖z‖ →
    DifferentiableAt ℝ w z ∧ ‖fderiv ℝ w z‖ ≤ δ * v z / (4*K*R)

private theorem Control.chord_bound (h : Control v w R K δ)
    (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ K*R) (hy : R ≤ ‖y‖) (hy' : ‖y‖ ≤ K*R)
    (hxy : 0 ≤ ⟪x,y⟫) :
    |v y - v x| ≤ δ * v x ∧ |w y - w x| ≤ δ * v x := by
  have hR := h.radius
  have hK := zero_lt_one.trans_le h.factor
  have hδ := h.small.1
  have hS : ∀ z ∈ segment ℝ x y, R/2 ≤ ‖z‖ := fun _ hz => chord hR hx hy hxy hz
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨a,ha,hm⟩ := hcomp.exists_isMaxOn ⟨x,left_mem_segment _ _ _⟩
    (show ContinuousOn v (segment ℝ x y) from fun z hz =>
      (h.first z (hS z hz)).1.continuousAt.continuousWithinAt)
  have hp := h.pos a (hS a ha)
  have hb {f : Scalar} (hf : ∀ z : R3, R / 2 ≤ ‖z‖ →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ δ * v z / (4*K*R))
      (b : R3) (hb : b ∈ segment ℝ x y) : |f b - f x| ≤ δ * v a / 2 := by
    have hm' (z) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ f z‖ ≤ δ * v a / (4*K*R) := by
      refine (hf z (hS z hz)).2.trans ?_
      gcongr
      exact hm hz
    have hd := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z (hS z hz)).1) hm' (left_mem_segment _ _ _) hb
    rw [Real.norm_eq_abs] at hd
    have hball : ‖b‖ ≤ K*R := mem_closedBall_zero_iff.mp
      ((convex_closedBall (0:R3) (K*R)).segment_subset
        (mem_closedBall_zero_iff.mpr hx') (mem_closedBall_zero_iff.mpr hy') hb)
    calc
      _ ≤ _ := hd
      _ ≤ δ * v a / (4*K*R) * (2*K*R) := by
        gcongr
        linarith [norm_sub_le b x]
      _ = _ := by field_simp; norm_num
  have hma : v a / 2 ≤ v x := by
    have hh := le_abs_self (v a - v x)
    linarith [hb h.first a ha,mul_le_of_le_one_left hp.le h.small.2]
  have hc : δ * v a / 2 ≤ δ * v x := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hma hδ.le
  exact ⟨(hb h.first y (right_mem_segment _ _ _)).trans hc,
    (hb h.second y (right_mem_segment _ _ _)).trans hc⟩

private theorem Control.on_sphere (h : Control v w R K δ)
    (hy : ‖y‖ = R) :
    |v y - v (axis (K*R))| ≤ 3*δ * v (axis (K*R)) ∧
      |w y - w (axis (K*R))| ≤ 3*δ * v (axis (K*R)) := by
  have hR := h.radius
  have hK := zero_lt_one.trans_le h.factor
  have hδ := h.small.1
  have hKR : R ≤ K * R := le_mul_of_one_le_left hR.le h.factor
  let a := axis (K*R)
  have ha : ‖a‖ = K*R := norm_axis (by positivity)
  have hpos := h.pos a (by rw [ha]; linarith)
  have hb : ∃ b : R3, ‖b‖ = R ∧ 0 ≤ ⟪a,b⟫ ∧ 0 ≤ ⟪b,y⟫ := by
    let z := R • ev 1
    have hz : ‖z‖ = R := by
      rw [norm_smul,norm_ev,mul_one,Real.norm_of_nonneg hR.le]
    have haz : ⟪a,z⟫ = 0 := by
      rw [show z = R • ev 1 from rfl,real_inner_smul_right,inner_ev_right]
      simp [a,axis,ev]
    rcases le_total (0:ℝ) ⟪z,y⟫ with he|he
    · exact ⟨z,hz,haz.ge,he⟩
    · exact ⟨-z,by rw [norm_neg,hz],by rw [inner_neg_right,haz]; simp,
        by rw [inner_neg_left]; exact neg_nonneg.mpr he⟩
  obtain ⟨b,hb,h1,h2⟩ := hb
  have h₁ := h.chord_bound (hKR.trans ha.ge) ha.le hb.ge (hb.le.trans hKR) h1
  have h₂ := h.chord_bound hb.ge (hb.le.trans hKR) hy.ge (hy.le.trans hKR) h2
  have hb' : v b ≤ 2 * v a := by
    linarith [(abs_le.mp h₁.1).2,mul_le_of_le_one_left hpos.le h.small.2]
  have aux (f : Scalar) (h₃ : |f b - f a| ≤ δ * v a) (h₄ : |f y - f b| ≤ δ * v b) :
      |f y - f a| ≤ 3 * δ * v a := by
    apply (abs_sub_le _ (f b) _).trans
    linarith [mul_le_mul_of_nonneg_left hb' hδ.le]
  exact ⟨aux v h₁.1 h₂.1,aux w h₁.2 h₂.2⟩

private theorem control_at_top (h : FlatChart Q)
    (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hK : 1 ≤ K) (hδ : δ ∈ Ioc 0 1) :
    ∀ᶠ R : ℝ in atTop, Control v w R K δ := by
  have hp := zero_lt_one.trans_le hK
  have hd := hδ.1
  obtain ⟨A,hA,ha⟩ := ADM.eventually_iff.mp
    (ho.and (h.small_gradient ho (show 0 < δ/(8*K) by positivity)))
  filter_upwards [eventually_gt_atTop (2*A)] with R hR
  have hR' : 0 < R := by linarith
  have h0 (z : R3) (hz : R/2 ≤ ‖z‖) := ha z (by linarith)
  have hb (z : R3) (hz : R/2 ≤ ‖z‖) (t : ℝ) (ht : 0 ≤ t)
      (he : ‖z‖ * t ≤ δ/(8*K) * v z) : t ≤ δ * v z / (4*K*R) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    nlinarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ 8*K*t by positivity)]
  refine ⟨hR',hK,hδ,fun z hz => (h0 z hz).1.lapse,?_,?_⟩
  · exact fun z hz => ⟨Bernstein.diff (h0 z hz).1.norm,
      hb z hz _ (norm_nonneg _) (h0 z hz).2.1⟩
  · exact fun z hz => ⟨Bernstein.diff (h0 z hz).1.potential,
      hb z hz _ (norm_nonneg _) (h0 z hz).2.2⟩

theorem oscillation (h : FlatChart Q) (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < v (axis (K*R)) ∧ ∀ y : R3, ‖y‖ = R →
      |v y - v (axis (K*R))| ≤ ε * v (axis (K*R)) ∧
      |w y - w (axis (K*R))| ≤ ε * v (axis (K*R)) := by
  let δ := min (ε/3) 1
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨by unfold δ; positivity,min_le_right _ _⟩
  filter_upwards [control_at_top h ho hK hd] with R hR
  have hp := hR.radius
  have hk := zero_lt_one.trans_le hK
  have hv : 0 < v (axis (K*R)) := hR.pos _ (by
    rw [norm_axis (by positivity)]
    linarith [le_mul_of_one_le_left hp.le hK])
  refine ⟨hv,fun y hy => ?_⟩
  have hc : 3*δ * v (axis (K*R)) ≤ ε * v (axis (K*R)) :=
    mul_le_mul_of_nonneg_right (by unfold δ; linarith [min_le_left (ε/3) 1]) hv.le
  exact ⟨(hR.on_sphere hy).1.trans hc,(hR.on_sphere hy).2.trans hc⟩

theorem normalized_first (v w : Scalar) {s : ℝ} (hs : 0 < s) (d : ℝ) (x : R3) :
    normalized v w s d 0 x = (s^2 - v x^2 - (w x-d)^2)/(4 * s * v x) := by
  change (1 - (s⁻¹ * v x)^2 - (s⁻¹ * (w x - d))^2) / (4 * (s⁻¹ * v x)) = _
  by_cases h : v x = 0
  · simp [h]
  · field_simp

theorem normalized_second (v w : Scalar) {s : ℝ} (hs : 0 < s) (d : ℝ) (x : R3) :
    normalized v w s d 1 x = (w x-d)/(2 * v x) := by
  change (s⁻¹ * (w x-d))/(2 * (s⁻¹ * v x)) = _
  by_cases h : v x = 0
  · simp [h]
  · field_simp

private theorem close (v w : Scalar) {s d : ℝ} (hs : 0 < s)
    (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hv : |v x - s| ≤ δ * s)
    (hw : |w x - d| ≤ δ * s) (k : Fin 2) : |normalized v w s d k x| ≤ 2*δ := by
  have hδ := hd.1
  have ht : δ * s ≤ s / 2 := by linarith [mul_le_mul_of_nonneg_right hd.2 hs.le]
  have h₁ : s/2 ≤ v x := by linarith [(abs_le.mp hv).1]
  have h₂ : v x ≤ 3*s/2 := by linarith [(abs_le.mp hv).2]
  have hp : 0 < v x := by linarith
  fin_cases k
  · rw [show (⟨0,by decide⟩ : Fin 2) = 0 by rfl,normalized_first _ _ hs,abs_div,
      abs_of_pos (show 0 < 4*s*v x by positivity),div_le_iff₀ (by positivity)]
    have h₃ : |s^2 - v x^2| ≤ δ * s * (s + v x) := by
      rw [sq_sub_sq,abs_mul,abs_sub_comm,abs_of_pos (show 0 < s + v x by positivity)]
      rw [mul_comm (s + v x)]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    have h₄ : |(w x-d)^2| ≤ δ*s * (s/2) := by
      rw [abs_pow,sq]
      exact mul_le_mul hw (hw.trans ht) (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans ((add_le_add h₃ h₄).trans
      (by nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ δ*s by positivity)]))
  · change |normalized v w s d 1 x| ≤ _
    rw [normalized_second _ _ hs,abs_div,abs_of_pos (show 0 < 2*v x by positivity),
      div_le_iff₀ (by positivity)]
    exact hw.trans (by nlinarith)

/-- Normalizing at a point of the outer sphere makes the Hansen pair
uniformly small on that whole sphere. -/
theorem outer_small (h : FlatChart Q) (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < v (axis R) ∧ ∀ y : R3, ‖y‖ = R → ∀ k,
      |normalized v w (v (axis R)) (w (axis R)) k y| ≤ ε := by
  let δ := min (ε/2) (1/2)
  have hd : δ ∈ Ioc (0:ℝ) (1/2) := ⟨by unfold δ; positivity,min_le_right _ _⟩
  have ha := oscillation h ho (K:=1) le_rfl hd.1
  simp only [one_mul] at ha
  filter_upwards [ha] with R hR
  refine ⟨hR.1,fun y hy k => ?_⟩
  exact (close _ _ hR.1 hd (hR.2 y hy).1 (hR.2 y hy).2 k).trans
    (by unfold δ; linarith [min_le_left (ε/2) (1/2)])

end Orbit

end StationaryEnds.Completion.Coupled.Ernst
