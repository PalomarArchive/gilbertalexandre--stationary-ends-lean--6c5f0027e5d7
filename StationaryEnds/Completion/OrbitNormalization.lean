module

public import StationaryEnds.Completion.OrbitOscillation

/-! # Normalization of a stationary orbit at infinity

Normalize the upper half plane at a point of an expanding sphere.
Two-sided comparison for the Hansen pair then bounds the parameters
on a compact set. Passing to a subsequence gives a single normalization
with a power rate of decay.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Orbit

variable {v w : Scalar} {Q : MetricField} {x y : R3} {R K s d β : ℝ}

/-- The positive component of the hyperboloid lift. -/
noncomputable def height (v w : Scalar) (s d : ℝ) (x : R3) : ℝ :=
  (s^2 + v x ^ 2 + (w x - d)^2)/(4 * s * v x)

theorem height_pos (w : Scalar) (hs : 0 < s) (d : ℝ) (hx : 0 < v x) :
    0 < height v w s d x := by unfold height; positivity

theorem height_sq (w : Scalar) (hs : 0 < s) (d : ℝ) (hx : 0 < v x) :
    height v w s d x ^ 2 =
      1 / 4 + normalized v w s d 0 x ^ 2 + normalized v w s d 1 x ^ 2 := by
  rw [height,normalized_first _ _ hs,normalized_second _ _ hs]
  field_simp
  ring

theorem height_bounds (w : Scalar) (hs : 0 < s) (d : ℝ) (hx : 0 < v x) (k : Fin 2) :
    |normalized v w s d k x| ≤ height v w s d x := by
  apply le_of_sq_le_sq _ (height_pos w hs d hx).le
  rw [sq_abs,height_sq _ hs d hx]
  fin_cases k
  · change normalized v w s d 0 x ^ 2 ≤ _
    linarith [sq_nonneg (normalized v w s d 1 x)]
  · change normalized v w s d 1 x ^ 2 ≤ _
    linarith [sq_nonneg (normalized v w s d 0 x)]

theorem height_upper (w : Scalar) (hs : 0 < s) (d : ℝ) (hx : 0 < v x) :
    height v w s d x ≤ 1 + |normalized v w s d 0 x| + |normalized v w s d 1 x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [height_sq _ hs d hx]
  have hh (a b : ℝ) : 1 / 4 + a ^ 2 + b ^ 2 ≤ (1 + |a| + |b|) ^ 2 := by
    nlinarith [sq_abs a,sq_abs b,abs_nonneg a,abs_nonneg b,mul_nonneg
      (abs_nonneg a) (abs_nonneg b)]
  exact hh _ _

/-- Uniform relative bounds for every normalization, including those
far from either of the two orbit values. -/
theorem height_ratio (hs : 0 < s) (d : ℝ) (hx : 0 < v x)
    (hv : |v y - v x| ≤ 1/2 * v x) (hw : |w y - w x| ≤ 1/2 * v x) :
    height v w s d y ≤ 8 * height v w s d x := by
  have hy : 0 < v y := by linarith [(abs_le.mp hv).1]
  have h1 : v y ^ 2 ≤ 9/4 * v x ^ 2 := by
    nlinarith [(abs_le.mp hv).2]
  have h2 : (w y-d)^2 ≤ v x ^ 2 / 2 + 2 * (w x-d)^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at ht
    nlinarith [sq_nonneg (w y - w x - (w x - d))]
  have h3 : s^2 + v y^2 + (w y - d)^2 ≤ 4 * (s^2 + v x^2 + (w x - d)^2) := by
    nlinarith [sq_nonneg (w x - d)]
  rw [height,height,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 4 * (s^2 + v x^2 + (w x - d)^2) * (4*s*(2*v y)) := by
      gcongr
      linarith [(abs_le.mp hv).1]
    _ = _ := by ring

private theorem height_compact (hs : 0 < s) (hx : 0 < v x)
    (h : height v w s d x ≤ 4) :
    (s,d) ∈ Icc (v x / 16) (16 * v x) ×ˢ Icc (w x - 16 * v x) (w x + 16 * v x) := by
  rw [height,div_le_iff₀ (by positivity)] at h
  have hv : v x ≤ 16*s := by
    apply le_of_mul_le_mul_left _ hx
    nlinarith [sq_nonneg (w x-d)]
  have ht : s ≤ 16*v x := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith [sq_nonneg (w x-d)]
  have hd : |w x - d| ≤ 16*v x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right ht hx.le]
  exact ⟨⟨show v x / 16 ≤ s by linarith,ht⟩,
    ⟨show w x - 16*v x ≤ d by linarith [(abs_le.mp hd).2],
      show d ≤ w x + 16*v x by linarith [(abs_le.mp hd).1]⟩⟩

structure Anchor (Q : MetricField) (v w : Scalar) (β R : ℝ) (x : R3) : Prop where
  pos : 0 < R
  outer : R ≤ ‖x‖
  small : weight β x ≤ R^(-β) / 64
  near : ∀ y : R3, R ≤ ‖y‖ → Bernstein.Near (fun i j z => (Q z)⁻¹ i j) y
  stationary : ∀ y : R3, R ≤ ‖y‖ → StationaryAt Q v w y
  barrier : ∀ y : R3, R ≤ ‖y‖ → Barrier Q (weight β) y
  inner : ∀ s : ℝ, 0 < s → ∀ d : ℝ, ∀ y : R3, ‖y‖ = R →
    height v w s d y ≤ 8 * height v w s d x

private theorem anchor_exists (h : FlatChart Q)
    (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hp : 0 < β) (hb : β < 1) : ∃ R x, Anchor Q v w β R x := by
  obtain ⟨A,hA,ha⟩ := ADM.eventually_iff.mp
    (h.near_inverse.and (ho.and (weight.admissible h hp hb)))
  obtain ⟨K,hK,hk⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop hp).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num)))).exists
  obtain ⟨R,hR,hv,hr⟩ := ((eventually_gt_atTop A).and
    (oscillation h ho hK (show (0:ℝ) < 1/2 by norm_num))).exists
  have h0 := hA.trans hR
  have h1 := zero_lt_one.trans_le hK
  have hn := norm_axis (show 0 ≤ K*R by positivity)
  refine ⟨R,axis (K*R),h0,?_,?_,fun y hy => (ha y (hR.trans_le hy)).1,
    fun y hy => (ha y (hR.trans_le hy)).2.1,
    fun y hy => (ha y (hR.trans_le hy)).2.2,
    fun s hs d y hy => height_ratio hs d hv (hr y hy).1 (hr y hy).2⟩
  · rw [hn]
    exact le_mul_of_one_le_left h0.le hK
  · rw [weight,hn,Real.mul_rpow h1.le h0.le]
    exact (mul_le_mul_of_nonneg_right hk.le (Real.rpow_nonneg h0.le _)).trans
      (le_of_eq (by ring))

namespace Anchor

variable (a : Anchor Q v w β R x)
include a

private theorem compare {T ε : ℝ} (hs : 0 < s) (he : 0 ≤ ε)
    (ho : ∀ y : R3, ‖y‖ = T → ∀ k, |normalized v w s d k y| ≤ ε)
    (hy : R ≤ ‖y‖) (ht : ‖y‖ ≤ T) (k : Fin 2) :
    |normalized v w s d k y| ≤
      ε + (8 * height v w s d x / R^(-β)) * weight β y := by
  have hh := height_pos w hs d (a.stationary x a.outer).lapse
  have hR := a.pos
  apply compare_annulus (Q:=Q) (R:=T) (r:=R)
    (show 0 < 8 * height v w s d x / R^(-β) by positivity) he a.near
    (fun y hy => (a.stationary y hy).normalized_absorbing hs d k)
    a.barrier _ (fun y hy => ho y hy k) hy ht
  intro z hz
  rw [weight,hz,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  exact (height_bounds w hs d (a.stationary z hz.ge).lapse k).trans (a.inner s hs d z hz)

private theorem bound {T : ℝ} (hs : 0 < s)
    (ho : ∀ y : R3, ‖y‖ = T → ∀ k, |normalized v w s d k y| ≤ 1)
    (ht : ‖x‖ ≤ T) : height v w s d x ≤ 4 := by
  have hh := height_pos w hs d (a.stationary x a.outer).lapse
  have hR := a.pos
  have hc (k : Fin 2) : |normalized v w s d k x| ≤ 1 + height v w s d x / 8 := by
    apply (a.compare hs zero_le_one ho a.outer ht k).trans
    gcongr
    calc
      _ ≤ 8 * height v w s d x / R ^ (-β) * (R ^ (-β) / 64) :=
        mul_le_mul_of_nonneg_left a.small (by positivity)
      _ = _ := by
        have hn := Real.rpow_pos_of_pos hR (-β)
        field_simp
        norm_num
  linarith [hc 0,hc 1,height_upper w hs d (a.stationary x a.outer).lapse]

private theorem bounded (h : FlatChart Q)
    (ho : ∀ᶠ y in ADM.infinity, StationaryAt Q v w y) :
    ∀ᶠ T : ℝ in atTop, 0 < v (axis T) ∧ height v w (v (axis T)) (w (axis T)) x ≤ 4 := by
  filter_upwards [outer_small h ho (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop ‖x‖] with T hT ht
  exact ⟨hT.1,a.bound hT.1 hT.2 ht⟩

private theorem subsequence (h : FlatChart Q)
    (ho : ∀ᶠ y in ADM.infinity, StationaryAt Q v w y) :
    ∃ s d : ℝ, 0 < s ∧ ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      Tendsto (fun n => v (axis (T n))) atTop (𝓝 s) ∧
      Tendsto (fun n => w (axis (T n))) atTop (𝓝 d) := by
  have hp := (a.stationary x a.outer).lapse
  let F := fun n : ℕ => (v (axis (n:ℝ)),w (axis (n:ℝ)))
  have he : ∀ᶠ n in atTop, F n ∈ Icc (v x / 16) (16 * v x) ×ˢ
      Icc (w x - 16 * v x) (w x + 16 * v x) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (a.bounded h ho)]
      with n hn using height_compact hn.1 hp hn.2
  obtain ⟨p,hp',φ,hφ,ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' he.frequently
  exact ⟨p.1,p.2,lt_of_lt_of_le (by positivity : 0 < v x / 16) hp'.1.1,
    fun n => (φ n:ℝ),tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop,(continuous_fst.tendsto p).comp ht,
    (continuous_snd.tendsto p).comp ht⟩

omit a in
private theorem normalized_limit {S D : ℕ → ℝ} (hs : 0 < s)
    (hS : Tendsto S atTop (𝓝 s)) (hD : Tendsto D atTop (𝓝 d))
    (hy : 0 < v y) (k : Fin 2) :
    Tendsto (fun n => normalized v w (S n) (D n) k y) atTop (𝓝 (normalized v w s d k y)) := by
  have hv := (hS.inv₀ hs.ne').mul_const (v y)
  have hw := (hS.inv₀ hs.ne').mul (hD.const_sub (w y))
  fin_cases k
  · exact (((hv.pow 2).const_sub 1).sub (hw.pow 2)).div
      (hv.const_mul 4) (by positivity)
  · exact hw.div (hv.const_mul 2) (by positivity)

private theorem normalized_decay (h : FlatChart Q)
    (ho : ∀ᶠ y in ADM.infinity, StationaryAt Q v w y) :
    ∃ s d : ℝ, 0 < s ∧ ∀ k, Growth cartesian (-β) (normalized v w s d k) := by
  obtain ⟨s,d,hs,T,hT,hS,hD⟩ := a.subsequence h ho
  have hR := a.pos
  have hp := Real.rpow_pos_of_pos hR (-β)
  refine ⟨s,d,hs,fun k => ⟨32 / R^(-β),by positivity,?_⟩⟩
  filter_upwards [ADM.eventually_gt R] with y hy
  change ‖normalized v w s d k y‖ ≤ 32 / R^(-β) * weight β y
  have h0 := (a.stationary y hy.le).lapse
  rw [Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε he => ?_
  rw [add_comm]
  apply le_of_tendsto (normalized_limit (w:=w) hs hS hD h0 k).abs
  filter_upwards [hT.eventually (outer_small h ho he),hT.eventually (a.bounded h ho),
    hT.eventually (eventually_ge_atTop ‖y‖)] with n hn hc ht
  refine (a.compare hn.1 he.le hn.2 hy.le ht k).trans ?_
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith [hc.2]) hp.le)
    (weight.positive β (norm_pos_iff.mp (hR.trans hy))).le

end Anchor

/-- The norm approaches a positive constant and the twist a finite
constant in the sense of the normalized Hansen pair. -/
theorem normalization (h : FlatChart Q)
    (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hp : 0 < β) (hb : β < 1) :
    ∃ s d : ℝ, 0 < s ∧ ∀ k, Growth cartesian (-β) (normalized v w s d k) := by
  obtain ⟨_,_,ha⟩ := anchor_exists h ho hp hb
  exact ha.normalized_decay h ho

theorem limits_of_decay (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hp : 0 < β) (hz : ∀ k, Growth cartesian (-β) (hansenPair v w k)) :
    Tendsto v ADM.infinity (𝓝 1) ∧ Tendsto w ADM.infinity (𝓝 0) := by
  let Z := hansenPair v w
  have ht (k) : Tendsto (Z k) ADM.infinity (𝓝 0) := (hz k).tendsToZero (neg_lt_zero.mpr hp)
  have hc : Tendsto (fun x => ernstChi (Z 0 x) (Z 1 x)) ADM.infinity (𝓝 (1/2)) := by
    have hh := ((((ht 0).pow 2).const_add (1/4)).add ((ht 1).pow 2)).sqrt
    have he : Real.sqrt ((1:ℝ)/4 + 0^2 + 0^2) = 1/2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [he] at hh
    exact hh
  have hv : Tendsto (fun x => ernstV (Z 0 x) (Z 1 x)) ADM.infinity (𝓝 1) := by
    have hh := (((hc.add (ht 0)).const_mul 2).inv₀ (by norm_num))
    rw [show (2 * ((1:ℝ)/2 + 0))⁻¹ = 1 by norm_num] at hh
    exact hh
  have hw : Tendsto (fun x => ernstOmega (Z 0 x) (Z 1 x)) ADM.infinity (𝓝 0) := by
    simpa only [ernstOmega,mul_zero] using (hv.const_mul 2).mul (ht 1)
  exact ⟨hv.congr' (ho.mono fun x hx => (hansen_inverse hx.lapse (w x)).1),
    hw.congr' (ho.mono fun x hx => (hansen_inverse hx.lapse (w x)).2)⟩

/-- The limiting lapse is strictly positive, without any asymptotic
normalization hypothesis on the original orbit fields. -/
theorem limits (h : FlatChart Q) (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    (hp : 0 < β) (hb : β < 1) :
    ∃ s d : ℝ, 0 < s ∧ Tendsto v ADM.infinity (𝓝 s) ∧ Tendsto w ADM.infinity (𝓝 d) ∧
      ∀ k, Growth cartesian (-β) (normalized v w s d k) := by
  obtain ⟨s,d,hs,hz⟩ := normalization h ho hp hb
  obtain ⟨h1,h2⟩ := limits_of_decay (ho.mono fun _ hx => hx.normalize hs d) hp hz
  have hv := h1.const_mul s
  have hw := (h2.const_mul s).add_const d
  simp only [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,mul_one,mul_zero,zero_add,
    sub_add_cancel] at hv hw
  exact ⟨s,d,hs,hv,hw,hz⟩

end Orbit

end StationaryEnds.Completion.Coupled.Ernst
