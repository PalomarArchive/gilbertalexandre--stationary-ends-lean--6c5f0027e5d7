module

public import StationaryEnds.Completion.MaximumOnAnnulus
public import StationaryEnds.Completion.DirichletRadial

/-! # Superharmonic barriers on an asymptotically Euclidean chart

For every exponent strictly between zero and one, the corresponding
inverse power of the radius works on a sufficiently remote exterior.
Faster metric decay permits a correction of the reciprocal radius.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The inverse power of the Euclidean distance in physical coordinates. -/
noncomputable def weight (β : ℝ) (x : R3) : ℝ := ‖x‖ ^ (-β)

namespace weight

variable {x : R3} {Q : MetricField}

theorem smooth (β : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (weight β) x :=
  (contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem positive (β : ℝ) (hx : x ≠ 0) : 0 < weight β x :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _

theorem add_two (β : ℝ) (hx : x ≠ 0) : weight (β+2) x = weight β x / ‖x‖ ^ 2 := by
  rw [weight,weight,neg_add_rev,add_comm,← sub_eq_add_neg,
    Real.rpow_sub (norm_pos_iff.mpr hx), Real.rpow_two]


theorem first (β : ℝ) (hx : x ≠ 0) (i : Fin 3) :
    dd i (weight β) x = -β * weight (β+2) x * x i := by
  have hn := norm_pos_iff.mpr hx
  have h := Real.hasDerivAt_rpow_const (x:=‖x‖) (p:= -β) (.inl hn.ne')
  change dd i (fun y : R3 => ‖y‖ ^ (-β)) x = _
  rw [dd_comp h.differentiableAt (Green.hasFDerivAt_radius hx).differentiableAt,
    h.deriv, dd, (Green.hasFDerivAt_radius hx).fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,inner_ev_right]
  rw [Real.rpow_sub hn,Real.rpow_one,add_two β hx,weight]
  field_simp

theorem second (β : ℝ) (hx : x ≠ 0) (i j : Fin 3) :
    dd i (dd j (weight β)) x =
      β * weight (β+2) x * ((β+2) * (x i / ‖x‖) * (x j / ‖x‖) - kd i j) := by
  have he : dd j (weight β) =ᶠ[𝓝 x] fun y => -β * weight (β+2) y * cproj j y :=
    (eventually_ne_nhds hx).mono fun _ hy => first β hy j
  have hd := Bernstein.diff (smooth (β+2) hx)
  have h1 : dd i (fun y => -β * weight (β+2) y) x = -β * dd i (weight (β+2)) x := by
    rw [dd,fderiv_const_mul hd,smul_apply,smul_eq_mul]
    rfl
  have h2 : dd i (cproj j) x = kd i j := by
    change dd i (fun y : R3 => y j) x = _
    simpa using dd_coord 0 1 i j x
  rw [Bernstein.dd_eq he,dd_mul (hd.const_mul _) (cproj j).differentiableAt,h1,h2,
    first (β+2) hx i, add_two (β+2) hx,cproj_apply]
  have hn := norm_pos_iff.mpr hx
  field_simp
  ring

noncomputable def angularTerm (β : ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  (β+2) * (x i / ‖x‖) * (x j / ‖x‖) - kd i j

noncomputable def bracket (Q : MetricField) (β : ℝ) (x : R3) : ℝ :=
  ∑ i, ∑ j, (Q x)⁻¹ i j * (angularTerm β i j x +
    ∑ k, connection Q (fun y => (Q y)⁻¹) k i j x * x k)

theorem laplacian (Q : MetricField) (β : ℝ) (hx : x ≠ 0) :
    metricLapl Q (fun y => (Q y)⁻¹) (weight β) x =
      β * weight (β+2) x * bracket Q β x := by
  rw [metricLapl,bracket,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ k, connection Q (fun y => (Q y)⁻¹) k i j x * dd k (weight β) x) =
      -β * weight (β+2) x * (∑ k, connection Q (fun y => (Q y)⁻¹) k i j x * x k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [first β hx k]
    ring
  rw [second β hx,he,angularTerm]
  ring

private theorem euclidean (β : ℝ) (hx : x ≠ 0) :
    (∑ i, ∑ j, (1:Mat3) i j * angularTerm β i j x) = β - 1 := by
  have hn := norm_pos_iff.mpr hx
  simp [Matrix.one_apply,ite_mul,angularTerm,kd,Finset.sum_sub_distrib]
  simp only [mul_assoc,← Finset.mul_sum,← sq,div_pow,← Finset.sum_div,
    ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero 2 hn.ne'),mul_one]
  ring

private theorem coord_bound (x : R3) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs,← cproj_apply]
  exact ((cproj k).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_cproj_le _))

private theorem bound_angular (β : ℝ) (i j : Fin 3) (x : R3) :
    |angularTerm β i j x| ≤ |β+2| + 1 := by
  have h (k : Fin 3) : |x k / ‖x‖| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (norm_nonneg x)]
    exact div_le_one_of_le₀ (coord_bound _ _) (norm_nonneg _)
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (h j)).trans
      (mul_le_of_le_one_right (by positivity) (h i))
  · unfold kd
    split <;> simp

private theorem scale_coord {n : ℕ} {f : Scalar} (hf : Small (n+1) f) (k : Fin 3) :
    Small n (fun x => f x * x k) := by
  have hc := (show Tendsto _ _ _ from hf).norm
  rw [norm_zero] at hc
  apply squeeze_zero_norm' _ hc
  filter_upwards with y
  rw [pow_succ,mul_right_comm (‖y‖ ^ n) ‖y‖ (f y),← mul_assoc,norm_mul,
    norm_mul (‖y‖ ^ n * f y) ‖y‖,norm_norm, Real.norm_eq_abs (y k)]
  exact mul_le_mul_of_nonneg_left (coord_bound y k) (norm_nonneg _)

private theorem scale_angular {n : ℕ} {f : Scalar} (hf : Small n f)
    (β : ℝ) (i j : Fin 3) : Small n (fun x => f x * angularTerm β i j x) := by
  have hc := (show Tendsto _ _ _ from hf).norm.mul_const (|β+2|+1)
  rw [norm_zero,zero_mul] at hc
  apply squeeze_zero_norm' _ hc
  filter_upwards with x
  rw [← mul_assoc,norm_mul,Real.norm_eq_abs (angularTerm _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (bound_angular _ _ _ x) (norm_nonneg _)

theorem error (h : FlatChart Q) {n : ℕ}
    (hi : ∀ i j, Small n (fun x => (Q x)⁻¹ i j - (1:Mat3) i j))
    (hc : ∀ k i j, Small (n+1) (connection Q (fun y => (Q y)⁻¹) k i j)) (β : ℝ) :
    Small n (fun x => bracket Q β x - (β - 1)) := by
  have ht (i j : Fin 3) : Small n (fun x =>
      ((Q x)⁻¹ i j - (1:Mat3) i j) * angularTerm β i j x +
        (Q x)⁻¹ i j * ∑ k, connection Q (fun y => (Q y)⁻¹) k i j x * x k) :=
    (scale_angular (hi i j) β i j).add
      ((Small.sum (fun k => scale_coord (hc k i j) k)).mul_left (h.inverse_tends i j))
  apply (Small.sum (fun i => Small.sum (ht i))).congr
  filter_upwards [ADM.eventually_gt 0] with x hx
  rw [bracket,← euclidean β (norm_pos_iff.mp hx),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem limit (h : FlatChart Q) (β : ℝ) :
    Tendsto (bracket Q β) ADM.infinity (𝓝 (β - 1)) := by
  have hi (i j : Fin 3) : Small 0 (fun x => (Q x)⁻¹ i j - (1:Mat3) i j) := by
    simpa [Small] using (h.inverse_tends i j).sub_const ((1:Mat3) i j)
  have he := error h hi h.connection_small β
  unfold Small at he
  simpa using he.add_const (β-1)

/-- An exterior barrier for every exponent strictly between zero and one. -/
theorem admissible (h : FlatChart Q) {β : ℝ} (hp : 0 < β) (hs : β < 1) :
    ∀ᶠ x in ADM.infinity, Barrier Q (weight β) x := by
  filter_upwards [ADM.eventually_gt 0,(limit h β).eventually
    (gt_mem_nhds (sub_neg.mpr hs))] with x hx hβ
  have hn := norm_pos_iff.mp hx
  refine ⟨smooth β hn,positive β hn,?_⟩
  rw [laplacian Q β hn]
  exact mul_neg_of_pos_of_neg (mul_pos hp (positive _ hn)) hβ

private theorem small_of_growth {f : Scalar} {p : ℝ} {n : ℕ}
    (hf : Growth cartesian p f) (h : (n:ℝ) + p < 0) : Small n f := by
  apply Growth.tendsToZero (S:=cartesian) _ h
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,ADM.eventually_gt 0] with x hx hpos
  change ‖‖x‖ ^ n * f x‖ ≤ C * ‖x‖ ^ ((n:ℝ)+p)
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n),Real.rpow_add hpos,
    Real.rpow_natCast,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- The rate required for the improved comparison. -/
def Improved (Q : MetricField) : Prop :=
  ∀ i j, Completion.Estimate cartesian 1 (-(3/2)) (fun x => Q x i j - (1:Mat3) i j)

theorem inverse_improved (h : FlatChart Q) (hf : Improved Q) (i j : Fin 3) :
    Small 1 (fun x => (Q x)⁻¹ i j - (1:Mat3) i j) := by
  have hc (k : Fin 3) : Small 1 (fun x => (1:Mat3) k j - Q x k j) := by
    simpa only [neg_sub] using
      (small_of_growth (n:=1) (hf k j).growth (by norm_num)).neg
  apply (Small.sum (fun k => (hc k).mul_left (h.inverse_tends i k))).congr
  filter_upwards [h.positive] with x hx
  have he : (Q x)⁻¹ * (1 - Q x) = (Q x)⁻¹ - 1 := by
    rw [mul_sub,mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')]
  exact congrArg (fun A : Mat3 => A i j) he

theorem connection_improved (h : FlatChart Q) (hf : Improved Q) (k i j : Fin 3) :
    Small 2 (connection Q (fun y => (Q y)⁻¹) k i j) := by
  have hc (a b c : Fin 3) : Small 2 (metricD Q a b c) := by
    apply small_of_growth (p:=-(3/2)-1) _ (by norm_num)
    obtain ⟨C,hC,hb⟩ := (hf b c).derivative.growth
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with x hx
    rw [fderiv_sub_const] at hx
    rw [metricD,dd]
    exact ((fderiv ℝ (fun y => Q y b c) x).le_opNorm (ev a)).trans
      (by rw [norm_ev,mul_one]; exact hx)
  unfold connection
  apply Small.const_mul
  apply Small.sum
  intro a
  exact (((hc i a j).add (hc j a i)).sub (hc a i j)).mul_left (h.inverse_tends k a)

private theorem step (β : ℝ) (hx : x ≠ 0) : weight (β+1) x = weight β x / ‖x‖ := by
  rw [weight,weight,neg_add_rev,add_comm,← sub_eq_add_neg,
    Real.rpow_sub (norm_pos_iff.mpr hx),Real.rpow_one]

noncomputable def corrected (x : R3) : ℝ := weight 1 x - weight 2 x

/-- At the critical exponent the second term has a strictly negative
Laplacian which absorbs the metric error. -/
theorem corrected_admissible (h : FlatChart Q) (hf : Improved Q) :
    ∀ᶠ x in ADM.infinity, Barrier Q corrected x := by
  have he := error h (inverse_improved h hf) (connection_improved h hf) 1
  have h1 : Tendsto (fun x => ‖x‖ * bracket Q 1 x) ADM.infinity (𝓝 0) := by
    simpa only [Small,pow_one,sub_self,sub_zero] using he
  have h2 := h1.sub ((limit h 2).const_mul 2)
  filter_upwards [ADM.eventually_gt 1,h2.eventually (gt_mem_nhds
    (show (0:ℝ) - 2 * (2 - 1) < 0 by norm_num))] with x hx hh
  have hn := zero_lt_one.trans hx
  have h0 := norm_pos_iff.mp hn
  refine ⟨(smooth 1 h0).sub (smooth 2 h0),?_,?_⟩
  · rw [corrected,sub_pos,show (2:ℝ) = 1+1 by norm_num,step 1 h0]
    exact div_lt_self (positive 1 h0) hx
  · have heq : metricLapl Q (fun x => (Q x)⁻¹) corrected x =
        metricLapl Q (fun x => (Q x)⁻¹) (weight 1) x -
          metricLapl Q (fun x => (Q x)⁻¹) (weight 2) x := by
      unfold corrected
      simpa only [one_mul] using metricLapl_linear Q (fun x => (Q x)⁻¹) 1 1
        (smooth 1 h0) (smooth 2 h0)
    have hid : weight (1 + 2) x = weight (2 + 2) x * ‖x‖ := by
      rw [show (2:ℝ) + 2 = 1 + 2 + 1 by norm_num,step _ h0,div_mul_cancel₀ _ hn.ne']
    rw [heq,laplacian Q 1 h0,laplacian Q 2 h0,hid]
    convert mul_neg_of_pos_of_neg (positive (2+2) h0) hh using 1
    ring

theorem critical_decay {f : Scalar} (h : FlatChart Q) (hq : Improved Q)
    (hf : ∀ᶠ x in ADM.infinity, Absorbing Q f x) (ht : Tendsto f ADM.infinity (𝓝 0)) :
    Growth cartesian (-1) f := by
  obtain ⟨b,hb,hb'⟩ := compare_exterior h hf ht (corrected_admissible h hq)
  refine ⟨b,hb.le,?_⟩
  filter_upwards [hb',ADM.eventually_gt 0] with x hx hp
  rw [Real.norm_eq_abs]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (sub_le_self (weight 1 x) (positive 2 (norm_pos_iff.mp hp)).le) hb.le)

end weight

end StationaryEnds.Completion.Coupled.Ernst
