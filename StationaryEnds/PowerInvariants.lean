module

public import StationaryEnds.PowerMetric
public import StationaryEnds.MarkedFlat

/-!
# Scalar invariants of a power-decaying stationary end

A stationary Cartesian chart determines the orbit fields on a full tail.
Projection of the spacetime two-jet to the zero time section gives the
limits of the spatial two-jets. Consequently the norm of the Killing
field tends to one, while the norms of the shift curvature and the rest
curvature tend to zero for every positive decay exponent.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange

set_option maxSynthPendingDepth 6

/-- Convergence to a constant with the first partial derivatives. -/
structure FirstLimit (f : Space → ℝ) (c : ℝ) : Prop where
  diff : ∀ᶠ x in infinity, DifferentiableAt ℝ f x
  value : Tendsto f infinity (𝓝 c)
  first : ∀ i, Tendsto (pd i f) infinity (𝓝 0)

/-- Convergence with both derivatives, and C³ regularity on a tail. -/
structure JetLimit (f : Space → ℝ) (c : ℝ) : Prop where
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ 3 f x
  value : Tendsto f infinity (𝓝 c)
  grad : ∀ i, FirstLimit (pd i f) 0

section Algebra

variable {f g : Space → ℝ} {c d : ℝ}

theorem infinity_congr_pd (h : f =ᶠ[infinity] g) (i : Fin 3) :
    pd i f =ᶠ[infinity] pd i g :=
  (infinity_eventually_nhds h).mono fun _ he => pd_congr he i

namespace FirstLimit

theorem congr (hf : FirstLimit f c) (he : f =ᶠ[infinity] g) : FirstLimit g c := by
  refine ⟨?_, hf.value.congr' he, fun i => (hf.first i).congr' (infinity_congr_pd he i)⟩
  filter_upwards [hf.diff, infinity_eventually_nhds he] with x hd hx
  exact hd.congr_of_eventuallyEq (EventuallyEq.symm hx)

theorem add (hf : FirstLimit f c) (hg : FirstLimit g d) :
    FirstLimit (fun x => f x + g x) (c + d) := by
  refine ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.fun_add h.2, hf.value.add hg.value,
    fun i => ?_⟩
  have ht := (hf.first i).add (hg.first i)
  rw [add_zero] at ht
  exact ht.congr' ((hf.diff.and hg.diff).mono fun _ h => (pd_add h.1 h.2 i).symm)

theorem neg (hf : FirstLimit f c) : FirstLimit (fun x => -f x) (-c) := by
  refine ⟨hf.diff.mono fun _ h => h.neg, hf.value.neg, fun i => ?_⟩
  have ht := (hf.first i).neg
  rw [neg_zero] at ht
  exact ht.congr' (hf.diff.mono fun _ h => (pd_neg h i).symm)

theorem mul (hf : FirstLimit f c) (hg : FirstLimit g d) :
    FirstLimit (fun x => f x * g x) (c * d) := by
  refine ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.fun_mul h.2, hf.value.mul hg.value,
    fun i => ?_⟩
  have ht := ((hf.first i).mul hg.value).add (hf.value.mul (hg.first i))
  rw [zero_mul, mul_zero, add_zero] at ht
  exact ht.congr' ((hf.diff.and hg.diff).mono fun _ h => (pd_mul h.1 h.2 i).symm)

theorem inv (hf : FirstLimit f c) (hc : c ≠ 0) :
    FirstLimit (fun x => (f x)⁻¹) c⁻¹ := by
  have hd := hf.diff.and (hf.value.eventually_ne hc)
  refine ⟨hd.mono fun _ h => h.1.inv h.2, hf.value.inv₀ hc, fun i => ?_⟩
  have ht := (((hf.value.pow 2).inv₀ (pow_ne_zero _ hc)).neg).mul (hf.first i)
  rw [mul_zero] at ht
  exact ht.congr' (hd.mono fun _ h => (pd_inv_fun h.1 h.2 i).symm)

theorem const (a : ℝ) : FirstLimit (fun _ => a) a := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _, tendsto_const_nhds,
    fun i => ?_⟩
  simpa only [show pd i (fun _ : Space => a) = fun _ => 0 from funext (pd_const_fun a i)]
    using (tendsto_const_nhds : Tendsto (fun _ : Space => (0 : ℝ)) infinity (𝓝 0))

theorem sub (hf : FirstLimit f c) (hg : FirstLimit g d) :
    FirstLimit (fun x => f x - g x) (c - d) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} [Fintype ι] {F : ι → Space → ℝ}
    (h : ∀ i, FirstLimit (F i) 0) : FirstLimit (fun x => ∑ i, F i x) 0 := by
  classical
  have he (s : Finset ι) : FirstLimit (fun x => ∑ i ∈ s, F i x) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using const 0
    | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
  exact he Finset.univ

end FirstLimit

theorem tendsToZero_sum {ι : Type*} [Fintype ι] {F : ι → Space → ℝ}
    (h : ∀ i, Tendsto (F i) infinity (𝓝 0)) :
    Tendsto (fun x => ∑ i, F i x) infinity (𝓝 0) := by
  simpa using tendsto_finsetSum (f := F) (a := fun _ => 0) Finset.univ (fun i _ => h i)


namespace JetLimit

theorem lower (hf : JetLimit f c) : FirstLimit f c :=
  ⟨hf.smooth.mono fun _ h => h.differentiableAt (by norm_num), hf.value, fun i => (hf.grad i).value⟩

theorem congr (hf : JetLimit f c) (he : f =ᶠ[infinity] g) : JetLimit g c := by
  refine ⟨?_, hf.value.congr' he, fun i => (hf.grad i).congr (infinity_congr_pd he i)⟩
  filter_upwards [hf.smooth, infinity_eventually_nhds he] with x hd hx
  exact hd.congr_of_eventuallyEq (EventuallyEq.symm hx)

theorem add (hf : JetLimit f c) (hg : JetLimit g d) :
    JetLimit (fun x => f x + g x) (c + d) := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2, hf.value.add hg.value,
    fun i => ?_⟩
  have ht := (hf.grad i).add (hg.grad i)
  rw [add_zero] at ht
  exact ht.congr ((hf.lower.diff.and hg.lower.diff).mono fun _ h => (pd_add h.1 h.2 i).symm)

theorem neg (hf : JetLimit f c) : JetLimit (fun x => -f x) (-c) := by
  refine ⟨hf.smooth.mono fun _ h => h.neg, hf.value.neg, fun i => ?_⟩
  have ht := (hf.grad i).neg
  rw [neg_zero] at ht
  exact ht.congr (hf.lower.diff.mono fun _ h => (pd_neg h i).symm)

theorem mul (hf : JetLimit f c) (hg : JetLimit g d) :
    JetLimit (fun x => f x * g x) (c * d) := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.mul h.2, hf.value.mul hg.value,
    fun i => ?_⟩
  have ht := ((hf.grad i).mul hg.lower).add (hf.lower.mul (hg.grad i))
  rw [zero_mul, mul_zero, add_zero] at ht
  exact ht.congr ((hf.lower.diff.and hg.lower.diff).mono fun _ h => (pd_mul h.1 h.2 i).symm)

theorem inv (hf : JetLimit f c) (hc : c ≠ 0) :
    JetLimit (fun x => (f x)⁻¹) c⁻¹ := by
  have hn := hf.value.eventually_ne hc
  refine ⟨(hf.smooth.and hn).mono fun _ h => h.1.inv h.2, hf.value.inv₀ hc, fun i => ?_⟩
  have ht := ((hf.lower.mul hf.lower).inv (mul_ne_zero hc hc)).neg.mul (hf.grad i)
  rw [mul_zero] at ht
  apply ht.congr
  filter_upwards [hf.lower.diff, hn] with x hd hx
  rw [pd_inv_fun hd hx, sq]

end JetLimit

end Algebra

variable {β : ℝ} {g : Spacetime} {V : Space → ℝ} {α : Space → Space} {γ : ADM.Coefficients}

theorem PowerFalloff.slice_entry (h : PowerFalloff β g) (i j : Fin 4) :
    JetLimit (fun x => g (zeroSection x) i j) (eta4 i j) := by
  have hs := tendsto_zeroSection.eventually h.smooth
  have hc : ∀ᶠ x in infinity, ContDiffAt ℝ 3 (fun z => g (zeroSection z) i j) x :=
    hs.mono fun x hx => (hx.smooth i j).comp x zeroSection.contDiff.contDiffAt
  refine ⟨hc, (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.tendsToEta i) j).comp
    tendsto_zeroSection, fun k => ?_⟩
  have hβ := h.positive
  have he : (fun x => pd k.succ (fun p => g p i j) (zeroSection x)) =ᶠ[infinity]
      pd k (fun x => g (zeroSection x) i j) :=
    hs.mono fun _ hx => (pd_zeroSection (hx.metricNear.diff i j) k).symm
  apply FirstLimit.congr _ he
  have hd (x) (hx : MetricC3 g (fun z => (g z)⁻¹) (zeroSection x)) :=
    (hx.contDiffAt_pdg k.succ i j).differentiableAt (by norm_num)
  refine ⟨hs.mono fun x hx => (hd x hx).comp x zeroSection.differentiableAt,
    ((h.derivativeRate k.succ i j).tendsToZero (by linarith)).comp tendsto_zeroSection,
    fun l => ?_⟩
  refine (((h.hessianRate l.succ k.succ i j).tendsToZero (by linarith)).comp
    tendsto_zeroSection).congr' ?_
  exact hs.mono fun x hx => (pd_zeroSection (hd x hx) l).symm

namespace PowerFalloff

variable (h : PowerFalloff β (stat4 V α γ))
include h

theorem lapse : JetLimit V 1 := by
  have ht := (h.slice_entry 0 0).neg
  simpa only [stat4, spat_zeroSection, stationaryMetric4D_zero_zero, eta4, blk4_zero_zero,
    neg_neg] using ht

theorem lapse_positive : ∀ᶠ x in infinity, 0 < V x :=
  h.lapse.value.eventually (lt_mem_nhds one_pos)

theorem shift (i : Fin 3) : JetLimit (fun x => α x i) 0 := by
  have ht := (h.slice_entry i.succ 0).neg.mul (h.lapse.inv one_ne_zero)
  rw [eta4, blk4_succ_zero, Pi.zero_apply, neg_zero, zero_mul] at ht
  apply ht.congr
  filter_upwards [h.lapse_positive] with x hx
  simp only [stat4, spat_zeroSection, stationaryMetric4D_succ_zero, neg_mul, neg_neg]
  field_simp

theorem rest (i j : Fin 3) :
    JetLimit (fun x => (V x)⁻¹ * γ x i j) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have ht := (h.slice_entry i.succ j.succ).add ((h.lapse.mul (h.shift i)).mul (h.shift j))
  rw [eta4, blk4_succ_succ, mul_zero, add_zero] at ht
  simpa only [stat4, spat_zeroSection, stationaryMetric4D_succ_succ, sub_add_cancel] using ht

theorem orbit (i j : Fin 3) :
    JetLimit (fun x => γ x i j) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have ht := h.lapse.mul (h.rest i j)
  rw [one_mul] at ht
  apply ht.congr
  filter_upwards [h.lapse_positive] with x hx
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem orbit_symmetric : ∀ᶠ x in infinity, (γ x)ᵀ = γ x := by
  filter_upwards [h.lapse_positive, tendsto_zeroSection.eventually h.smooth] with x hx hs
  ext i j
  have he := symm_apply_of_transpose hs.symm.self_of_nhds j.succ i.succ
  simp only [stat4, spat_zeroSection, stationaryMetric4D_succ_succ] at he
  rw [Matrix.transpose_apply]
  apply mul_left_cancel₀ (inv_ne_zero hx.ne')
  linear_combination he

theorem orbit_posDef : ∀ᶠ x in infinity, (γ x).PosDef := by
  have hm : ∀ᶠ x in infinity, ∀ i j : Fin 3,
      |γ x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [Metric.tendsto_nhds.mp (h.orbit i j).value (1 / 6) (by norm_num)] with x hx
    exact Real.dist_eq _ _ ▸ hx.le
  exact (h.orbit_symmetric.and hm).mono fun _ hx => posDef_of_near_one hx.1 hx.2

theorem rest_posDef : ∀ᶠ x in infinity, ((V x)⁻¹ • γ x).PosDef :=
  (h.orbit_posDef.and h.lapse_positive).mono fun _ hx => hx.1.smul (inv_pos.mpr hx.2)

theorem rest_metricC3 :
    let q := fun x => (V x)⁻¹ • γ x
    ∀ᶠ x in infinity, MetricC3 q (fun z => (q z)⁻¹) x := by
  intro q
  have hs : ∀ᶠ x in infinity, ∀ i j, ContDiffAt ℝ 3 (fun z => q z i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.rest i j).smooth
  filter_upwards [hs, infinity_eventually_nhds h.rest_posDef] with x hx hp
  refine metricC3_of_entries hx ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hp.self_of_nhds.isUnit)
  filter_upwards [hp] with z hz
  simpa [q] using hz.isHermitian.eq

/-- All the regularity and positivity needed in the orbit argument follow
from the stationary Cartesian hypothesis alone. -/
theorem orbit_data :
    let q := fun x => (V x)⁻¹ • γ x
    ∀ᶠ x in infinity, 0 < V x ∧ ContDiffAt ℝ 3 V x ∧ ContDiffAt ℝ 3 α x ∧
      (γ x).PosDef ∧ (∀ i j, ContDiffAt ℝ 3 (fun y => γ y i j) x) ∧
      (q x).PosDef ∧ MetricC3 q (fun z => (q z)⁻¹) x := by
  intro q
  have ha : ∀ᶠ x in infinity, ContDiffAt ℝ 3 α x := by
    filter_upwards [eventually_all.mpr fun i => (h.shift i).smooth] with x hx
    exact contDiffAt_pi.mpr hx
  filter_upwards [h.lapse_positive, h.lapse.smooth, ha, h.orbit_posDef,
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.orbit i j).smooth,
    h.rest_posDef, h.rest_metricC3] with x hv hs hx hp hg hq hc
  exact ⟨hv, hs, hx, hp, hg, hq, hc⟩

theorem rest_limit : Tendsto (fun x => (V x)⁻¹ • γ x) infinity (𝓝 1) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h.rest i j).value

theorem rest_inverse (i j : Fin 3) : Tendsto (fun x => ((V x)⁻¹ • γ x)⁻¹ i j)
    infinity (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  have hi := (inverse_continuousAt (A := (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (by simp)).tendsto.comp h.rest_limit
  rw [inv_one] at hi
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hi i) j

theorem inverse_first (i j : Fin 3) : FirstLimit (fun x => ((V x)⁻¹ • γ x)⁻¹ i j)
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  let q := fun x => (V x)⁻¹ • γ x
  refine ⟨h.rest_metricC3.mono fun _ hx => hx.metricNear.diffInv i j, h.rest_inverse i j,
    fun k => ?_⟩
  have hi : Tendsto (fun x => (q x)⁻¹) infinity (𝓝 1) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => h.rest_inverse a b
  have hd : Tendsto (dMat q k) infinity (𝓝 0) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ((h.rest a b).grad k).value
  have ht := ((hi.mul hd).mul hi).neg
  rw [mul_zero, zero_mul, neg_zero] at ht
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j).congr'
  filter_upwards [h.rest_metricC3] with x hx
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (hx.metricNear.dMat_inv k).symm

theorem rest_connection (i j k : Fin 3) :
    let q := fun x => (V x)⁻¹ • γ x
    FirstLimit (christoffel q (fun z => (q z)⁻¹) i j k) 0 := by
  intro q
  rw [christoffel_eq]
  have he (l : Fin 3) := (h.inverse_first i l).mul
    ((((h.rest l k).grad j).add ((h.rest l j).grad k)).sub ((h.rest j k).grad l))
  simp only [add_zero, sub_zero, mul_zero] at he
  have ht := (FirstLimit.const (1/2)).mul (FirstLimit.sum he)
  rw [mul_zero] at ht
  exact ht

theorem rest_curvature (k l i j : Fin 3) :
    let q := fun x => (V x)⁻¹ • γ x
    Tendsto (riemann q (fun z => (q z)⁻¹) k l i j) infinity (𝓝 0) := by
  intro q
  have hc (a b c d : Fin 3) :
      Tendsto (fun x => ∑ m, christoffel q (fun z => (q z)⁻¹) a b m x *
        christoffel q (fun z => (q z)⁻¹) m c d x) infinity (𝓝 0) := by
    apply tendsToZero_sum
    intro m
    simpa using (h.rest_connection a b m).value.mul (h.rest_connection m c d).value
  have ht := ((((h.rest_connection k j l).first i).sub
    ((h.rest_connection k i l).first j)).add (hc k i j l)).sub (hc k j i l)
  rw [sub_zero, add_zero, sub_zero] at ht
  exact ht

theorem restCurvatureSq_limit :
    Tendsto (ADM.restCurvatureSq (fun x => (V x)⁻¹ • γ x)) infinity (𝓝 0) := by
  unfold ADM.restCurvatureSq
  apply tendsToZero_sum
  intro k
  apply tendsToZero_sum
  intro l
  apply tendsToZero_sum
  intro i
  apply tendsToZero_sum
  intro j
  apply tendsToZero_sum
  intro a
  apply tendsToZero_sum
  intro b
  apply tendsToZero_sum
  intro c
  apply tendsToZero_sum
  intro d
  have ht := ((((h.rest k a).value.mul (h.rest_inverse l b)).mul (h.rest_inverse i c)).mul
    (h.rest_inverse j d)).mul (h.rest_curvature k l i j)
  simpa only [mul_zero] using! ht.mul (h.rest_curvature a b c d)

theorem shiftCurlSq_limit :
    Tendsto (ADM.shiftCurlSq (fun x => (V x)⁻¹ • γ x) α) infinity (𝓝 0) := by
  have hd (i j : Fin 3) : Tendsto (fun x => ADM.shiftCurl α x i j) infinity (𝓝 0) := by
    simpa only [sub_zero] using! ((h.shift j).grad i).value.sub ((h.shift i).grad j).value
  let q := fun x => (V x)⁻¹ • γ x
  have hc : Tendsto (fun x => ∑ i, ∑ j, ∑ a, ∑ b,
      (q x)⁻¹ i a * (q x)⁻¹ j b * ADM.shiftCurl α x i j * ADM.shiftCurl α x a b)
      infinity (𝓝 0) := by
    apply tendsToZero_sum
    intro i
    apply tendsToZero_sum
    intro j
    apply tendsToZero_sum
    intro a
    apply tendsToZero_sum
    intro b
    simpa only [mul_zero] using!
      (((h.rest_inverse i a).mul (h.rest_inverse j b)).mul (hd i j)).mul (hd a b)
  simpa only [mul_zero] using! hc.const_mul (1 / 2)

/-- The three invariant limits in the escape argument of Lemma 13. -/
theorem invariants :
    let q := fun x => (V x)⁻¹ • γ x
    Tendsto (fun x => V x - 1) infinity (𝓝 0) ∧
    Tendsto (ADM.shiftCurlSq q α) infinity (𝓝 0) ∧
    Tendsto (ADM.restCurvatureSq q) infinity (𝓝 0) :=
  ⟨by simpa using h.lapse.value.sub_const 1, h.shiftCurlSq_limit, h.restCurvatureSq_limit⟩

end PowerFalloff

end StationaryEnds.Marked
