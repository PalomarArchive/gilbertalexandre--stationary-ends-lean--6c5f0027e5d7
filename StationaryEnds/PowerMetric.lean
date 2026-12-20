module

public import StationaryEnds.PowerFalloff

/-!
# Christoffel estimates from two metric derivatives

In stationary Cartesian coordinates the power bounds on the metric and its
first two derivatives are equivalent to the bounds used in Killing transport.
The forward argument differentiates the connection formula. The reverse
argument differentiates metric compatibility.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange

set_option maxSynthPendingDepth 6

/-- The stationary Cartesian condition `η + O₂(R^(-β))` for a C³ metric.
Invertibility on a full tail follows from convergence. -/
structure PowerMetric (β : ℝ) (g : Spacetime) : Prop where
  positive : 0 < β
  smooth : ∀ᶠ p in atEnd, (g p)ᵀ = g p ∧ ∀ i j, ContDiffAt ℝ 3 (fun z => g z i j) p
  stationary : ∀ᶠ p in atEnd, ∀ i j, pd 0 (fun z => g z i j) p = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atEnd,
    (∀ i j, |g p i j - eta4 i j| ≤ C / eucR (spat p) ^ β) ∧
    (∀ i j k, |pd i (fun z => g z j k) p| ≤ C / eucR (spat p) ^ (1+β)) ∧
    ∀ i j k l, |pd i (pd j (fun z => g z k l)) p| ≤ C / eucR (spat p) ^ (2+β)

/-- A rate is uniform over the entire time axis on a spatial tail. -/
def EndRate (a : ℝ) (f : Event → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in atEnd, |f p| ≤ C / eucR (spat p) ^ a

namespace EndRate

variable {a b : ℝ} {f g : Event → ℝ}

theorem radius : Tendsto (fun p : Event => eucR (spat p)) atEnd atTop := by
  simpa only [Function.comp_def, space_norm] using
    (show Tendsto Norm.norm ADM.infinity atTop from tendsto_comap).comp atEnd_space

theorem congr (hf : EndRate a f) (he : f =ᶠ[atEnd] g) : EndRate a g := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, (hf.and he).mono fun _ hp => hp.2 ▸ hp.1⟩

theorem const (c : ℝ) : EndRate 0 (fun _ => c) :=
  ⟨|c|, abs_nonneg _, Eventually.of_forall fun _ => by simp⟩

theorem bounded {c : ℝ} (hf : Tendsto f atEnd (𝓝 c)) : EndRate 0 f := by
  refine ⟨|c|+1, by positivity, ?_⟩
  filter_upwards [hf.abs.eventually (gt_mem_nhds (lt_add_one |c|))] with p hp
  simpa using hp.le

theorem tendsToZero (hf : EndRate a f) (ha : 0 < a) : Tendsto f atEnd (𝓝 0) := by
  obtain ⟨C, -, hc⟩ := hf
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop ha).comp radius) (a := C))
  simpa [Real.norm_eq_abs] using hc

theorem add (hf : EndRate a f) (hg : EndRate a g) : EndRate a (fun p => f p + g p) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hc, hd] with p h h'
  rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem neg (hf : EndRate a f) : EndRate a (fun p => -f p) := by
  simpa only [EndRate, abs_neg] using hf

theorem sub (hf : EndRate a f) (hg : EndRate a g) : EndRate a (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : EndRate a f) (hg : EndRate b g) : EndRate (a+b) (fun p => f p * g p) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨D, hD, hd⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  filter_upwards [hc, hd, radius.eventually (eventually_gt_atTop 0)] with p h h' hp
  rw [abs_mul, Real.rpow_add hp, ← div_mul_div_comm]
  exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem mul_bounded (hf : EndRate a f) (hg : EndRate 0 g) :
    EndRate a (fun p => f p * g p) := by simpa using hf.mul hg

theorem bounded_mul (hf : EndRate 0 f) (hg : EndRate a g) :
    EndRate a (fun p => f p * g p) := by simpa using hf.mul hg

theorem weaken (hf : EndRate a f) (ha : b ≤ a) : EndRate b f := by
  obtain ⟨C, hC, hc⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, radius.eventually (eventually_ge_atTop 1)] with p h hp
  exact h.trans (div_le_div_of_nonneg_left hC
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hp) b) (Real.rpow_le_rpow_of_exponent_le hp ha))

theorem sum {ι : Type*} [Fintype ι] {F : ι → Event → ℝ} (h : ∀ i, EndRate a (F i)) :
    EndRate a (fun p => ∑ i, F i p) := by
  unfold EndRate at h
  choose C hC hc using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hc] with p hp
  rw [Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hp i)

theorem uniform {ι : Type*} [Fintype ι] {F : ι → Event → ℝ} (h : ∀ i, EndRate a (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in atEnd, ∀ i, |F i p| ≤ C / eucR (spat p) ^ a := by
  unfold EndRate at h
  choose C hC hc using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hc] with p hp
  intro i
  exact (hp i).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
    (Real.rpow_nonneg (eucR_nonneg _) _))

end EndRate

section Regularity

variable {n : ℕ} {G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

private theorem det_c3 (h : ∀ i j, ContDiffAt ℝ 3 (fun y => G y i j) x) :
    ContDiffAt ℝ 3 (fun y => (G y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => h (σ i) i)

theorem metricC3_of_entries (h : ∀ i j, ContDiffAt ℝ 3 (fun y => G y i j) x)
    (hs : ∀ᶠ y in 𝓝 x, (G y)ᵀ = G y) (hu : IsUnit (G x).det) :
    MetricC3 G (fun y => (G y)⁻¹) x := by
  refine ⟨h, ?_, ?_, hs⟩
  · intro i j
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
      Matrix.adjugate_apply]
    refine ((det_c3 h).inv hu.ne_zero).mul (det_c3 ?_)
    intro k l
    by_cases hk : k = j
    · simp only [hk, Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hk]; exact h k l
  · filter_upwards [(det_c3 h).continuousAt.eventually_ne hu.ne_zero] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)

theorem inverse_continuousAt {A : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnit A.det) :
    ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  obtain ⟨u, h⟩ := hu
  rw [← h]
  exact NormedRing.inverse_continuousAt u

theorem eta4_eq_timeRev : eta4 = timeRev := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta4, blk4, timeRev]

end Regularity

variable {g : Spacetime} {β : ℝ}

theorem tendsToEta_of_rate (hb : 0 < β)
    (hf : ∀ i j, EndRate β (fun p => g p i j - eta4 i j)) : Tendsto g atEnd (𝓝 eta4) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa using ((hf i j).tendsToZero hb).add_const (eta4 i j)

namespace PowerMetric

variable (h : PowerMetric β g)
include h

theorem metric (i j : Fin 4) : EndRate β (fun p => g p i j - eta4 i j) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.1 i j⟩

theorem derivative (i j k : Fin 4) : EndRate (1+β) (pd i (fun p => g p j k)) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.2.1 i j k⟩

theorem hessian (i j k l : Fin 4) : EndRate (2+β) (pd i (pd j (fun p => g p k l))) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.2.2 i j k l⟩

theorem tendsToEta : Tendsto g atEnd (𝓝 eta4) := tendsToEta_of_rate h.positive h.metric

theorem metricC3 : ∀ᶠ p in atEnd, MetricC3 g (fun z => (g z)⁻¹) p := by
  have ht : Tendsto (fun p => (g p).det) atEnd (𝓝 eta4.det) :=
    (continuous_id.matrix_det.tendsto eta4).comp h.tendsToEta
  have hu : IsUnit eta4.det := eta4_eq_timeRev.symm ▸ isUnit_det_timeRev
  filter_upwards [atEnd_eventually_nhds h.smooth, ht.eventually_ne hu.ne_zero] with p hp hu'
  exact metricC3_of_entries hp.self_of_nhds.2 (hp.mono fun _ hy => hy.1)
    (isUnit_iff_ne_zero.mpr hu')

theorem inverse (i j : Fin 4) : EndRate 0 (fun p => (g p)⁻¹ i j) := by
  have hu : IsUnit eta4.det := eta4_eq_timeRev.symm ▸ isUnit_det_timeRev
  have ht := (inverse_continuousAt hu).tendsto.comp h.tendsToEta
  exact EndRate.bounded (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j)

theorem connection (i j k : Fin 4) :
    EndRate (1+β) (christoffel g (fun z => (g z)⁻¹) i j k) := by
  rw [christoffel_eq]
  apply (EndRate.const (1 / 2)).bounded_mul
  apply EndRate.sum
  intro l
  exact (h.inverse i l).bounded_mul (((h.derivative j l k).add (h.derivative k l j)).sub
    (h.derivative l j k))

theorem derivativeConnection (a k i j : Fin 4) :
    EndRate (2+β) (pd a (christoffel g (fun z => (g z)⁻¹) k i j)) := by
  let H := fun p => (g p)⁻¹
  have hd (l : Fin 4) : EndRate (1+β) (fun p => (-(H p * dMat g a p * H p)) k l) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, dMat, Matrix.of_apply]
    apply EndRate.neg
    apply EndRate.sum
    intro m
    apply EndRate.mul_bounded _ (h.inverse m l)
    apply EndRate.sum
    intro t
    exact (h.inverse k t).bounded_mul (h.derivative a t m)
  refine EndRate.congr (f := fun p => dchrJet (H p) (fun b => dMat g b p)
    (fun b c => d2Mat g b c p) a k i j) ?_ ?_
  · simp only [dchrJet, dMat, d2Mat, Matrix.of_apply]
    apply (EndRate.const (1 / 2)).bounded_mul
    apply EndRate.sum
    intro l
    have hβ := h.positive
    refine EndRate.add ?_ ?_
    · exact ((hd l).mul (((h.derivative i l j).add (h.derivative j l i)).sub
        (h.derivative l i j))).weaken (by linarith)
    · exact (h.inverse k l).bounded_mul (((h.hessian a i l j).add (h.hessian a j l i)).sub
        (h.hessian a l i j))
  · filter_upwards [h.metricC3] with p hp
    rw [show H p = (g p)⁻¹ by rfl, ← dchrArr_eq_dchrJet hp]
    rfl

theorem power : PowerFalloff β g := by
  refine ⟨h.positive, h.metricC3, h.stationary, ?_⟩
  obtain ⟨C, hC, hc⟩ := h.bounds
  obtain ⟨D, hD, hd⟩ := EndRate.uniform (F := fun a : Fin 4 × Fin 4 × Fin 4 =>
    christoffel g (fun z => (g z)⁻¹) a.1 a.2.1 a.2.2) fun a =>
      h.connection a.1 a.2.1 a.2.2
  obtain ⟨E, hE, he⟩ := EndRate.uniform (F := fun a : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    pd a.1 (christoffel g (fun z => (g z)⁻¹) a.2.1 a.2.2.1 a.2.2.2)) fun a =>
      h.derivativeConnection a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨C+D+E, by positivity, ?_⟩
  filter_upwards [hc, hd, he] with p h₁ h₂ h₃
  have hp (a : ℝ) := Real.rpow_nonneg (eucR_nonneg (spat p)) a
  refine ⟨fun i j => ?_, fun i j k => ?_, fun i j k => ?_, fun i j k l => ?_⟩
  · exact (h₁.1 i j).trans (div_le_div_of_nonneg_right (by linarith) (hp _))
  · exact (h₁.2.1 i j k).trans (div_le_div_of_nonneg_right (by linarith) (hp _))
  · exact (h₂ (i,j,k)).trans (div_le_div_of_nonneg_right (by linarith) (hp _))
  · exact (h₃ (i,j,k,l)).trans (div_le_div_of_nonneg_right (by linarith) (hp _))

end PowerMetric

namespace PowerFalloff

variable (h : PowerFalloff β g)
include h

theorem metricRate (i j : Fin 4) : EndRate β (fun p => g p i j - eta4 i j) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.1 i j⟩

theorem tendsToEta : Tendsto g atEnd (𝓝 eta4) := tendsToEta_of_rate h.positive h.metricRate

theorem entryRate (i j : Fin 4) : EndRate 0 (fun p => g p i j) :=
  EndRate.bounded (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.tendsToEta i) j)

theorem derivativeRate (i j k : Fin 4) : EndRate (1+β) (pd i (fun p => g p j k)) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.2.1 i j k⟩

theorem connectionRate (i j k : Fin 4) :
    EndRate (1+β) (christoffel g (fun z => (g z)⁻¹) i j k) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.2.2.1 i j k⟩

theorem derivativeConnectionRate (a i j k : Fin 4) :
    EndRate (2+β) (pd a (christoffel g (fun z => (g z)⁻¹) i j k)) := by
  obtain ⟨C, hC, hc⟩ := h.bounds
  exact ⟨C, hC.le, hc.mono fun _ hp => hp.2.2.2 a i j k⟩

private theorem lowerDerivative (a k i j m l : Fin 4) :
    EndRate (2+β) (pd a (fun z => christoffel g (fun p => (g p)⁻¹) k i j z * g z m l)) := by
  have hβ := h.positive
  have h₁ := (h.derivativeConnectionRate a k i j).mul_bounded (h.entryRate m l)
  have h₂ := ((h.connectionRate k i j).mul (h.derivativeRate a m l)).weaken
    (b := 2+β) (by linarith)
  apply (h₁.add h₂).congr
  filter_upwards [h.smooth] with p hp
  rw [pd_mul (hp.diff_christoffel _ _ _) (hp.metricNear.diff _ _)]

theorem hessianRate (a i j l : Fin 4) :
    EndRate (2+β) (pd a (pd i (fun z => g z j l))) := by
  let Γ := christoffel g (fun z => (g z)⁻¹)
  have h₁ := EndRate.sum (fun k => h.lowerDerivative a k i j k l)
  have h₂ := EndRate.sum (fun k => h.lowerDerivative a k i l j k)
  apply (h₁.add h₂).congr
  filter_upwards [atEnd_eventually_nhds h.smooth] with p hp
  have he : pd i (fun z => g z j l) =ᶠ[𝓝 p] fun z =>
      (∑ k, Γ k i j z * g z k l) + (∑ k, Γ k i l z * g z j k) := by
    filter_upwards [hp] with z hz
    have hn := hz.metricNear
    exact (chrAt_metric_compat hn.symm_at hn.inv_symm hn.inv_mul hn.dMat_symm i j l).symm
  have hd (k b c d : Fin 4) :
      DifferentiableAt ℝ (fun z => Γ k i b z * g z c d) p :=
    (hp.self_of_nhds.diff_christoffel k i b).fun_mul (hp.self_of_nhds.metricNear.diff c d)
  rw [pd_congr he, pd_add (DifferentiableAt.fun_sum fun k _ => hd k j k l)
    (DifferentiableAt.fun_sum fun k _ => hd k l j k), pd_sum _ fun k _ => hd k j k l,
      pd_sum _ fun k _ => hd k l j k]

theorem powerMetric : PowerMetric β g := by
  refine ⟨h.positive, h.smooth.mono fun _ hs => ⟨hs.symm.self_of_nhds, hs.smooth⟩,
    h.stationary, ?_⟩
  obtain ⟨C, hC, hc⟩ := h.bounds
  obtain ⟨D, hD, hd⟩ := EndRate.uniform (F := fun a : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    pd a.1 (pd a.2.1 (fun z => g z a.2.2.1 a.2.2.2))) fun a =>
      h.hessianRate a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [hc, hd] with p h₁ h₂
  have hp (a : ℝ) := Real.rpow_nonneg (eucR_nonneg (spat p)) a
  refine ⟨fun i j => ?_, fun i j k => ?_, fun i j k l => ?_⟩
  · exact (h₁.1 i j).trans (div_le_div_of_nonneg_right (by linarith) (hp _))
  · exact (h₁.2.1 i j k).trans (div_le_div_of_nonneg_right (by linarith) (hp _))
  · exact (h₂ (i,j,k,l)).trans (div_le_div_of_nonneg_right (by linarith) (hp _))

end PowerFalloff

theorem powerMetric_iff_powerFalloff : PowerMetric β g ↔ PowerFalloff β g :=
  ⟨PowerMetric.power, PowerFalloff.powerMetric⟩

end StationaryEnds.Marked
