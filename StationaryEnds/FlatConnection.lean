module

public import StationaryEnds.KillingInvariants
public import StationaryEnds.PowerFalloff
public import StationaryEnds.StationaryFlat

/-!
# Flatness forces the stationary time vector to be parallel

Flatness and time independence give `∂ᵢ Γ₀ = Γ₀ Γᵢ - Γᵢ Γ₀` in the
coordinate frame. The squared sum of the entries of `Γ₀` tends to zero
on each outward ray. A positive integrating factor makes it nondecreasing
on sufficiently distant rays, so that it already vanishes at their start.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange

section Ray

/-- A nonnegative ray function with integrably small relative derivative
and limit zero must vanish at its starting point. -/
theorem ray_zero_of_derivative {β A : ℝ} (hβ : 0 < β) {f d : ℝ → ℝ}
    (h₀ : Tendsto f atTop (𝓝 0)) (hn : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hd : ∀ t, 1 ≤ t → HasDerivAt f (d t) t)
    (he : ∀ t, 1 ≤ t → 0 ≤ d t + A / t ^ (1+β) * f t) : f 1 = 0 := by
  let w (t : ℝ) := Real.exp (-(A/β) * t ^ (-β))
  have hw (t : ℝ) (ht : 1 ≤ t) : HasDerivAt w (w t * (A / t ^ (1+β))) t := by
    have hp : 0 < t := zero_lt_one.trans_le ht
    have e := ((Real.hasDerivAt_rpow_const (x := t) (p := -β) (Or.inl hp.ne')).const_mul
      (-(A/β))).exp
    refine e.congr_deriv ?_
    unfold w
    rw [show -β - 1 = -(1+β) by ring, Real.rpow_neg hp.le (1+β)]
    field_simp
  have hwd (t : ℝ) (ht : 1 ≤ t) := (hw t ht).mul (hd t ht)
  have hmono : MonotoneOn (w*f) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht =>
      (hwd t ht).continuousAt.continuousWithinAt) (fun t ht =>
      (hwd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t h
    have ht : 1 ≤ t := interior_subset h
    rw [(hwd t ht).deriv]
    have hw₀ : 0 ≤ w t := (Real.exp_pos _).le
    linear_combination mul_nonneg hw₀ (he t ht)
  have hlim : Tendsto (w*f) atTop (𝓝 0) := by
    have hwlim : Tendsto w atTop (𝓝 (Real.exp (-(A/β) * 0))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_rpow_neg_atTop hβ).const_mul _)
    change Tendsto (fun t => w t * f t) atTop (𝓝 0)
    simpa using hwlim.mul h₀
  have hle : (w*f) 1 ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun _ ht => hmono (le_refl _) ht ht)
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hn 1 le_rfl)

private theorem sum_abs_bound {n : ℕ} {u : Fin n → ℝ} {K : ℝ}
    (hu : ∀ i, |u i| ≤ K) : |∑ i, u i| ≤ n * K := by
  calc
    _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun i _ => hu i)
    _ = _ := by simp

end Ray

section TimeConnection

variable {g : Spacetime} {p : Event}

private noncomputable def conn (g : Spacetime) := christoffel g (fun z => (g z)⁻¹)

private theorem conn_time_zero (G : MetricC3 g (fun z => (g z)⁻¹) p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ i j, pd 0 (fun r => g r i j) z = 0) (k i j : Fin 4) :
    pd 0 (conn g k i j) p = 0 := by
  have hK : ∀ᶠ z in 𝓝 p, KillingAt g (fun _ => vector) z := by
    filter_upwards [hs] with z hz
    intro r s
    simp only [vector, pd_eventually_const (EventuallyEq.refl _ _),
      mul_zero, add_zero, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hz]
  have e := killing_hessian G contDiffAt_const hK i j k
  have hconst (a b : Fin 4) : pd a (fun _ : Event => vector b) = 0 :=
    funext fun _ => pd_eventually_const (EventuallyEq.refl _ _) a
  rw [hconst j k, pd_eventually_const (f := 0) (c := 0) (Eventually.of_forall fun _ => rfl)] at e
  simp only [mul_zero, sub_zero, zero_sub, Finset.sum_neg_distrib,
    vector, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, pd_eventually_const (EventuallyEq.refl _ _)] at e
  exact neg_eq_zero.mp e.symm

private theorem conn_spatial (G : MetricC3 g (fun z => (g z)⁻¹) p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ i j, pd 0 (fun r => g r i j) z = 0)
    (hf : FlatAt g p) (a k j : Fin 4) :
    pd a (conn g k 0 j) p =
      ∑ l, (conn g k 0 l p * conn g l a j p - conn g k a l p * conn g l 0 j p) := by
  have e := hf k j a 0
  change pd a (conn g k 0 j) p - pd 0 (conn g k a j) p +
    (∑ l, conn g k a l p * conn g l 0 j p) - (∑ l, conn g k 0 l p * conn g l a j p) = 0 at e
  rw [conn_time_zero G hs] at e
  rw [Finset.sum_sub_distrib]
  linear_combination e

private noncomputable def timeSq (g : Spacetime) (p : Event) : ℝ :=
  ∑ k, ∑ j, (conn g k 0 j p) ^ 2

private theorem timeSq_nonneg (g : Spacetime) (p : Event) : 0 ≤ timeSq g p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem timeSq_bound (g : Spacetime) (p : Event) (k j : Fin 4) :
    (conn g k 0 j p) ^ 2 ≤ timeSq g p := by
  calc
    _ ≤ ∑ l, (conn g k 0 l p) ^ 2 :=
      Finset.single_le_sum (f := fun l => (conn g k 0 l p) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ l, (conn g a 0 l p) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)

private theorem timeSq_product (g : Spacetime) (p : Event) (k j l a : Fin 4) :
    |conn g k 0 j p * conn g l 0 a p| ≤ timeSq g p := by
  rw [abs_mul]
  have e := sq_nonneg (|conn g k 0 j p| - |conn g l 0 a p|)
  rw [sub_sq, sq_abs, sq_abs] at e
  linarith [timeSq_bound g p k j, timeSq_bound g p l a]

private theorem conn_product_bound (G : MetricC3 g (fun z => (g z)⁻¹) p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ i j, pd 0 (fun r => g r i j) z = 0)
    (hf : FlatAt g p) {K : ℝ} (hb : ∀ k i j, |conn g k i j p| ≤ K) (k j a : Fin 4) :
    |conn g k 0 j p * pd a (conn g k 0 j) p| ≤ 8 * K * timeSq g p := by
  rw [conn_spatial G hs hf, Finset.mul_sum]
  have hn := timeSq_nonneg g p
  convert sum_abs_bound (K := 2 * K * timeSq g p) (u := fun l =>
    conn g k 0 j p * (conn g k 0 l p * conn g l a j p -
      conn g k a l p * conn g l 0 j p)) (fun l => ?_) using 1
  · norm_num; ring
  · rw [mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [← mul_assoc, abs_mul, mul_comm (conn g k a l p), ← mul_assoc,
      abs_mul _ (conn g k a l p)]
    have h₁ := mul_le_mul (timeSq_product g p k j k l) (hb l a j) (abs_nonneg _) hn
    have h₂ := mul_le_mul (timeSq_product g p k j l j) (hb k a l) (abs_nonneg _) hn
    linarith

private theorem conn_ray_derivative_bound {v : Event} (G : MetricC3 g (fun z => (g z)⁻¹) p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ i j, pd 0 (fun r => g r i j) z = 0)
    (hf : FlatAt g p) {K : ℝ} (hb : ∀ k i j, |conn g k i j p| ≤ K) (k j : Fin 4) :
    |2 * conn g k 0 j p * fderiv ℝ (conn g k 0 j) p v| ≤
      48 * eucR (spat v) * K * timeSq g p := by
  rw [direction_eq_sum_pd, Fin.sum_univ_succ, conn_time_zero G hs, mul_zero, zero_add,
    Finset.mul_sum]
  convert sum_abs_bound (K := 2 * eucR (spat v) * (8 * K * timeSq g p))
    (u := fun i : Fin 3 => 2 * conn g k 0 j p *
      (v i.succ * pd i.succ (conn g k 0 j) p)) (fun i => ?_) using 1
  · norm_num; ring
  · rw [show 2 * conn g k 0 j p * (v i.succ * pd i.succ (conn g k 0 j) p) =
        2 * v i.succ * (conn g k 0 j p * pd i.succ (conn g k 0 j) p) by ring,
      abs_mul, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_le_eucR (spat v) i) (by norm_num))
      (conn_product_bound G hs hf hb k j i.succ) (abs_nonneg _)
      (mul_nonneg (by norm_num) (eucR_nonneg _))

private noncomputable def dTimeSq (g : Spacetime) (v p : Event) : ℝ :=
  ∑ k, ∑ j, 2 * conn g k 0 j p * fderiv ℝ (conn g k 0 j) p v

private theorem ray_timeSq_derivative {t : ℝ} {v : Event}
    (G : MetricC3 g (fun z => (g z)⁻¹) (t • v)) :
    HasDerivAt (fun s : ℝ => timeSq g (s • v)) (dTimeSq g v (t • v)) t := by
  have hv : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => ?_
  have he : HasDerivAt (fun s : ℝ => conn g k 0 j (s • v)) (fderiv ℝ (conn g k 0 j) (t • v) v) t :=
    (G.diff_christoffel k 0 j).hasFDerivAt.comp_hasDerivAt t hv
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using! he.pow 2

private theorem ray_timeSq_bound {v : Event} (G : MetricC3 g (fun z => (g z)⁻¹) p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ i j, pd 0 (fun r => g r i j) z = 0)
    (hf : FlatAt g p) {K : ℝ} (hb : ∀ k i j, |conn g k i j p| ≤ K) :
    |dTimeSq g v p| ≤ 768 * eucR (spat v) * K * timeSq g p := by
  let B := 48 * eucR (spat v) * K * timeSq g p
  have hu (k : Fin 4) :
      |∑ j, 2 * conn g k 0 j p * fderiv ℝ (conn g k 0 j) p v| ≤ (4 : ℕ) * B :=
    sum_abs_bound (conn_ray_derivative_bound G hs hf hb k)
  have e := sum_abs_bound hu
  unfold dTimeSq
  refine e.trans_eq ?_
  simp only [B, Nat.cast_ofNat]
  ring

private theorem ray_timeSq_limit {β : ℝ} (hβ : 0 < β) {v : Event} (hv : 0 < eucR (spat v))
    {C : ℝ} (hb : ∀ t : ℝ, 1 ≤ t → ∀ k i j,
      |conn g k i j (t • v)| ≤ C / (t * eucR (spat v)) ^ (1+β)) :
    Tendsto (fun t : ℝ => timeSq g (t • v)) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => t * eucR (spat v)) atTop atTop :=
    tendsto_id.atTop_mul_const hv
  have hc : Tendsto (fun t : ℝ => C / (t * eucR (spat v)) ^ (1+β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (show 0 < 1+β by positivity)).comp hr)
  have hl (k j : Fin 4) : Tendsto (fun t : ℝ => (conn g k 0 j (t • v)) ^ 2) atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => conn g k 0 j (t • v)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun t ht => by
        rw [Real.norm_eq_abs]; exact hb t ht k 0 j) hc
    simpa using he.pow 2
  have hl' (k : Fin 4) :
      Tendsto (fun t : ℝ => ∑ j, (conn g k 0 j (t • v)) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hl k j)
  simpa [timeSq] using tendsto_finsetSum Finset.univ (fun k _ => hl' k)

/-- The time-translation field of a flat power-law end is parallel.
This requires no sign or lower bound on the mass. -/
theorem PowerFalloff.parallel {β : ℝ} (h : PowerFalloff β g)
    (hf : ∀ᶠ p in atEnd, FlatAt g p) :
    ∀ᶠ p in atEnd, ∀ k j, christoffel g (fun z => (g z)⁻¹) k 0 j p = 0 := by
  obtain ⟨C, _, hc⟩ := h.bounds
  have he := h.smooth.and ((atEnd_eventually_nhds h.stationary).and (hf.and hc))
  obtain ⟨R,hR,hr⟩ := eventually_tail.mp he
  refine eventually_tail.mpr ⟨R,hR,?_⟩
  intro v hv
  change R < eucR (spat v) at hv
  have hp := hR.trans hv
  have hmem (t : ℝ) (ht : 1 ≤ t) : t • v ∈ tail R := by
    change R < eucR (spat (t • v))
    rw [eucR_spat_smul (zero_lt_one.trans_le ht)]
    exact hv.trans_le (le_mul_of_one_le_left hp.le ht)
  have hb (t : ℝ) (ht : 1 ≤ t) (k i j : Fin 4) :
      |conn g k i j (t • v)| ≤ C / (t * eucR (spat v)) ^ (1+β) := by
    rw [← eucR_spat_smul (zero_lt_one.trans_le ht) v]
    exact (hr _ (hmem t ht)).2.2.2.2.2.1 k i j
  have hz : timeSq g ((1 : ℝ) • v) = 0 := by
    refine ray_zero_of_derivative h.positive
      (A := 768 * eucR (spat v) * C / (eucR (spat v)) ^ (1+β))
      (d := fun t => dTimeSq g v (t • v)) (ray_timeSq_limit h.positive hp hb)
      (fun _ _ => timeSq_nonneg _ _) (fun t ht => ray_timeSq_derivative (hr _ (hmem t ht)).1) ?_
    intro t ht
    obtain ⟨G, hs, hflat, -⟩ := hr _ (hmem t ht)
    have ht₀ := zero_lt_one.trans_le ht
    have hd := ray_timeSq_bound (v := v) G hs hflat (hb t ht)
    rw [Real.mul_rpow ht₀.le hp.le] at hd
    have e := (abs_le.mp hd).1
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) e
  rw [one_smul] at hz
  intro k j
  have e := timeSq_bound g v k j
  rw [hz] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))

/-- The closed dual time one-form, and the constancy of its time component,
as coordinate consequences of parallelism. -/
theorem PowerFalloff.closed_time {β : ℝ} (h : PowerFalloff β g)
    (hf : ∀ᶠ p in atEnd, FlatAt g p) :
    ∀ᶠ p in atEnd, ∀ i j,
      pd i (fun z => g z j 0) p = pd j (fun z => g z i 0) p := by
  filter_upwards [h.parallel hf, h.smooth, h.stationary] with z hz G hs
  intro i j
  have e := chrAt_lower (dg := fun a => dMat g a z) G.metricNear.inv_symm
    G.metricNear.inv_mul 0 i j
  change (∑ k, christoffel g (fun r => (g r)⁻¹) k 0 i z * g z k j) =
    1/2 * (pd 0 (fun r => g r j i) z + pd i (fun r => g r j 0) z -
      pd j (fun r => g r 0 i) z) at e
  have he : (fun r => g r 0 i) =ᶠ[𝓝 z] fun r => g r i 0 :=
    G.symm.mono fun _ hq => symm_apply_of_transpose hq 0 i
  simp only [hz, zero_mul, Finset.sum_const_zero, hs, pd_congr he] at e
  linarith

end TimeConnection

end StationaryEnds.Marked
