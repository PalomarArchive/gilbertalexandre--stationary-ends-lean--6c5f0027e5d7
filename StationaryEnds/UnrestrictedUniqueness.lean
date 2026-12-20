module

public import StationaryEnds.FunctionSurface
public import StationaryEnds.BianchiAndClosure

/-!
# Unrestricted analytic-germ uniqueness and shift uniqueness up to `df`

Proposition 11 of `Stationary-Ends.tex` asserts uniqueness among **all** real-analytic
radial-gauge solutions with prescribed harmonic data, not only inside the small representation
ball of `XSpace`.

* `analytic_radial_solution_unique`: two real-analytic solutions `(gᵢ, u_Mᵢ, u_Jᵢ)` of the
  radial metric equation and the two covariant Ernst equations on a ball `B(0, r)`, with
  `gᵢ(0) = I`, `∂gᵢ(0) = 0` and equal STF Taylor jets `STF ∂ⁿ u(0)` in every rank, coincide on the
  whole ball. The proof is a strong induction on the vanishing order at the origin: the metric
  equation inverts `(E - 1) E = N (N - 1)` on degree `N ≥ 2`, the Ernst equation gives
  `Δ (u₁ - u₂) = O(|x|^{N-1})`, which makes the degree-`N` Taylor tensor trace-free, so equal STF
  jets force it to vanish; analyticity on the connected ball concludes.
* `prescribedEndF_unique`, `zero_moments_iff_flat`: the solutions of `IsPrescribedEndF` are unique,
  and vanishing moments characterize the flat germ `g = I`, `u_M = u_J = 0`.
* `shift_unique_up_to_exact`: two shift one-forms on an exterior `‖y‖ > R₀` with equal exterior
  derivative and decaying difference differ by `df` with `|f(y)| ≤ K / ‖y‖`, through the radial
  primitive `f(y) = -∫₁^∞ (α₁ - α₂)(t y)(y) dt`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Asymptotics

namespace Unrestricted

local notation "E3" => Fin 3 → ℝ

/-! ### Vanishing order at the origin -/

section Order

variable {F : Type*} [NormedAddCommGroup F]

/-- `f = O(‖x‖ᴺ)` as `x → 0`. -/
def IsO (f : E3 → F) (N : ℕ) : Prop := f =O[𝓝 0] fun x => ‖x‖ ^ N

theorem pow_isBigO_pow {M N : ℕ} (h : M ≤ N) :
    (fun x : E3 => ‖x‖ ^ N) =O[𝓝 0] fun x => ‖x‖ ^ M := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E3) one_pos] with x hx
  rw [mem_ball_zero_iff] at hx
  simp only [norm_pow, norm_norm, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hx.le h

theorem IsO.mono {f : E3 → F} {N M : ℕ} (hf : IsO f N) (h : M ≤ N) : IsO f M :=
  hf.trans (pow_isBigO_pow h)

theorem IsO.add {f g : E3 → F} {N : ℕ} (hf : IsO f N) (hg : IsO g N) :
    IsO (fun x => f x + g x) N := IsBigO.add hf hg

theorem IsO.sub {f g : E3 → F} {N : ℕ} (hf : IsO f N) (hg : IsO g N) :
    IsO (fun x => f x - g x) N := IsBigO.sub hf hg

theorem IsO.neg {f : E3 → F} {N : ℕ} (hf : IsO f N) : IsO (fun x => -f x) N :=
  IsBigO.neg_left hf

theorem IsO.const_smul [NormedSpace ℝ F] {f : E3 → F} {N : ℕ} (c : ℝ) (hf : IsO f N) :
    IsO (fun x => c • f x) N := IsBigO.const_smul_left hf c

theorem IsO.congr {f g : E3 → F} {N : ℕ} (hf : IsO f N) (h : f =ᶠ[𝓝 0] g) : IsO g N :=
  IsBigO.congr' hf h EventuallyEq.rfl

theorem isO_zero (N : ℕ) : IsO (fun _ : E3 => (0 : F)) N :=
  isBigO_zero (fun x : E3 => ‖x‖ ^ N) (𝓝 0)

theorem IsO.sum {ι : Type*} (s : Finset ι) {f : ι → E3 → F} {N : ℕ} (hf : ∀ i ∈ s, IsO (f i) N) :
    IsO (fun x => ∑ i ∈ s, f i x) N := by
  have h := IsBigO.sum hf
  refine IsBigO.congr' h (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp

theorem isO_zero_of_continuousAt {f : E3 → F} (hf : ContinuousAt f 0) : IsO f 0 := by
  have h : f =O[𝓝 0] fun _ : E3 => (1 : ℝ) := hf.tendsto.isBigO_one ℝ
  refine IsBigO.trans h (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
  simp

theorem IsO.mul {f g : E3 → ℝ} {N M : ℕ} (hf : IsO f N) (hg : IsO g M) :
    IsO (fun x => f x * g x) (N + M) := by
  have h := IsBigO.mul hf hg
  simp only [IsO, pow_add]
  exact h

theorem isO_coord (a : Fin 3) : IsO (fun x : E3 => x a) 1 := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
  simp only [pow_one, norm_norm, one_mul]
  exact norm_le_pi_norm x a

/-- The vanishing order of `s = Σ xᵢ²`. -/
theorem isO_sqR : IsO sqR 2 := by
  have h : IsO (fun x : E3 => ∑ i : Fin 3, x i * x i) 2 :=
    IsO.sum _ fun i _ => (isO_coord i).mul (isO_coord i)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [sqR, sq]

/-- `‖x‖² ≤ s(x)` for the sup norm. -/
theorem norm_sq_le_sqR (x : E3) : ‖x‖ ^ 2 ≤ sqR x := by
  obtain ⟨i, hi⟩ : ∃ i, ‖x‖ = |x i| := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ‖x i‖₊
    refine ⟨i, ?_⟩
    rw [← Real.norm_eq_abs, ← coe_nnNorm, ← coe_nnNorm, Pi.nnNorm_def, ← Finset.sup'_eq_sup
      Finset.univ_nonempty, hi]
  rw [hi, sq_abs]
  unfold sqR
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Division by `s`**: if `s h = O(‖x‖ᴹ⁺²)` and `h` is continuous at `0`, then `h = O(‖x‖ᴹ)`. -/
theorem isO_of_sqR_mul {h : E3 → ℝ} (hc : ContinuousAt h 0) {M : ℕ}
    (H : IsO (fun x => sqR x * h x) (M + 2)) : IsO h M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact isO_zero_of_continuousAt hc
  obtain ⟨C, hC⟩ := H.bound
  have hC' : ∀ᶠ x in 𝓝 (0 : E3), x ≠ 0 → |h x| ≤ C * ‖x‖ ^ M := by
    filter_upwards [hC] with x hx hx0
    have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
    have hs := norm_sq_le_sqR x
    simp only [Real.norm_eq_abs, norm_pow, abs_norm, abs_mul] at hx
    have hs0 : (0 : ℝ) ≤ sqR x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    rw [abs_of_nonneg hs0] at hx
    have h1 : ‖x‖ ^ 2 * |h x| ≤ ‖x‖ ^ 2 * (C * ‖x‖ ^ M) := by
      calc ‖x‖ ^ 2 * |h x| ≤ sqR x * |h x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ C * ‖x‖ ^ (M + 2) := hx
        _ = ‖x‖ ^ 2 * (C * ‖x‖ ^ M) := by ring
    exact le_of_mul_le_mul_left h1 hpos
  have h0 : h 0 = 0 := by
    have ht : Tendsto (fun x => |h x|) (𝓝[≠] (0 : E3)) (𝓝 |h 0|) :=
      (continuous_abs.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun x : E3 => C * ‖x‖ ^ M) (𝓝[≠] (0 : E3)) (𝓝 0) := by
      have : Tendsto (fun x : E3 => C * ‖x‖ ^ M) (𝓝 (0 : E3)) (𝓝 (C * ‖(0 : E3)‖ ^ M)) :=
        (continuous_const.mul (continuous_norm.pow M)).continuousAt.tendsto
      rw [norm_zero, zero_pow hM.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hle : |h 0| ≤ 0 := le_of_tendsto_of_tendsto ht hb
      (eventually_nhdsWithin_iff.mpr (hC'.mono fun x hx hx0 => hx hx0))
    exact abs_nonpos_iff.mp hle
  refine IsBigO.of_bound C ?_
  filter_upwards [hC'] with x hx
  by_cases hx0 : x = 0
  · subst hx0; simp [h0, zero_pow hM.ne']
  · simpa [Real.norm_eq_abs] using hx hx0

end Order

/-! ### Vanishing order and Taylor jets of analytic germs -/

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem diag_eq_zero_of_isO {f : E3 → F} {p : FormalMultilinearSeries ℝ E3 F}
    (hp : HasFPowerSeriesAt f p 0) {N : ℕ} (hf : IsO f N) :
    ∀ k < N, ∀ y, (p k fun _ => y) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk y
  have psum : p.partialSum (k + 1) = fun y => p k fun _ => y := by
    funext z
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro j hj
    exact ih j (Finset.mem_range.mp hj) (by have := Finset.mem_range.mp hj; omega) z
  have h1 := hp.isBigO_sub_partialSum_pow (k + 1)
  simp only [zero_add, psum] at h1
  have h2 : IsO f (k + 1) := hf.mono (by omega)
  have h3 : IsO (fun y => f y - (f y - p k fun _ => y)) (k + 1) := h2.sub h1
  have h4 : (fun y => p k fun _ => y) =O[𝓝 0] fun y : E3 => ‖y‖ ^ (k + 1) := by
    refine IsBigO.congr' h3 (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    simp
  exact h4.continuousMultilinearMap_apply_eq_zero y

omit [CompleteSpace F] in
theorem isO_of_diag {f : E3 → F} {p : FormalMultilinearSeries ℝ E3 F}
    (hp : HasFPowerSeriesAt f p 0) {N : ℕ} (h : ∀ k < N, ∀ y, (p k fun _ => y) = 0) : IsO f N := by
  have h1 := hp.isBigO_sub_partialSum_pow N
  have hps : p.partialSum N = 0 := funext fun y =>
    Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.mp hk) y
  simp only [zero_add, hps, Pi.zero_apply, sub_zero] at h1
  exact h1

theorem iteratedFDeriv_eq_zero_iff_diag {f : E3 → F} {p : FormalMultilinearSeries ℝ E3 F}
    {r : ENNReal} (hp : HasFPowerSeriesOnBall f p 0 r) (k : ℕ) :
    iteratedFDeriv ℝ k f 0 = 0 ↔ ∀ y, (p k fun _ => y) = 0 := by
  constructor
  · intro h y
    have e := hp.factorial_smul y k
    rw [h, zero_apply, ← Nat.cast_smul_eq_nsmul ℝ] at e
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast k.factorial_ne_zero)
  · intro h
    ext v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, ← (p k).iteratedFDeriv_comp_diagonal 0 v]
    have hz : (fun x : E3 => p k fun _ => x) = fun _ => 0 := funext h
    rw [hz]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      rfl

/-- **Vanishing order and jets**: an analytic germ is `O(‖x‖ᴺ)` exactly when its iterated
derivatives of order `< N` vanish at the origin. -/
theorem isO_iff_jets {f : E3 → F} (hf : AnalyticAt ℝ f 0) {N : ℕ} :
    IsO f N ↔ ∀ k < N, iteratedFDeriv ℝ k f 0 = 0 := by
  obtain ⟨p, r, hp⟩ := hf
  constructor
  · intro h k hk
    exact (iteratedFDeriv_eq_zero_iff_diag hp k).2 (diag_eq_zero_of_isO hp.hasFPowerSeriesAt h k hk)
  · intro h
    exact isO_of_diag hp.hasFPowerSeriesAt fun k hk => (iteratedFDeriv_eq_zero_iff_diag hp k).1 (h k hk)

/-- Differentiating an analytic germ lowers its vanishing order by one. -/
theorem isO_fderiv {f : E3 → F} (hf : AnalyticAt ℝ f 0) {N : ℕ} (h : IsO f (N + 1)) :
    IsO (fderiv ℝ f) N := by
  rw [isO_iff_jets hf.fderiv]
  intro k hk
  have hj := (isO_iff_jets hf).1 h (k + 1) (by omega)
  ext v w
  have e := congrArg (fun T => T (Fin.snoc v w)) hj
  simp only [zero_apply] at e
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] at e
  simpa using e

end Jets

/-! ### Coordinate derivatives of analytic germs -/

section Coordinate

theorem analyticAt_pd {f : E3 → ℝ} {x : E3} (hf : AnalyticAt ℝ f x) (a : Fin 3) :
    AnalyticAt ℝ (pd a f) x :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : E3)).analyticAt _ |>.comp hf.fderiv

theorem analyticOnNhd_pd {f : E3 → ℝ} {U : Set E3} (hf : AnalyticOnNhd ℝ f U) (a : Fin 3) :
    AnalyticOnNhd ℝ (pd a f) U := fun x hx => analyticAt_pd (hf x hx) a

theorem isO_pd {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) {N : ℕ} (h : IsO f (N + 1)) (a : Fin 3) :
    IsO (pd a f) N :=
  ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : E3)).isBigO_comp (fderiv ℝ f) (𝓝 0)).trans
    (isO_fderiv hf h)

/-- The Euler operator `E f = Σ xₐ ∂ₐ f`. -/
noncomputable def eulerF (f : E3 → ℝ) (x : E3) : ℝ := ∑ c, x c * pd c f x

theorem eulerF_eq_fderiv (f : E3 → ℝ) (x : E3) : eulerF f x = fderiv ℝ f x x := by
  have hx : x = ∑ c, x c • (Pi.single c (1 : ℝ) : E3) := by
    funext i; simp [Pi.single_apply]
  rw [congrArg (fderiv ℝ f x) hx, map_sum]
  simp [eulerF, pd, map_smul]

theorem analyticAt_eulerF {f : E3 → ℝ} {x : E3} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (eulerF f) x := by
  unfold eulerF
  have hc : ∀ c : Fin 3, AnalyticAt ℝ (fun y : E3 => y c) x := fun c =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).analyticAt x
  have h : AnalyticAt ℝ (∑ c : Fin 3, fun y : E3 => y c * pd c f y) x :=
    Finset.analyticAt_sum _ fun c _ => (hc c).mul (analyticAt_pd hf c)
  rw [Finset.sum_fn] at h
  exact h

theorem isO_eulerF {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) {N : ℕ} (h : IsO f (N + 1)) :
    IsO (eulerF f) (N + 1) := by
  have h1 : IsO (fun x => ∑ c, x c * pd c f x) (1 + N) :=
    IsO.sum _ fun c _ => (isO_coord c).mul (isO_pd hf h c)
  rw [add_comm] at h1
  exact h1

end Coordinate

/-! ### The two inversion steps -/

section Inversion

theorem eulerF_congr {f g : E3 → ℝ} (h : f =ᶠ[𝓝 0] g) : eulerF f =ᶠ[𝓝 0] eulerF g := by
  filter_upwards [h.eventually_nhds] with x hx
  simp only [eulerF, pd_congr hx]

theorem eulerF_add_eventually {f g : E3 → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    eulerF (fun y => f y + g y) =ᶠ[𝓝 0] fun x => eulerF f x + eulerF g x := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
  simp only [eulerF, pd_add hfx.differentiableAt hgx.differentiableAt, mul_add,
    Finset.sum_add_distrib]

/-- **Euler identity** for a homogeneous polynomial `x ↦ q(x, …, x)` of degree `N`. -/
theorem eulerF_diag {N : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin N => E3) ℝ) (y : E3) :
    eulerF (fun x => q fun _ => x) y = N * q fun _ => y := by
  rw [eulerF_eq_fderiv]
  have hd : HasFDerivAt (fun x : E3 => q fun _ => x)
      ((q.linearDeriv fun _ => y).comp
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E3)) y :=
    (q.hasFDerivAt fun _ => y).comp y
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E3).hasFDerivAt
  rw [hd.fderiv]
  simp [ContinuousMultilinearMap.linearDeriv_apply]

theorem analyticAt_diag {N : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin N => E3) ℝ) (y : E3) :
    AnalyticAt ℝ (fun x : E3 => q fun _ => x) y := by
  have h := (q.analyticAt (x := fun _ => y)).comp
    ((ContinuousLinearMap.pi fun _ : Fin N => ContinuousLinearMap.id ℝ E3).analyticAt y)
  exact h

/-- **Inversion of `(E - 1) E` on degree `N ≥ 2`.** -/
theorem isO_succ_of_euler {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) {N : ℕ} (hN : 2 ≤ N)
    (h : IsO f N) (hE : IsO (fun x => eulerF (eulerF f) x - eulerF f x) (N + 1)) :
    IsO f (N + 1) := by
  obtain ⟨p, r, hp⟩ := hf
  have hdiag := diag_eq_zero_of_isO hp.hasFPowerSeriesAt h
  set P : E3 → ℝ := fun x => p N fun _ => x with hP
  have hps : p.partialSum (N + 1) = P := by
    funext z
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro j hj; exact hdiag j (Finset.mem_range.mp hj) z
  have hrem : IsO (fun x => f x - P x) (N + 1) := by
    have h1 := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)
    simp only [zero_add, hps] at h1
    exact h1
  set hh : E3 → ℝ := fun x => f x - P x with hhh
  have hPan : ∀ y, AnalyticAt ℝ P y := analyticAt_diag (p N)
  have hhan : AnalyticAt ℝ hh 0 := hp.analyticAt.sub (hPan 0)
  have hE1 : IsO (eulerF hh) (N + 1) := isO_eulerF hhan hrem
  have hE2 : IsO (eulerF (eulerF hh)) (N + 1) := isO_eulerF (analyticAt_eulerF hhan) hE1
  have hEP : eulerF P = fun x => (N : ℝ) * P x := funext (eulerF_diag (p N))
  have hEEP : eulerF (eulerF P) = fun x => (N : ℝ) * ((N : ℝ) * P x) := by
    have e : (fun x => (N : ℝ) * P x) = fun x => ((N : ℝ) • p N) fun _ => x := by
      funext x; simp [hP]
    rw [hEP, e]
    funext x
    rw [eulerF_diag]
    simp [hP]
  have hf' : f = fun y => hh y + P y := by funext y; simp [hhh]
  have hEf : eulerF f =ᶠ[𝓝 0] fun x => eulerF hh x + eulerF P x := by
    rw [hf']; exact eulerF_add_eventually hhan (hPan 0)
  have hEEf : eulerF (eulerF f) =ᶠ[𝓝 0] fun x => eulerF (eulerF hh) x + eulerF (eulerF P) x :=
    (eulerF_congr hEf).trans (eulerF_add_eventually (analyticAt_eulerF hhan)
      (analyticAt_eulerF (hPan 0)))
  have hcomb : IsO (fun x => ((N : ℝ) * (N : ℝ) - N) * P x) (N + 1) := by
    refine (hE.sub (hE2.sub hE1)).congr ?_
    filter_upwards [hEf, hEEf] with x h1 h2
    rw [h1, h2, hEEP, hEP]
    ring
  have hc : ((N : ℝ) * (N : ℝ) - N) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hPO : (fun y => p N fun _ => y) =O[𝓝 0] fun y : E3 => ‖y‖ ^ (N + 1) := by
    have := hcomb.const_smul ((N : ℝ) * (N : ℝ) - N)⁻¹
    refine IsBigO.congr' this (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [smul_eq_mul, hP]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hN0 : ∀ y, (p N fun _ => y) = 0 := hPO.continuousMultilinearMap_apply_eq_zero
  refine isO_of_diag hp.hasFPowerSeriesAt fun k hk y => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact hdiag k hk y
  · exact hN0 y

/-- A continuous multilinear map on `(ℝ³)ᴺ` vanishing on all coordinate vectors is zero. -/
theorem cmm_eq_zero_of_basis {N : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin N => E3) ℝ)
    (h : ∀ i : Fin N → Fin 3, T (fun k => Pi.single (i k) 1) = 0) : T = 0 := by
  ext v
  have hv : v = fun k => ∑ c, v k c • (Pi.single c (1 : ℝ) : E3) := by
    funext k a; simp [Pi.single_apply]
  rw [hv, T.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [T.map_smul_univ, h r, smul_zero]

theorem isSymm_taylorTensor {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    IsSymm (taylorTensor n f) := by
  intro σ i
  have h := ((hf.contDiffAt (n := (⊤ : WithTop ℕ∞))).contDiffWithinAt
    (s := Set.univ)).iteratedFDerivWithin_comp_perm (uniqueDiffOn_univ (𝕜 := ℝ)) (Set.mem_univ 0)
    (fun k => (Pi.single (i k) (1 : ℝ) : E3)) σ
  rw [iteratedFDerivWithin_univ] at h
  exact h

/-- Differentiation in a coordinate direction appends a slot to the iterated derivative. -/
theorem iteratedFDeriv_pd {f : E3 → ℝ} {U : Set E3} (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    {x : E3} (hx : x ∈ U) (M : ℕ) (c : Fin 3) (w : Fin M → E3) :
    iteratedFDeriv ℝ M (pd c f) x w =
      iteratedFDeriv ℝ (M + 1) f x (Fin.snoc w (Pi.single c 1)) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hc : ContDiffOn ℝ M (fderiv ℝ f) U := hf.fderiv.contDiffOn_of_completeSpace
  rw [← iteratedFDerivWithin_of_isOpen M hU hx, ← iteratedFDerivWithin_of_isOpen M hU hx]
  exact iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn hc le_rfl hx

theorem append_cc_eq_snoc {M : ℕ} (i : Fin M → Fin 3) (c : Fin 3) :
    (fun k : Fin (M + 2) => (Pi.single (Fin.append i ![c, c] k) (1 : ℝ) : E3)) =
      Fin.snoc (Fin.snoc (fun k => (Pi.single (i k) (1 : ℝ) : E3)) (Pi.single c 1))
        (Pi.single c 1) := by
  funext k
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun k => ?_) k) k
  · have e : (Fin.last (M + 1) : Fin (M + 2)) = Fin.natAdd M (1 : Fin 2) := Fin.ext (by simp)
    rw [Fin.snoc_last, e, Fin.append_right]; rfl
  · have e : (Fin.castSucc (Fin.last M) : Fin (M + 2)) = Fin.natAdd M (0 : Fin 2) :=
      Fin.ext (by simp)
    rw [Fin.snoc_castSucc, Fin.snoc_last, e, Fin.append_right]; rfl
  · have e : (Fin.castSucc (Fin.castSucc k) : Fin (M + 2)) = Fin.castAdd 2 k := Fin.ext (by simp)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, e, Fin.append_left]

theorem analyticOnNhd_flatLap {f : E3 → ℝ} {U : Set E3} (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (flatLap f) U := fun x hx => by
  have h : AnalyticAt ℝ (∑ c : Fin 3, pd c (pd c f)) x :=
    Finset.analyticAt_sum _ fun c _ => analyticAt_pd (analyticAt_pd (hf x hx) c) c
  have e : (∑ c : Fin 3, pd c (pd c f)) = flatLap f := by
    funext y; simp [flatLap, Finset.sum_apply]
  rw [← e]; exact h

/-- **Harmonic jets are trace-free**: if `Δ f = O(‖x‖ᴹ⁺¹)` then the Taylor tensor of rank `M + 2`
at the origin is trace-free. -/
theorem isTraceFree_taylorTensor {f : E3 → ℝ} {U : Set E3} (hU : IsOpen U) (h0 : (0 : E3) ∈ U)
    (hf : AnalyticOnNhd ℝ f U) {M : ℕ} (hlap : IsO (flatLap f) (M + 1)) :
    IsTraceFree (taylorTensor (M + 2) f) := by
  refine isTraceFree_of_contrR_delta2 (isSymm_taylorTensor (hf 0 h0) _) ?_
  have hj := (isO_iff_jets (analyticOnNhd_flatLap hf 0 h0)).1 hlap M (by omega)
  ext i
  have hsum : iteratedFDeriv ℝ M (flatLap f) 0 (fun k => Pi.single (i k) 1) =
      ∑ c, iteratedFDeriv ℝ (M + 2) f 0 (fun k => Pi.single (Fin.append i ![c, c] k) 1) := by
    have e : flatLap f = fun y => ∑ c, pd c (pd c f) y := rfl
    rw [e, iteratedFDeriv_fun_sum_apply fun c _ =>
      (analyticAt_pd (analyticAt_pd (hf 0 h0) c) c).contDiffAt]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [iteratedFDeriv_pd hU (analyticOnNhd_pd hf c) h0, iteratedFDeriv_pd hU hf h0,
      append_cc_eq_snoc]
  rw [hj, zero_apply] at hsum
  simp only [contrR_apply, delta2_apply, mul_ite, mul_one, mul_zero]
  rw [sum_fun_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hsum.symm

/-- **STF inversion of the degree-`N` Taylor tensor.** -/
theorem isO_succ_of_stf {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) {N : ℕ} (h : IsO f N)
    (htf : IsTraceFree (taylorTensor N f)) (hstf : stfProj N (taylorTensor N f) = 0) :
    IsO f (N + 1) := by
  have hmem : taylorTensor N f ∈ stf N := ⟨isSymm_taylorTensor hf N, htf⟩
  have hT : taylorTensor N f = 0 := by rw [← stfProj_of_mem hmem, hstf]
  have hD : iteratedFDeriv ℝ N f 0 = 0 := cmm_eq_zero_of_basis _ fun i => by
    have := congrArg (fun T : Tensor N => T i) hT
    simpa [taylorTensor] using this
  rw [isO_iff_jets hf]
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact (isO_iff_jets hf).1 h k hk
  · exact hD

end Inversion

/-! ### Pairs of functions with controlled size and difference -/

section Pairs

/-- `f₁, f₂ = O(‖x‖ᵐ)` and `f₁ - f₂ = O(‖x‖ᵈ)`. -/
structure PairO (f₁ f₂ : E3 → ℝ) (m d : ℕ) : Prop where
  left : IsO f₁ m
  right : IsO f₂ m
  diff : IsO (fun x => f₁ x - f₂ x) d

/-- Entrywise `PairO` for matrix fields. -/
def MPairO (A₁ A₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ) (m d : ℕ) : Prop :=
  ∀ i j, PairO (fun x => A₁ x i j) (fun x => A₂ x i j) m d

/-- Entrywise `PairO` for vector fields. -/
def VPairO (v₁ v₂ : E3 → Fin 3 → ℝ) (m d : ℕ) : Prop :=
  ∀ i, PairO (fun x => v₁ x i) (fun x => v₂ x i) m d

variable {f₁ f₂ g₁ g₂ : E3 → ℝ} {m d m' d' e : ℕ}

theorem PairO.mono (h : PairO f₁ f₂ m d) (hm : e ≤ m) {d₀ : ℕ} (hd : d₀ ≤ d) :
    PairO f₁ f₂ e d₀ := ⟨h.left.mono hm, h.right.mono hm, h.diff.mono hd⟩

theorem PairO.congr_fun {g₁' g₂' : E3 → ℝ} (h : PairO f₁ f₂ m d) (e₁ : ∀ x, f₁ x = g₁' x)
    (e₂ : ∀ x, f₂ x = g₂' x) : PairO g₁' g₂' m d := by
  obtain rfl : f₁ = g₁' := funext e₁
  obtain rfl : f₂ = g₂' := funext e₂
  exact h

theorem PairO.same {f : E3 → ℝ} (hf : IsO f m) (d : ℕ) : PairO f f m d :=
  ⟨hf, hf, (isO_zero d).congr (Eventually.of_forall fun x => by simp)⟩

theorem PairO.const (c : ℝ) (d : ℕ) : PairO (fun _ => c) (fun _ => c) 0 d :=
  PairO.same (isO_zero_of_continuousAt continuousAt_const) d

theorem PairO.add (hf : PairO f₁ f₂ m d) (hg : PairO g₁ g₂ m d) :
    PairO (fun x => f₁ x + g₁ x) (fun x => f₂ x + g₂ x) m d :=
  ⟨hf.left.add hg.left, hf.right.add hg.right,
    (hf.diff.add hg.diff).congr (Eventually.of_forall fun x => by ring)⟩

theorem PairO.sub (hf : PairO f₁ f₂ m d) (hg : PairO g₁ g₂ m d) :
    PairO (fun x => f₁ x - g₁ x) (fun x => f₂ x - g₂ x) m d :=
  ⟨hf.left.sub hg.left, hf.right.sub hg.right,
    (hf.diff.sub hg.diff).congr (Eventually.of_forall fun x => by ring)⟩

theorem PairO.neg (hf : PairO f₁ f₂ m d) : PairO (fun x => -f₁ x) (fun x => -f₂ x) m d :=
  ⟨hf.left.neg, hf.right.neg, hf.diff.neg.congr (Eventually.of_forall fun x => by ring)⟩

theorem PairO.const_mul (c : ℝ) (hf : PairO f₁ f₂ m d) :
    PairO (fun x => c * f₁ x) (fun x => c * f₂ x) m d :=
  ⟨hf.left.const_smul c, hf.right.const_smul c,
    (hf.diff.const_smul c).congr (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)⟩

theorem PairO.mul (hf : PairO f₁ f₂ m d) (hg : PairO g₁ g₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') : PairO (fun x => f₁ x * g₁ x) (fun x => f₂ x * g₂ x) (m + m') e :=
  ⟨hf.left.mul hg.left, hf.right.mul hg.right,
    (((hf.diff.mul hg.left).mono he).add ((hf.right.mul hg.diff).mono he')).congr
      (Eventually.of_forall fun x => by ring)⟩

theorem PairO.sum {ι : Type*} (s : Finset ι) {f₁ f₂ : ι → E3 → ℝ}
    (h : ∀ i ∈ s, PairO (f₁ i) (f₂ i) m d) :
    PairO (fun x => ∑ i ∈ s, f₁ i x) (fun x => ∑ i ∈ s, f₂ i x) m d :=
  ⟨IsO.sum s fun i hi => (h i hi).left, IsO.sum s fun i hi => (h i hi).right,
    (IsO.sum s fun i hi => (h i hi).diff).congr
      (Eventually.of_forall fun x => by simp [Finset.sum_sub_distrib])⟩

theorem PairO.coord (a : Fin 3) (d : ℕ) : PairO (fun x => x a) (fun x => x a) 1 d :=
  PairO.same (isO_coord a) d

theorem PairO.sqR (d : ℕ) : PairO sqR sqR 2 d := PairO.same isO_sqR d

/-- Reciprocals of pairs that are continuous and nonzero at the origin. -/
theorem PairO.inv (hf : PairO f₁ f₂ 0 d) (h₁ : ContinuousAt f₁ 0) (h₂ : ContinuousAt f₂ 0)
    (h₁0 : f₁ 0 ≠ 0) (h₂0 : f₂ 0 ≠ 0) : PairO (fun x => (f₁ x)⁻¹) (fun x => (f₂ x)⁻¹) 0 d := by
  have c₁ : ContinuousAt (fun x => (f₁ x)⁻¹) 0 := h₁.inv₀ h₁0
  have c₂ : ContinuousAt (fun x => (f₂ x)⁻¹) 0 := h₂.inv₀ h₂0
  refine ⟨isO_zero_of_continuousAt c₁, isO_zero_of_continuousAt c₂, ?_⟩
  have hc : IsO (fun x => (f₁ x)⁻¹ * (f₂ x)⁻¹) 0 := isO_zero_of_continuousAt (c₁.mul c₂)
  have h := (hf.diff.neg.mul hc)
  rw [add_zero] at h
  refine h.congr ?_
  filter_upwards [h₁.eventually_ne h₁0, h₂.eventually_ne h₂0] with x hx₁ hx₂
  field_simp
  ring

theorem PairO.div (hf : PairO f₁ f₂ m d) (hg : PairO g₁ g₂ 0 d') (h₁ : ContinuousAt g₁ 0)
    (h₂ : ContinuousAt g₂ 0) (h₁0 : g₁ 0 ≠ 0) (h₂0 : g₂ 0 ≠ 0) (he : e ≤ d) (he' : e ≤ m + d') :
    PairO (fun x => f₁ x / g₁ x) (fun x => f₂ x / g₂ x) m e := by
  have h := hf.mul (hg.inv h₁ h₂ h₁0 h₂0) (e := e) (by omega) he'
  simpa only [add_zero, div_eq_mul_inv] using h

/-! #### Matrix and vector pairs -/

variable {A₁ A₂ B₁ B₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {v₁ v₂ w₁ w₂ : E3 → Fin 3 → ℝ}

theorem MPairO.mono (h : MPairO A₁ A₂ m d) (hm : e ≤ m) {d₀ : ℕ} (hd : d₀ ≤ d) :
    MPairO A₁ A₂ e d₀ := fun i j => (h i j).mono hm hd

theorem VPairO.mono (h : VPairO v₁ v₂ m d) (hm : e ≤ m) {d₀ : ℕ} (hd : d₀ ≤ d) :
    VPairO v₁ v₂ e d₀ := fun i => (h i).mono hm hd

theorem MPairO.congr_fun {A₁' A₂' : E3 → Matrix (Fin 3) (Fin 3) ℝ} (h : MPairO A₁ A₂ m d)
    (e₁ : ∀ x, A₁ x = A₁' x) (e₂ : ∀ x, A₂ x = A₂' x) : MPairO A₁' A₂' m d := by
  obtain rfl : A₁ = A₁' := funext e₁
  obtain rfl : A₂ = A₂' := funext e₂
  exact h

theorem MPairO.add (hA : MPairO A₁ A₂ m d) (hB : MPairO B₁ B₂ m d) :
    MPairO (fun x => A₁ x + B₁ x) (fun x => A₂ x + B₂ x) m d := fun i j => (hA i j).add (hB i j)

theorem MPairO.sub (hA : MPairO A₁ A₂ m d) (hB : MPairO B₁ B₂ m d) :
    MPairO (fun x => A₁ x - B₁ x) (fun x => A₂ x - B₂ x) m d := fun i j => (hA i j).sub (hB i j)

theorem MPairO.const_smul (c : ℝ) (hA : MPairO A₁ A₂ m d) :
    MPairO (fun x => c • A₁ x) (fun x => c • A₂ x) m d := fun i j => by
  simpa only [Matrix.smul_apply, smul_eq_mul] using (hA i j).const_mul c

theorem MPairO.smul (hf : PairO f₁ f₂ m d) (hA : MPairO A₁ A₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') : MPairO (fun x => f₁ x • A₁ x) (fun x => f₂ x • A₂ x) (m + m') e :=
  fun i j => by simpa only [Matrix.smul_apply, smul_eq_mul] using hf.mul (hA i j) he he'

theorem MPairO.mul (hA : MPairO A₁ A₂ m d) (hB : MPairO B₁ B₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') : MPairO (fun x => A₁ x * B₁ x) (fun x => A₂ x * B₂ x) (m + m') e :=
  fun i j => by
    simpa only [Matrix.mul_apply] using
      PairO.sum Finset.univ fun k _ => (hA i k).mul (hB k j) he he'

theorem MPairO.vecMulVec (hv : VPairO v₁ v₂ m d) (hw : VPairO w₁ w₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') :
    MPairO (fun x => Matrix.vecMulVec (v₁ x) (w₁ x)) (fun x => Matrix.vecMulVec (v₂ x) (w₂ x))
      (m + m') e := fun i j => by
  simpa only [Matrix.vecMulVec_apply] using (hv i).mul (hw j) he he'

theorem MPairO.trace (hA : MPairO A₁ A₂ m d) :
    PairO (fun x => (A₁ x).trace) (fun x => (A₂ x).trace) m d := by
  simpa only [Matrix.trace, Matrix.diag] using PairO.sum Finset.univ fun i _ => hA i i

theorem VPairO.mulVec (hA : MPairO A₁ A₂ m d) (hv : VPairO v₁ v₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') : VPairO (fun x => A₁ x *ᵥ v₁ x) (fun x => A₂ x *ᵥ v₂ x) (m + m') e :=
  fun i => by
    simpa only [Matrix.mulVec, dotProduct] using
      PairO.sum Finset.univ fun k _ => (hA i k).mul (hv k) he he'

theorem PairO.dot (hv : VPairO v₁ v₂ m d) (hw : VPairO w₁ w₂ m' d') (he : e ≤ d + m')
    (he' : e ≤ m + d') : PairO (fun x => v₁ x ⬝ᵥ w₁ x) (fun x => v₂ x ⬝ᵥ w₂ x) (m + m') e := by
  simpa only [dotProduct] using PairO.sum Finset.univ fun k _ => (hv k).mul (hw k) he he'

theorem VPairO.coord (d : ℕ) : VPairO (fun x => x) (fun x => x) 1 d := fun a => PairO.coord a d

theorem MPairO.const (M : Matrix (Fin 3) (Fin 3) ℝ) (d : ℕ) :
    MPairO (fun _ => M) (fun _ => M) 0 d := fun i j => PairO.const (M i j) d

end Pairs

/-! ### Analytic pairs and their coordinate derivatives -/

section AnalyticPairs

variable {f₁ f₂ : E3 → ℝ} {d : ℕ}

theorem isO_one_of_eq_zero {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0) : IsO f 1 := by
  rw [isO_iff_jets hf]
  intro k hk
  obtain rfl : k = 0 := by omega
  ext m
  rw [iteratedFDeriv_zero_apply, h0]
  rfl

theorem fderiv_eq_zero_of_pd {f : E3 → ℝ} {x : E3} (h : ∀ a, pd a f x = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hv : v = ∑ c, v c • (Pi.single c (1 : ℝ) : E3) := by
    funext i; simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  have := h c
  simp only [pd] at this
  rw [this, mul_zero]

theorem pair_of_analytic (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0)
    (hd : IsO (fun x => f₁ x - f₂ x) d) : PairO f₁ f₂ 0 d :=
  ⟨isO_zero_of_continuousAt h₁.continuousAt, isO_zero_of_continuousAt h₂.continuousAt, hd⟩

theorem pd_sub_eventually (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0) (a : Fin 3) :
    (fun x => pd a f₁ x - pd a f₂ x) =ᶠ[𝓝 0] pd a (fun x => f₁ x - f₂ x) := by
  filter_upwards [h₁.eventually_analyticAt, h₂.eventually_analyticAt] with x hx₁ hx₂
  rw [pd_sub hx₁.differentiableAt hx₂.differentiableAt]

theorem isO_pd_sub (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0)
    (hd : IsO (fun x => f₁ x - f₂ x) (d + 1)) (a : Fin 3) :
    IsO (fun x => pd a f₁ x - pd a f₂ x) d :=
  (isO_pd (h₁.sub h₂) hd a).congr (pd_sub_eventually h₁ h₂ a).symm

theorem pair_pd (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0)
    (hd : IsO (fun x => f₁ x - f₂ x) (d + 1)) (a : Fin 3) : PairO (pd a f₁) (pd a f₂) 0 d :=
  pair_of_analytic (analyticAt_pd h₁ a) (analyticAt_pd h₂ a) (isO_pd_sub h₁ h₂ hd a)

theorem eulerF_sub_eventually (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0) :
    eulerF (fun y => f₁ y - f₂ y) =ᶠ[𝓝 0] fun x => eulerF f₁ x - eulerF f₂ x := by
  filter_upwards [h₁.eventually_analyticAt, h₂.eventually_analyticAt] with x hx₁ hx₂
  simp only [eulerF, pd_sub hx₁.differentiableAt hx₂.differentiableAt, mul_sub,
    Finset.sum_sub_distrib]

theorem flatLap_sub_eventually (h₁ : AnalyticAt ℝ f₁ 0) (h₂ : AnalyticAt ℝ f₂ 0) :
    flatLap (fun y => f₁ y - f₂ y) =ᶠ[𝓝 0] fun x => flatLap f₁ x - flatLap f₂ x := by
  have e1 : ∀ i, ∀ᶠ x in 𝓝 0, pd i (fun y => f₁ y - f₂ y) =ᶠ[𝓝 x]
      fun z => pd i f₁ z - pd i f₂ z := fun i =>
    (pd_sub_eventually h₁ h₂ i).symm.eventually_nhds
  filter_upwards [e1 0, e1 1, e1 2, (analyticAt_pd h₁ 0).eventually_analyticAt,
    (analyticAt_pd h₁ 1).eventually_analyticAt, (analyticAt_pd h₁ 2).eventually_analyticAt,
    (analyticAt_pd h₂ 0).eventually_analyticAt, (analyticAt_pd h₂ 1).eventually_analyticAt,
    (analyticAt_pd h₂ 2).eventually_analyticAt] with x a0 a1 a2 b0 b1 b2 c0 c1 c2
  have key : ∀ i, (∀ᶠ z in 𝓝 x, pd i (fun y => f₁ y - f₂ y) z = pd i f₁ z - pd i f₂ z) →
      AnalyticAt ℝ (pd i f₁) x → AnalyticAt ℝ (pd i f₂) x →
      pd i (pd i fun y => f₁ y - f₂ y) x = pd i (pd i f₁) x - pd i (pd i f₂) x :=
    fun i hi hb hc => by
      rw [pd_congr hi i, pd_sub hb.differentiableAt hc.differentiableAt]
  simp only [flatLap, Fin.sum_univ_three, key 0 a0 b0 c0, key 1 a1 b1 c1, key 2 a2 b2 c2]
  ring

end AnalyticPairs

end Unrestricted

/-- **A real-analytic radial-gauge Einstein–Ernst solution** on the sup-norm ball `B(0, r)`:
`g(0) = I`, `∂g(0) = 0`, `g(x)` symmetric and invertible with `g(x) x = x`, the radial metric
equation `(E - 1) W = -2 (Π (s g - x xᵀ) + 2 s 𝒦_g(H)) + ½ W g⁻¹ W` (`W = E g`) and the two
covariant Ernst equations `s Δ_g u = (4 s (Π + s tr(g⁻¹ H)) - ½ tr(g⁻¹ W)) u` (the equations of
`IsPrescribedEndF`, with no smallness or series-space hypothesis). -/
structure IsRadialEESolution (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) : Prop where
  analytic_uM : AnalyticOnNhd ℝ uM (Metric.ball 0 r)
  analytic_uJ : AnalyticOnNhd ℝ uJ (Metric.ball 0 r)
  analytic_g : ∀ i j, AnalyticOnNhd ℝ (fun y => g y i j) (Metric.ball 0 r)
  g_zero : g 0 = 1
  dg_zero : ∀ a i j, pd a (fun y => g y i j) 0 = 0
  symm : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, (g x)ᵀ = g x
  isUnit : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, IsUnit (g x)
  gauge : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x *ᵥ x = x
  metric : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r,
    eulerMat (eulerMat g) x - eulerMat g x = metricRHS uM uJ (g x) (eulerMat g x) x
  ernst : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, ∀ u ∈ [uM, uJ],
    sqR x * covLap g (fun y => (g y)⁻¹) u x =
      (4 * sqR x * (ernstPiF uM uJ x + sqR x * ((g x)⁻¹ * ernstHF uM uJ x).trace) -
        1 / 2 * ((g x)⁻¹ * eulerMat g x).trace) * u x

namespace IsRadialEESolution

open Unrestricted

variable {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {uM uJ : (Fin 3 → ℝ) → ℝ}

theorem zero_mem (hr : 0 < r) : (0 : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) r :=
  Metric.mem_ball_self hr

theorem analyticAt_uM (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) : AnalyticAt ℝ uM 0 :=
  h.analytic_uM 0 (zero_mem hr)

theorem analyticAt_uJ (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) : AnalyticAt ℝ uJ 0 :=
  h.analytic_uJ 0 (zero_mem hr)

theorem analyticAt_g (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) (i j : Fin 3) :
    AnalyticAt ℝ (fun y => g y i j) 0 := h.analytic_g i j 0 (zero_mem hr)

theorem isO_pd_g (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) (a i j : Fin 3) :
    IsO (pd a fun y => g y i j) 1 :=
  isO_one_of_eq_zero (analyticAt_pd (h.analyticAt_g hr i j) a) (h.dg_zero a i j)

theorem isO_g_sub_one (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) (i j : Fin 3) :
    IsO (fun x => g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 2 := by
  have han : AnalyticAt ℝ (fun x => g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 :=
    (h.analyticAt_g hr i j).sub analyticAt_const
  rw [isO_iff_jets han]
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · ext m
    rw [iteratedFDeriv_zero_apply, h.g_zero, sub_self]
    rfl
  · ext m
    rw [iteratedFDeriv_one_apply, fderiv_sub_const, fderiv_eq_zero_of_pd (h.dg_zero · i j)]
    rfl

theorem continuousAt_g (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) : ContinuousAt g 0 :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (h.analyticAt_g hr i j).continuousAt

theorem continuousAt_ginv (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) :
    ContinuousAt (fun x => (g x)⁻¹) 0 := by
  have hinv : ContinuousAt Ring.inverse (g 0).det := by
    rw [h.g_zero, Matrix.det_one]
    exact NormedRing.inverse_continuousAt (1 : ℝˣ)
  exact (continuousAt_matrix_inv (g 0) hinv).comp (h.continuousAt_g hr)

theorem continuousAt_ginv_apply (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) (i j : Fin 3) :
    ContinuousAt (fun x => (g x)⁻¹ i j) 0 :=
  (continuous_apply j).continuousAt.comp
    ((continuous_apply i).continuousAt.comp (h.continuousAt_ginv hr))

theorem eventually_inv_mul (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), (g x)⁻¹ * g x = 1 ∧ g x * (g x)⁻¹ = 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) hr] with x hx
  have hu := (Matrix.isUnit_iff_isUnit_det (g x)).mp (h.isUnit x hx)
  exact ⟨Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu⟩

theorem isO_ginv_sub_one (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) (i j : Fin 3) :
    IsO (fun x => (g x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 2 := by
  have hk : IsO (fun x => ∑ k, (g x)⁻¹ i k * -(g x k j - (1 : Matrix (Fin 3) (Fin 3) ℝ) k j))
      (0 + 2) := IsO.sum _ fun k _ =>
    (isO_zero_of_continuousAt (h.continuousAt_ginv_apply hr i k)).mul (h.isO_g_sub_one hr k j).neg
  refine hk.congr ?_
  filter_upwards [h.eventually_inv_mul hr] with x hx
  have e : (g x)⁻¹ * (1 - g x) = (g x)⁻¹ - 1 := by rw [Matrix.mul_sub, hx.1, Matrix.mul_one]
  have := congrFun (congrFun e i) j
  simp only [Matrix.mul_apply, Matrix.sub_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => by ring

end IsRadialEESolution

namespace Unrestricted

local notation "E3" => Fin 3 → ℝ

/-! ### Pairs built from two solutions -/

section TwoSolutions

variable {r : ℝ} {g₁ g₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {uM₁ uJ₁ uM₂ uJ₂ : E3 → ℝ} {d : ℕ}

theorem isO_const_mul {f : E3 → ℝ} {m : ℕ} (c : ℝ) (h : IsO f m) : IsO (fun x => c * f x) m :=
  (h.const_smul c).congr (Eventually.of_forall fun x => by simp)

theorem pair_g (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) d) : MPairO g₁ g₂ 0 d :=
  fun i j => pair_of_analytic (h₁.analyticAt_g hr i j) (h₂.analyticAt_g hr i j) (hδ i j)

theorem isO_ginv_sub (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) d) (i j : Fin 3) :
    IsO (fun x => (g₁ x)⁻¹ i j - (g₂ x)⁻¹ i j) d := by
  have hk : IsO (fun x => ∑ l, (∑ k, (g₁ x)⁻¹ i k * -(g₁ x k l - g₂ x k l)) * (g₂ x)⁻¹ l j)
      (0 + d + 0) := IsO.sum _ fun l _ =>
    (IsO.sum _ fun k _ => (isO_zero_of_continuousAt (h₁.continuousAt_ginv_apply hr i k)).mul
      (hδ k l).neg).mul (isO_zero_of_continuousAt (h₂.continuousAt_ginv_apply hr l j))
  rw [add_zero, zero_add] at hk
  refine hk.congr ?_
  filter_upwards [h₁.eventually_inv_mul hr, h₂.eventually_inv_mul hr] with x hx₁ hx₂
  have e : (g₁ x)⁻¹ * (g₂ x - g₁ x) * (g₂ x)⁻¹ = (g₁ x)⁻¹ - (g₂ x)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hx₁.1, Matrix.one_mul, Matrix.mul_assoc, hx₂.2,
      Matrix.mul_one]
  have := congrFun (congrFun e i) j
  simp only [Matrix.mul_apply, Matrix.sub_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pair_ginv (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) d) :
    MPairO (fun x => (g₁ x)⁻¹) (fun x => (g₂ x)⁻¹) 0 d := fun i j =>
  ⟨isO_zero_of_continuousAt (h₁.continuousAt_ginv_apply hr i j),
    isO_zero_of_continuousAt (h₂.continuousAt_ginv_apply hr i j), isO_ginv_sub h₁ h₂ hr hδ i j⟩

theorem pair_ginv_sub_one (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) d) :
    MPairO (fun x => (g₁ x)⁻¹ - 1) (fun x => (g₂ x)⁻¹ - 1) 2 d := fun i j => by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.sub_apply] using h₁.isO_ginv_sub_one hr i j
  · simpa only [Matrix.sub_apply] using h₂.isO_ginv_sub_one hr i j
  · refine (isO_ginv_sub h₁ h₂ hr hδ i j).congr (Eventually.of_forall fun x => ?_)
    simp only [Matrix.sub_apply]; ring

theorem pair_dMat (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (d + 1)) (a : Fin 3) :
    MPairO (dMat g₁ a) (dMat g₂ a) 1 d := fun i j => by
  simp only [dMat, Matrix.of_apply]
  exact ⟨h₁.isO_pd_g hr a i j, h₂.isO_pd_g hr a i j,
    isO_pd_sub (h₁.analyticAt_g hr i j) (h₂.analyticAt_g hr i j) (hδ i j) a⟩

theorem pair_W (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδ : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (d + 1)) :
    MPairO (eulerMat g₁) (eulerMat g₂) 2 (d + 1) := fun i j => by
  have h := PairO.sum Finset.univ fun c _ =>
    (PairO.coord c (d + 1)).mul (pair_dMat h₁ h₂ hr hδ c i j) (e := d + 1) (by omega) (by omega)
  refine h.congr_fun (fun x => ?_) (fun x => ?_) <;> simp [eulerMat_apply, dMat]

/-! #### The Ernst data -/

variable {uM₁ uJ₁ uM₂ uJ₂ : E3 → ℝ} {k : ℕ}

theorem analyticAt_ernstPF {uM uJ : E3 → ℝ} {x : E3} (hM : AnalyticAt ℝ uM x)
    (hJ : AnalyticAt ℝ uJ x) : AnalyticAt ℝ (ernstPF uM uJ) x :=
  (hM.pow 2).add (hJ.pow 2)

theorem pair_ernstPF (hM₁ : AnalyticAt ℝ uM₁ 0) (hJ₁ : AnalyticAt ℝ uJ₁ 0)
    (hM₂ : AnalyticAt ℝ uM₂ 0) (hJ₂ : AnalyticAt ℝ uJ₂ 0)
    (hδM : IsO (fun x => uM₁ x - uM₂ x) d) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) d) :
    PairO (ernstPF uM₁ uJ₁) (ernstPF uM₂ uJ₂) 0 d := by
  have pM := pair_of_analytic hM₁ hM₂ hδM
  have pJ := pair_of_analytic hJ₁ hJ₂ hδJ
  have h := (pM.mul pM (e := d) (by omega) (by omega)).add (pJ.mul pJ (e := d) (by omega) (by omega))
  exact h.congr_fun (fun x => by simp [ernstPF, sq]) (fun x => by simp [ernstPF, sq])

theorem continuousAt_den {uM uJ : E3 → ℝ} (hM : AnalyticAt ℝ uM 0) (hJ : AnalyticAt ℝ uJ 0) :
    ContinuousAt (fun x => 1 + 4 * sqR x * ernstPF uM uJ x) 0 := by
  have hs : Continuous sqR := by unfold sqR; fun_prop
  exact continuousAt_const.add ((continuousAt_const.mul hs.continuousAt).mul
    (analyticAt_ernstPF hM hJ).continuousAt)

theorem den_zero {uM uJ : E3 → ℝ} : (1 + 4 * sqR 0 * ernstPF uM uJ 0) ≠ 0 := by
  simp [sqR]

theorem pair_den (hM₁ : AnalyticAt ℝ uM₁ 0) (hJ₁ : AnalyticAt ℝ uJ₁ 0)
    (hM₂ : AnalyticAt ℝ uM₂ 0) (hJ₂ : AnalyticAt ℝ uJ₂ 0)
    (hδM : IsO (fun x => uM₁ x - uM₂ x) d) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) d) :
    PairO (fun x => 1 + 4 * sqR x * ernstPF uM₁ uJ₁ x) (fun x => 1 + 4 * sqR x * ernstPF uM₂ uJ₂ x)
      0 d := by
  have hs : PairO (fun x => 4 * sqR x) (fun x => 4 * sqR x) 2 d :=
    PairO.same (isO_const_mul 4 isO_sqR) d
  have h := (PairO.const 1 d).add ((hs.mul (pair_ernstPF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ) (e := d)
    (by omega) (by omega)).mono (e := 0) (by omega) le_rfl)
  exact h

theorem pair_piF (hM₁ : AnalyticAt ℝ uM₁ 0) (hJ₁ : AnalyticAt ℝ uJ₁ 0)
    (hM₂ : AnalyticAt ℝ uM₂ 0) (hJ₂ : AnalyticAt ℝ uJ₂ 0)
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (k + 1)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (k + 1)) :
    PairO (ernstPiF uM₁ uJ₁) (ernstPiF uM₂ uJ₂) 0 (k + 1) := by
  have hp := pair_ernstPF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have hdp : ∀ a, PairO (pd a (ernstPF uM₁ uJ₁)) (pd a (ernstPF uM₂ uJ₂)) 0 k := fun a =>
    pair_pd (analyticAt_ernstPF hM₁ hJ₁) (analyticAt_ernstPF hM₂ hJ₂) hp.diff a
  have hEp := PairO.sum Finset.univ fun a _ =>
    (PairO.coord a (k + 1)).mul (hdp a) (e := k + 1) (by omega) (by omega)
  have hnum := hp.add (hEp.mono (e := 0) (by omega) le_rfl)
  have h := hnum.div (pair_den hM₁ hJ₁ hM₂ hJ₂ hδM hδJ) (continuousAt_den hM₁ hJ₁)
    (continuousAt_den hM₂ hJ₂) den_zero den_zero (e := k + 1) le_rfl (by omega)
  exact h.congr_fun (fun x => rfl) (fun x => rfl)

theorem pair_HF (hM₁ : AnalyticAt ℝ uM₁ 0) (hJ₁ : AnalyticAt ℝ uJ₁ 0)
    (hM₂ : AnalyticAt ℝ uM₂ 0) (hJ₂ : AnalyticAt ℝ uJ₂ 0)
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (k + 1)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (k + 1)) :
    MPairO (ernstHF uM₁ uJ₁) (ernstHF uM₂ uJ₂) 0 k := by
  have hp := pair_ernstPF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have dM : VPairO (fun x a => pd a uM₁ x) (fun x a => pd a uM₂ x) 0 k := fun a =>
    pair_pd hM₁ hM₂ hδM a
  have dJ : VPairO (fun x a => pd a uJ₁ x) (fun x a => pd a uJ₂ x) 0 k := fun a =>
    pair_pd hJ₁ hJ₂ hδJ a
  have dp : VPairO (fun x a => pd a (ernstPF uM₁ uJ₁) x / 2)
      (fun x a => pd a (ernstPF uM₂ uJ₂) x / 2) 0 k := fun a =>
    ((pair_pd (analyticAt_ernstPF hM₁ hJ₁) (analyticAt_ernstPF hM₂ hJ₂) hp.diff a).const_mul
      (1 / 2)).congr_fun (fun x => by ring) (fun x => by ring)
  have hs : PairO (fun x => 4 * sqR x) (fun x => 4 * sqR x) 2 (k + 3) :=
    PairO.same (isO_const_mul 4 isO_sqR) _
  have hcoef := hs.div (pair_den hM₁ hJ₁ hM₂ hJ₂ hδM hδJ) (continuousAt_den hM₁ hJ₁)
    (continuousAt_den hM₂ hJ₂) den_zero den_zero (e := k + 3) le_rfl (by omega)
  have h1 := MPairO.vecMulVec dM dM (e := k) (by omega) (by omega)
  have h2 := MPairO.vecMulVec dJ dJ (e := k) (by omega) (by omega)
  have h3 := (MPairO.smul hcoef (MPairO.vecMulVec dp dp (e := k) (by omega) (by omega)) (e := k)
    (by omega) (by omega)).mono (e := 0) (by omega) le_rfl
  exact ((h1.add h2).sub h3).congr_fun (fun x => rfl) (fun x => rfl)

end TwoSolutions

/-! #### The radial metric equation -/

section MetricStep

variable {r : ℝ} {g₁ g₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {uM₁ uJ₁ uM₂ uJ₂ : E3 → ℝ} {n : ℕ}

theorem pair_sg_xx {G₁ G₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {d : ℕ} (hG : MPairO G₁ G₂ 0 d) :
    MPairO (fun x => sqR x • G₁ x - vecMulVec x x) (fun x => sqR x • G₂ x - vecMulVec x x) 2
      (d + 2) := by
  have a : MPairO (fun x => sqR x • G₁ x) (fun x => sqR x • G₂ x) 2 (d + 2) :=
    MPairO.smul (PairO.sqR (d + 2)) hG (e := d + 2) (by omega) (by omega)
  have b : MPairO (fun x => vecMulVec x x) (fun x => vecMulVec x x) 2 (d + 2) :=
    MPairO.vecMulVec (VPairO.coord (d + 2)) (VPairO.coord (d + 2)) (e := d + 2) (by omega)
      (by omega)
  exact a.sub b

theorem pair_radialKF {G₁ G₂ H₁ H₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {k : ℕ}
    (hG : MPairO G₁ G₂ 0 (k + 1)) (hGi : MPairO (fun x => (G₁ x)⁻¹) (fun x => (G₂ x)⁻¹) 0 (k + 1))
    (hH : MPairO H₁ H₂ 0 k) :
    MPairO (fun x => radialKF x (G₁ x) (H₁ x)) (fun x => radialKF x (G₂ x) (H₂ x)) 2 (k + 2) := by
  have t1 := MPairO.smul (PairO.sqR (k + 2)) hH (e := k + 2) (by omega) (by omega)
  have hHx := VPairO.mulVec hH (VPairO.coord (k + 2)) (e := k + 1) (by omega) (by omega)
  have hdot := PairO.dot (VPairO.coord (k + 2)) hHx (e := k + 2) (by omega) (by omega)
  have t2 := MPairO.smul hdot hG (e := k + 2) (by omega) (by omega)
  have t3 := MPairO.vecMulVec (VPairO.coord (k + 2)) hHx (e := k + 2) (by omega) (by omega)
  have t4 := MPairO.vecMulVec hHx (VPairO.coord (k + 2)) (e := k + 2) (by omega) (by omega)
  have htr := ((MPairO.mul hGi hH (e := k) (by omega) (by omega)).trace).const_mul (1 / 2)
  have t5 := MPairO.smul htr (pair_sg_xx (hG.mono le_rfl (by omega : k ≤ k + 1))) (e := k + 2)
    (by omega) (by omega)
  exact (((((t1.add t2).sub t3).sub t4).sub t5)).congr_fun (fun x => rfl) (fun x => rfl)

theorem pair_metricRHS (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (n + 2))
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (n + 2)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (n + 2)) :
    MPairO (fun x => metricRHS uM₁ uJ₁ (g₁ x) (eulerMat g₁ x) x)
      (fun x => metricRHS uM₂ uJ₂ (g₂ x) (eulerMat g₂ x) x) 0 (n + 3) := by
  have hM₁ := h₁.analyticAt_uM hr
  have hJ₁ := h₁.analyticAt_uJ hr
  have hM₂ := h₂.analyticAt_uM hr
  have hJ₂ := h₂.analyticAt_uJ hr
  have hPi := pair_piF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have hH := pair_HF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have hG := pair_g h₁ h₂ hr hδg
  have hGi := pair_ginv h₁ h₂ hr hδg
  have hW := pair_W h₁ h₂ hr (d := n + 1) hδg
  have hK := pair_radialKF hG hGi hH
  have t1 := MPairO.smul hPi (pair_sg_xx hG) (e := n + 3) (by omega) (by omega)
  have t2 := (MPairO.smul (PairO.sqR (n + 3)) hK (e := n + 3) (by omega) (by omega)).const_smul 2
  have t12 := ((t1.mono (e := 0) (by omega) le_rfl).add
    (t2.mono (e := 0) (by omega) le_rfl)).const_smul (-2)
  have hWGi := MPairO.mul hW hGi (e := n + 2) (by omega) (by omega)
  have t3 := (MPairO.mul hWGi hW (e := n + 3) (by omega) (by omega)).const_smul (1 / 2)
  exact (t12.add (t3.mono (e := 0) (by omega) le_rfl)).congr_fun (fun x => rfl) (fun x => rfl)

theorem eulerMat_eulerMat_apply (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) (i j : Fin 3) :
    eulerMat (eulerMat g) x i j - eulerMat g x i j =
      eulerF (eulerF fun y => g y i j) x - eulerF (fun y => g y i j) x := by
  have e : (fun y => eulerMat g y i j) = eulerF fun y => g y i j :=
    funext fun y => eulerMat_apply g y i j
  rw [eulerMat_apply (eulerMat g), e, eulerMat_apply]
  rfl

/-- **The metric step**: if `g₁ - g₂` and `u₁ - u₂` vanish to order `n + 2`, the radial metric
equation inverts `(E - 1) E = (n + 2)(n + 1)` and `g₁ - g₂` vanishes to order `n + 3`. -/
theorem metric_step (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (n + 2))
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (n + 2)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (n + 2))
    (i j : Fin 3) : IsO (fun x => g₁ x i j - g₂ x i j) (n + 3) := by
  have ha₁ := h₁.analyticAt_g hr i j
  have ha₂ := h₂.analyticAt_g hr i j
  have hR := (pair_metricRHS h₁ h₂ hr hδg hδM hδJ i j).diff
  have hE₁ := eulerF_sub_eventually ha₁ ha₂
  have hEE := (eulerF_congr hE₁).trans
    (eulerF_sub_eventually (analyticAt_eulerF ha₁) (analyticAt_eulerF ha₂))
  refine isO_succ_of_euler (f := fun x => g₁ x i j - g₂ x i j) (ha₁.sub ha₂) (by omega)
    (hδg i j) (hR.congr ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hr, hE₁, hEE] with x hx e1 e2
  rw [e2, e1, ← h₁.metric x hx, ← h₂.metric x hx, Matrix.sub_apply, Matrix.sub_apply,
    eulerMat_eulerMat_apply, eulerMat_eulerMat_apply]
  ring

end MetricStep

/-! #### The covariant Ernst equations -/

section ErnstStep

variable {r : ℝ} {g₁ g₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {uM₁ uJ₁ uM₂ uJ₂ : E3 → ℝ} {n : ℕ}

/-- The Laplace–Beltrami operator as the flat Laplacian plus the remainder
`(g⁻¹ - I)ⁱʲ ∂ᵢ∂ⱼ u - gⁱʲ Γᵏᵢⱼ ∂ₖ u`. -/
noncomputable def lapRem (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹ - 1) i j * pd i (pd j u) x -
    ∑ i, ∑ j, (g x)⁻¹ i j * ∑ k, christoffel g (fun y => (g y)⁻¹) k i j x * pd k u x

theorem covLap_eq_flatLap_add (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (u : E3 → ℝ) (x : E3) :
    covLap g (fun y => (g y)⁻¹) u x = flatLap u x + lapRem g u x := by
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul, flatLap, lapRem, christoffel,
    Matrix.sub_apply, Matrix.one_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

theorem pair_chr (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) {d : ℕ} (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (d + 1))
    (k i j : Fin 3) :
    PairO (christoffel g₁ (fun y => (g₁ y)⁻¹) k i j) (christoffel g₂ (fun y => (g₂ y)⁻¹) k i j)
      1 d := by
  have hGi := pair_ginv h₁ h₂ hr hδg
  have hD := pair_dMat h₁ h₂ hr hδg
  have h := (PairO.sum Finset.univ fun l _ => (hGi k l).mul
    (((hD i l j).add (hD j l i)).sub (hD l i j)) (e := d) (by omega) (by omega)).const_mul (1 / 2)
  exact h.congr_fun (fun x => by simp [christoffel, chrAt]) (fun x => by simp [christoffel, chrAt])

theorem pair_lapRem (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (n + 3)) {u₁ u₂ : E3 → ℝ}
    (ha₁ : AnalyticAt ℝ u₁ 0) (ha₂ : AnalyticAt ℝ u₂ 0)
    (hδu : IsO (fun x => u₁ x - u₂ x) (n + 2)) :
    PairO (lapRem g₁ u₁) (lapRem g₂ u₂) 1 (n + 2) := by
  have hGi1 := pair_ginv_sub_one h₁ h₂ hr hδg
  have hGi := pair_ginv h₁ h₂ hr hδg
  have hdu : ∀ k, PairO (pd k u₁) (pd k u₂) 0 (n + 1) := fun k => pair_pd ha₁ ha₂ hδu k
  have hddu : ∀ i j, PairO (pd i (pd j u₁)) (pd i (pd j u₂)) 0 n := fun i j =>
    pair_pd (analyticAt_pd ha₁ j) (analyticAt_pd ha₂ j) (hdu j).diff i
  have t1 : PairO (fun x => ∑ i, ∑ j, ((g₁ x)⁻¹ - 1) i j * pd i (pd j u₁) x)
      (fun x => ∑ i, ∑ j, ((g₂ x)⁻¹ - 1) i j * pd i (pd j u₂) x) 2 (n + 2) :=
    PairO.sum _ fun i _ => PairO.sum _ fun j _ =>
      (hGi1 i j).mul (hddu i j) (e := n + 2) (by omega) (by omega)
  have t2 : PairO
      (fun x => ∑ i, ∑ j, (g₁ x)⁻¹ i j * ∑ k, christoffel g₁ (fun y => (g₁ y)⁻¹) k i j x * pd k u₁ x)
      (fun x => ∑ i, ∑ j, (g₂ x)⁻¹ i j * ∑ k, christoffel g₂ (fun y => (g₂ y)⁻¹) k i j x *
        pd k u₂ x) 1 (n + 2) :=
    PairO.sum _ fun i _ => PairO.sum _ fun j _ => (hGi i j).mul (PairO.sum _ fun k _ =>
      (pair_chr h₁ h₂ hr hδg k i j).mul (hdu k) (e := n + 2) (by omega) (by omega))
      (e := n + 2) (by omega) (by omega)
  exact ((t1.mono (e := 1) (by omega) le_rfl).sub t2).congr_fun (fun x => rfl) (fun x => rfl)

theorem pair_ernstCoef (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (n + 3))
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (n + 2)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (n + 2)) :
    PairO (fun x => 4 * sqR x * (ernstPiF uM₁ uJ₁ x + sqR x * ((g₁ x)⁻¹ * ernstHF uM₁ uJ₁ x).trace) -
        1 / 2 * ((g₁ x)⁻¹ * eulerMat g₁ x).trace)
      (fun x => 4 * sqR x * (ernstPiF uM₂ uJ₂ x + sqR x * ((g₂ x)⁻¹ * ernstHF uM₂ uJ₂ x).trace) -
        1 / 2 * ((g₂ x)⁻¹ * eulerMat g₂ x).trace) 2 (n + 3) := by
  have hM₁ := h₁.analyticAt_uM hr
  have hJ₁ := h₁.analyticAt_uJ hr
  have hM₂ := h₂.analyticAt_uM hr
  have hJ₂ := h₂.analyticAt_uJ hr
  have hPi := pair_piF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have hH := pair_HF hM₁ hJ₁ hM₂ hJ₂ hδM hδJ
  have hGi := pair_ginv h₁ h₂ hr hδg
  have hW := pair_W h₁ h₂ hr (d := n + 2) hδg
  have htr := (MPairO.mul hGi hH (e := n + 1) (by omega) (by omega)).trace
  have hstr := PairO.mul (PairO.sqR (n + 3)) htr (e := n + 3) (by omega) (by omega)
  have hsum := hPi.add (hstr.mono (e := 0) (by omega) (by omega : n + 2 ≤ n + 3))
  have hs : PairO (fun x => 4 * sqR x) (fun x => 4 * sqR x) 2 (n + 4) :=
    PairO.same (isO_const_mul 4 isO_sqR) _
  have ta := hs.mul hsum (e := n + 3) (by omega) (by omega)
  have tb := ((MPairO.mul hGi hW (e := n + 3) (by omega) (by omega)).trace).const_mul (1 / 2)
  exact ta.sub tb

/-- **The Ernst step**: if `g₁ - g₂` vanishes to order `n + 3` and the potentials to order `n + 2`,
then `Δ (u₁ - u₂) = O(‖x‖ⁿ⁺¹)`. -/
theorem ernst_step (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁) (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hr : 0 < r) (hδg : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (n + 3))
    (hδM : IsO (fun x => uM₁ x - uM₂ x) (n + 2)) (hδJ : IsO (fun x => uJ₁ x - uJ₂ x) (n + 2))
    {u₁ u₂ : E3 → ℝ} (hu₁ : u₁ ∈ [uM₁, uJ₁]) (hu₂ : u₂ ∈ [uM₂, uJ₂])
    (ha₁ : AnalyticOnNhd ℝ u₁ (Metric.ball 0 r)) (ha₂ : AnalyticOnNhd ℝ u₂ (Metric.ball 0 r))
    (hδu : IsO (fun x => u₁ x - u₂ x) (n + 2)) :
    IsO (flatLap fun x => u₁ x - u₂ x) (n + 1) := by
  have h0 := IsRadialEESolution.zero_mem hr
  have hc := pair_ernstCoef h₁ h₂ hr hδg hδM hδJ
  have hcu := hc.mul (pair_of_analytic (ha₁ 0 h0) (ha₂ 0 h0) hδu) (e := n + 3) (by omega)
    (by omega)
  have hsR := PairO.mul (PairO.sqR (n + 4)) (pair_lapRem h₁ h₂ hr hδg (ha₁ 0 h0) (ha₂ 0 h0) hδu)
    (e := n + 4) (by omega) (by omega)
  have key : IsO (fun x => sqR x * flatLap (fun x => u₁ x - u₂ x) x) (n + 1 + 2) := by
    refine (hcu.diff.sub (hsR.diff.mono (by omega))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E3) hr,
      flatLap_sub_eventually (ha₁ 0 h0) (ha₂ 0 h0)] with x hx e
    rw [e, ← h₁.ernst x hx u₁ hu₁, ← h₂.ernst x hx u₂ hu₂, covLap_eq_flatLap_add,
      covLap_eq_flatLap_add]
    ring
  have hcont : ContinuousAt (flatLap fun x => u₁ x - u₂ x) 0 :=
    (analyticOnNhd_flatLap (f := fun x => u₁ x - u₂ x) (ha₁.sub ha₂) 0 h0).continuousAt
  exact isO_of_sqR_mul hcont key

end ErnstStep

/-! #### Infinite-order vanishing and the induction on the order -/

section Induction

variable {r : ℝ} {g₁ g₂ : E3 → Matrix (Fin 3) (Fin 3) ℝ} {uM₁ uJ₁ uM₂ uJ₂ : E3 → ℝ}

theorem eventuallyEq_zero_of_isO_all {f : E3 → ℝ} (hf : AnalyticAt ℝ f 0) (h : ∀ N, IsO f N) :
    f =ᶠ[𝓝 0] 0 := by
  obtain ⟨p, ρ, hp⟩ := hf
  have hz : ∀ k y, (p k fun _ => y) = 0 := fun k =>
    diag_eq_zero_of_isO hp.hasFPowerSeriesAt (h (k + 1)) k (lt_add_one k)
  filter_upwards [Metric.eball_mem_nhds (0 : E3) hp.r_pos] with y hy
  have hs := hp.hasSum hy
  simp only [hz, zero_add] at hs
  exact hs.unique hasSum_zero

theorem taylorTensor_sub {u₁ u₂ : E3 → ℝ} {n : ℕ} (h₁ : ContDiffAt ℝ n u₁ 0)
    (h₂ : ContDiffAt ℝ n u₂ 0) :
    taylorTensor n (fun x => u₁ x - u₂ x) = taylorTensor n u₁ - taylorTensor n u₂ := by
  have e := iteratedFDeriv_sub_apply (f := u₁) (g := u₂) h₁ h₂
  ext i
  show iteratedFDeriv ℝ n (u₁ - u₂) 0 _ = iteratedFDeriv ℝ n u₁ 0 _ - iteratedFDeriv ℝ n u₂ 0 _
  rw [e]
  rfl

theorem isTraceFree_of_lt_two {n : ℕ} (hn : n < 2) (T : Tensor n) : IsTraceFree T := by
  intro i p q hpq
  exact absurd (Fin.ext (by omega)) hpq

/-- One potential step: equal STF jets and `Δ (u₁ - u₂) = O(‖x‖ᴺ⁻¹)` (for `N ≥ 2`) raise the
vanishing order of `u₁ - u₂` from `N` to `N + 1`. -/
theorem potential_step (hr : 0 < r) {u₁ u₂ : E3 → ℝ} (ha₁ : AnalyticOnNhd ℝ u₁ (Metric.ball 0 r))
    (ha₂ : AnalyticOnNhd ℝ u₂ (Metric.ball 0 r))
    (hjet : ∀ n, stfProj n (taylorTensor n u₁) = stfProj n (taylorTensor n u₂)) {N : ℕ}
    (hδ : IsO (fun x => u₁ x - u₂ x) N)
    (hlap : ∀ n, N = n + 2 → IsO (flatLap fun x => u₁ x - u₂ x) (n + 1)) :
    IsO (fun x => u₁ x - u₂ x) (N + 1) := by
  have h0 := IsRadialEESolution.zero_mem hr
  have hstf : stfProj N (taylorTensor N fun x => u₁ x - u₂ x) = 0 := by
    rw [taylorTensor_sub (ha₁ 0 h0).contDiffAt (ha₂ 0 h0).contDiffAt, map_sub, hjet, sub_self]
  have htf : IsTraceFree (taylorTensor N fun x => u₁ x - u₂ x) := by
    rcases Nat.lt_or_ge N 2 with hN | hN
    · exact isTraceFree_of_lt_two hN _
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      exact isTraceFree_taylorTensor Metric.isOpen_ball h0 (ha₁.sub ha₂) (hlap n rfl)
  exact isO_succ_of_stf ((ha₁ 0 h0).sub (ha₂ 0 h0)) hδ htf hstf

/-- **Vanishing to every order** of the differences of two solutions with equal STF jets. -/
theorem differences_isO (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂) (hr : 0 < r)
    (hM : ∀ n, stfProj n (taylorTensor n uM₁) = stfProj n (taylorTensor n uM₂))
    (hJ : ∀ n, stfProj n (taylorTensor n uJ₁) = stfProj n (taylorTensor n uJ₂)) :
    ∀ N, (∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) N) ∧ IsO (fun x => uM₁ x - uM₂ x) N ∧
      IsO (fun x => uJ₁ x - uJ₂ x) N := by
  have h0 := IsRadialEESolution.zero_mem hr
  intro N
  induction N with
  | zero =>
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · exact isO_zero_of_continuousAt ((h₁.analyticAt_g hr i j).sub (h₂.analyticAt_g hr i j)).continuousAt
    · exact isO_zero_of_continuousAt ((h₁.analyticAt_uM hr).sub (h₂.analyticAt_uM hr)).continuousAt
    · exact isO_zero_of_continuousAt ((h₁.analyticAt_uJ hr).sub (h₂.analyticAt_uJ hr)).continuousAt
  | succ N ih =>
    obtain ⟨hg, hδM, hδJ⟩ := ih
    have hg' : ∀ i j, IsO (fun x => g₁ x i j - g₂ x i j) (N + 1) := by
      intro i j
      rcases Nat.lt_or_ge N 2 with hN | hN
      · have h := (h₁.isO_g_sub_one hr i j).sub (h₂.isO_g_sub_one hr i j)
        exact (h.congr (Eventually.of_forall fun x => by ring)).mono (by omega)
      · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
        exact metric_step h₁ h₂ hr hg hδM hδJ i j
    have hlap : ∀ {u₁ u₂ : E3 → ℝ}, u₁ ∈ [uM₁, uJ₁] → u₂ ∈ [uM₂, uJ₂] →
        AnalyticOnNhd ℝ u₁ (Metric.ball 0 r) → AnalyticOnNhd ℝ u₂ (Metric.ball 0 r) →
        IsO (fun x => u₁ x - u₂ x) N →
        ∀ n, N = n + 2 → IsO (flatLap fun x => u₁ x - u₂ x) (n + 1) := by
      intro u₁ u₂ hu₁ hu₂ ha₁ ha₂ hδu n hn
      subst hn
      exact ernst_step h₁ h₂ hr hg' hδM hδJ hu₁ hu₂ ha₁ ha₂ hδu
    exact ⟨hg', potential_step hr h₁.analytic_uM h₂.analytic_uM hM hδM
        (hlap (by simp) (by simp) h₁.analytic_uM h₂.analytic_uM hδM),
      potential_step hr h₁.analytic_uJ h₂.analytic_uJ hJ hδJ
        (hlap (by simp) (by simp) h₁.analytic_uJ h₂.analytic_uJ hδJ)⟩

theorem eqOn_ball_of_isO_all {f₁ f₂ : E3 → ℝ} (h₁ : AnalyticOnNhd ℝ f₁ (Metric.ball 0 r))
    (h₂ : AnalyticOnNhd ℝ f₂ (Metric.ball 0 r)) (hr : 0 < r)
    (h : ∀ N, IsO (fun x => f₁ x - f₂ x) N) : Set.EqOn f₁ f₂ (Metric.ball 0 r) := by
  have h0 := IsRadialEESolution.zero_mem hr
  have hz := (h₁.sub h₂).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : E3) r).isPreconnected h0
    (eventuallyEq_zero_of_isO_all ((h₁ 0 h0).sub (h₂ 0 h0)) h)
  intro x hx
  have := hz hx
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

end Induction

end Unrestricted

/-- **Unrestricted analytic-germ uniqueness (Proposition 11).** Two real-analytic radial-gauge
Einstein–Ernst solutions on the same ball `B(0, r)` whose potentials have equal STF Taylor jets
`STF ∂ⁿ u(0)` in every rank coincide on the whole ball. No smallness, dilation or series-space
representation is assumed. -/
theorem analytic_radial_solution_unique {r : ℝ} {g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ} (h₁ : IsRadialEESolution r g₁ uM₁ uJ₁)
    (h₂ : IsRadialEESolution r g₂ uM₂ uJ₂)
    (hM : ∀ n, stfProj n (taylorTensor n uM₁) = stfProj n (taylorTensor n uM₂))
    (hJ : ∀ n, stfProj n (taylorTensor n uJ₁) = stfProj n (taylorTensor n uJ₂)) :
    ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x := by
  intro x hx
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
  have hd := Unrestricted.differences_isO h₁ h₂ hr hM hJ
  refine ⟨Matrix.ext fun i j => ?_, ?_, ?_⟩
  · exact Unrestricted.eqOn_ball_of_isO_all (h₁.analytic_g i j) (h₂.analytic_g i j) hr
      (fun N => (hd N).1 i j) hx
  · exact Unrestricted.eqOn_ball_of_isO_all h₁.analytic_uM h₂.analytic_uM hr
      (fun N => (hd N).2.1) hx
  · exact Unrestricted.eqOn_ball_of_isO_all h₁.analytic_uJ h₂.analytic_uJ hr
      (fun N => (hd N).2.2) hx

/-! ### Consequences: uniqueness of prescribed ends and the flat germ -/

/-- The open quarter-cube is the sup-norm ball of radius `1/4`. -/
theorem openCube_eq_ball : openCube = Metric.ball (0 : Fin 3 → ℝ) (1 / 4) := by
  ext x
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  simp [openCube, Real.norm_eq_abs]

/-- Every `IsPrescribedEndF` solution is a radial-gauge Einstein–Ernst solution on `B(0, 1/4)`. -/
theorem IsPrescribedEndF.isRadialEESolution {M J : (n : ℕ) → Tensor n} {ρ : ℝ}
    {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {uM uJ : (Fin 3 → ℝ) → ℝ}
    (h : IsPrescribedEndF M J ρ g uM uJ) : IsRadialEESolution (1 / 4) g uM uJ := by
  obtain ⟨hM, hJ, hg, h0, hd, -, -, hx⟩ := h
  rw [openCube_eq_ball] at hM hJ hg hx
  exact
    { analytic_uM := hM
      analytic_uJ := hJ
      analytic_g := hg
      g_zero := h0
      dg_zero := hd
      symm := fun x hx' => (hx x hx').1
      isUnit := fun x hx' => (hx x hx').2.1
      gauge := fun x hx' => (hx x hx').2.2.1
      metric := fun x hx' => (hx x hx').2.2.2.1
      ernst := fun x hx' => (hx x hx').2.2.2.2 }

/-- **Uniqueness of the prescribed end**: two `IsPrescribedEndF` solutions with the same data
`(M, J, ρ)` coincide on the whole open quarter-cube. -/
theorem prescribedEndF_unique {M J : (n : ℕ) → Tensor n} {ρ : ℝ}
    {g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ}
    (h₁ : IsPrescribedEndF M J ρ g₁ uM₁ uJ₁) (h₂ : IsPrescribedEndF M J ρ g₂ uM₂ uJ₂) :
    ∀ x ∈ openCube, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x := by
  rw [openCube_eq_ball]
  exact analytic_radial_solution_unique h₁.isRadialEESolution h₂.isRadialEESolution
    (fun n => (h₁.2.2.2.2.2.1 n).trans (h₂.2.2.2.2.2.1 n).symm)
    (fun n => (h₁.2.2.2.2.2.2.1 n).trans (h₂.2.2.2.2.2.2.1 n).symm)

theorem uu_pd_const_fun {n : ℕ} (a : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    pd a (fun _ : Fin n → ℝ => c) x = 0 :=
  pd_eventually_const (Eventually.of_forall fun _ => rfl) a

theorem eulerMat_const (M : Matrix (Fin 3) (Fin 3) ℝ) :
    eulerMat (fun _ : Fin 3 → ℝ => M) = fun _ => 0 := by
  funext x
  ext i j
  simp [eulerMat_apply, uu_pd_const_fun]

/-- The flat germ `g = I`, `u_M = u_J = 0` solves the radial Einstein–Ernst system. -/
theorem flat_isRadialEESolution (r : ℝ) :
    IsRadialEESolution r (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  have hp : ernstPF (fun _ : Fin 3 → ℝ => (0 : ℝ)) (fun _ => 0) = fun _ => 0 := by
    funext x; simp [ernstPF]
  have hPi : ∀ x, ernstPiF (fun _ : Fin 3 → ℝ => (0 : ℝ)) (fun _ => 0) x = 0 := fun x => by
    simp [ernstPiF, hp, uu_pd_const_fun]
  have hv : vecMulVec (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
    ext i j; simp [vecMulVec_apply]
  have hH : ∀ x, ernstHF (fun _ : Fin 3 → ℝ => (0 : ℝ)) (fun _ => 0) x = 0 := fun x => by
    simp [ernstHF, hp, uu_pd_const_fun, hv]
  have hpd0 : ∀ a : Fin 3, pd a (fun _ : Fin 3 → ℝ => (0 : ℝ)) = fun _ => 0 := fun a =>
    funext (uu_pd_const_fun a 0)
  refine
    { analytic_uM := fun _ _ => analyticAt_const
      analytic_uJ := fun _ _ => analyticAt_const
      analytic_g := fun _ _ _ _ => analyticAt_const
      g_zero := rfl
      dg_zero := fun a _ _ => uu_pd_const_fun a _ 0
      symm := fun _ _ => Matrix.transpose_one
      isUnit := fun _ _ => isUnit_one
      gauge := fun _ _ => Matrix.one_mulVec _
      metric := fun x _ => ?_
      ernst := fun x _ u hu => ?_ }
  · rw [eulerMat_const, eulerMat_const]
    simp [metricRHS, hPi, hH, radialKF]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hu
    subst hu
    simp [covLap, covLapAt, covHessAt, hpd0]

theorem taylorTensor_congr {u v : (Fin 3 → ℝ) → ℝ} (h : u =ᶠ[𝓝 0] v) (n : ℕ) :
    taylorTensor n u = taylorTensor n v := by
  ext i
  simp only [taylorTensor]
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- **Vanishing moments characterize the flat germ**: an analytic radial-gauge solution has
`STF ∂ⁿ u_M(0) = STF ∂ⁿ u_J(0) = 0` in every rank exactly when `g = I` and `u_M = u_J = 0` on the
whole ball (the Minkowski germ `V = 1`, `ω = 0`). -/
theorem zero_moments_iff_flat {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {uM uJ : (Fin 3 → ℝ) → ℝ} (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) :
    (∀ n, stfProj n (taylorTensor n uM) = 0 ∧ stfProj n (taylorTensor n uJ) = 0) ↔
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x = 1 ∧ uM x = 0 ∧ uJ x = 0 := by
  have hz : ∀ n, taylorTensor n (fun _ : Fin 3 → ℝ => (0 : ℝ)) = 0 := taylorTensor_zero_fun
  constructor
  · intro hzero
    exact analytic_radial_solution_unique h (flat_isRadialEESolution r)
      (fun n => by rw [(hzero n).1, hz, map_zero]) (fun n => by rw [(hzero n).2, hz, map_zero])
  · intro hflat n
    have hb : Metric.ball (0 : Fin 3 → ℝ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
    have eM : uM =ᶠ[𝓝 0] fun _ => 0 := Filter.eventually_of_mem hb fun x hx => (hflat x hx).2.1
    have eJ : uJ =ᶠ[𝓝 0] fun _ => 0 := Filter.eventually_of_mem hb fun x hx => (hflat x hx).2.2
    rw [taylorTensor_congr eM, taylorTensor_congr eJ, hz, map_zero]
    exact ⟨rfl, rfl⟩

/-- **Non-vacuity**: the class `IsRadialEESolution` contains the Kerr germ (`M₀ = m > 0`, `a ≠ 0`),
whose potentials do not vanish. -/
theorem exists_nonflat_radialEESolution :
    ∃ r > 0, ∃ g uM uJ, IsRadialEESolution r g uM uJ ∧ uM ≠ 0 ∧ uJ ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, ρ, -, g, uM, uJ, hE, hM, hJ⟩ :=
    kerr_function_level_witness (m := 1) (a := 1) one_pos one_ne_zero
  exact ⟨1 / 4, by norm_num, g, uM, uJ, hE.isRadialEESolution, hM, hJ⟩

/-! ### Uniqueness of the shift one-form up to an exact differential -/

section ShiftExact

open MeasureTheory Set

set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed one-form on the exterior `‖y‖ > R₀` with `‖β‖ ≤ K ‖y‖⁻²`, `‖Dβ‖ ≤ K ‖y‖⁻³`;
closedness is `Dβ(y)(u, v) = Dβ(y)(v, u)`. -/
structure DecayingClosedOneForm (β : E → E →L[ℝ] ℝ) (R₀ K : ℝ) : Prop where
  pos : 0 < R₀
  knn : 0 ≤ K
  smooth : ContDiffOn ℝ 1 β (exterior R₀)
  closed : ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ β y u v = fderiv ℝ β y v u
  decay : ∀ y ∈ exterior R₀, ‖β y‖ ≤ K / ‖y‖ ^ 2
  decay' : ∀ y ∈ exterior R₀, ‖fderiv ℝ β y‖ ≤ K / ‖y‖ ^ 3

variable {β : E → E →L[ℝ] ℝ} {R₀ K : ℝ}

namespace DecayingClosedOneForm

theorem pos_norm (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) : 0 < ‖y‖ :=
  hβ.pos.trans hy

theorem hasFDerivAt (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    HasFDerivAt β (fderiv ℝ β y) y :=
  ((hβ.smooth.differentiableOn one_ne_zero) y hy).differentiableAt
    ((isOpen_exterior R₀).mem_nhds hy) |>.hasFDerivAt

theorem continuousOn_fderiv (hβ : DecayingClosedOneForm β R₀ K) :
    ContinuousOn (fderiv ℝ β) (exterior R₀) :=
  hβ.smooth.continuousOn_fderiv_of_isOpen (isOpen_exterior R₀) le_rfl

end DecayingClosedOneForm

/-- The integrand `t ↦ β_{ty}(y)` of the radial potential. -/
noncomputable def potInt (β : E → E →L[ℝ] ℝ) (y : E) (t : ℝ) : ℝ := β (t • y) y

/-- Its derivative in `y`: `u ↦ β_{ty}(u) + t Dβ_{ty}(u)(y)`. -/
noncomputable def potIntD (β : E → E →L[ℝ] ℝ) (y : E) (t : ℝ) : E →L[ℝ] ℝ :=
  β (t • y) + t • (ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ β (t • y))

theorem potIntD_apply (y : E) (t : ℝ) (u : E) :
    potIntD β y t u = β (t • y) u + t * fderiv ℝ β (t • y) u y := by
  simp [potIntD]

/-- **The radial potential** `f(y) = -∫₁^∞ β_{ty}(y) dt`. -/
noncomputable def radialPotential (β : E → E →L[ℝ] ℝ) (y : E) : ℝ :=
  -∫ t in Ioi (1 : ℝ), potInt β y t

theorem hasFDerivAt_potInt (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : HasFDerivAt (fun x => potInt β x t) (potIntD β y t) y := by
  have hz := hβ.hasFDerivAt (smul_mem_exterior hy ht)
  have h1 : HasFDerivAt (fun x => β (t • x))
      ((fderiv ℝ β (t • y)).comp (t • ContinuousLinearMap.id ℝ E)) y :=
    hz.comp y ((hasFDerivAt_id y).const_smul t)
  refine (h1.clm_apply (hasFDerivAt_id y)).congr_fderiv ?_
  ext u
  simp [potIntD]

theorem norm_potInt_le (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : ‖potInt β y t‖ ≤ K / ‖y‖ * t ^ (-2 : ℝ) := by
  have hy0 := hβ.pos_norm hy
  have ht0 : 0 < t := by linarith
  have hd := hβ.decay _ (smul_mem_exterior hy ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd
  rw [potInt, rpow_neg_two ht0]
  calc ‖β (t • y) y‖ ≤ ‖β (t • y)‖ * ‖y‖ := (β (t • y)).le_opNorm y
    _ ≤ K / (t * ‖y‖) ^ 2 * ‖y‖ := by gcongr
    _ = K / ‖y‖ * (t ^ 2)⁻¹ := by field_simp

theorem norm_potIntD_le (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : ‖potIntD β y t‖ ≤ 2 * K / ‖y‖ ^ 2 * t ^ (-2 : ℝ) := by
  have hy0 := hβ.pos_norm hy
  have ht0 : 0 < t := by linarith
  have hd := hβ.decay _ (smul_mem_exterior hy ht)
  have hd' := hβ.decay' _ (smul_mem_exterior hy ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd hd'
  have h2 : ‖t • (ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ β (t • y))‖ ≤
      t * (K / (t * ‖y‖) ^ 3 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hc : ‖(ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ β (t • y))‖ ≤
        ‖fderiv ℝ β (t • y)‖ * ‖y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.apply_apply]
      calc ‖fderiv ℝ β (t • y) u y‖ ≤ ‖fderiv ℝ β (t • y) u‖ * ‖y‖ :=
            (fderiv ℝ β (t • y) u).le_opNorm y
        _ ≤ ‖fderiv ℝ β (t • y)‖ * ‖u‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ β (t • y)).le_opNorm u) (norm_nonneg _)
        _ = ‖fderiv ℝ β (t • y)‖ * ‖y‖ * ‖u‖ := by ring
    exact mul_le_mul_of_nonneg_left (hc.trans (by gcongr)) ht0.le
  rw [potIntD, rpow_neg_two ht0]
  calc ‖β (t • y) + t • (ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ β (t • y))‖
      ≤ K / (t * ‖y‖) ^ 2 + t * (K / (t * ‖y‖) ^ 3 * ‖y‖) :=
        (norm_add_le _ _).trans (add_le_add hd h2)
    _ = 2 * K / ‖y‖ ^ 2 * (t ^ 2)⁻¹ := by field_simp; ring

theorem continuousOn_potInt (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    ContinuousOn (potInt β y) (Ioi 1) := by
  have hc : ContinuousOn (fun t : ℝ => β (t • y)) (Ioi 1) :=
    hβ.smooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
      fun t ht => smul_mem_exterior hy (le_of_lt ht)
  exact hc.clm_apply continuousOn_const

theorem continuousOn_potIntD (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    ContinuousOn (potIntD β y) (Ioi 1) := by
  have hmaps : MapsTo (fun t : ℝ => t • y) (Ioi 1) (exterior R₀) :=
    fun t ht => smul_mem_exterior hy (le_of_lt ht)
  have hc : ContinuousOn (fun t : ℝ => β (t • y)) (Ioi 1) :=
    hβ.smooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps
  have hd : ContinuousOn (fun t : ℝ => fderiv ℝ β (t • y)) (Ioi 1) :=
    hβ.continuousOn_fderiv.comp (continuous_id.smul continuous_const).continuousOn hmaps
  exact hc.add (continuousOn_id.smul (continuousOn_const.clm_comp hd))

theorem integrable_potInt (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    Integrable (potInt β y) (volume.restrict (Ioi 1)) := by
  refine Integrable.mono' (integrableOn_rpow_neg_two.const_mul (K / ‖y‖))
    ((continuousOn_potInt hβ hy).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => norm_potInt_le hβ hy (le_of_lt ht)

theorem integrable_potIntD (hβ : DecayingClosedOneForm β R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    Integrable (potIntD β y) (volume.restrict (Ioi 1)) := by
  refine Integrable.mono' (integrableOn_rpow_neg_two.const_mul (2 * K / ‖y‖ ^ 2))
    ((continuousOn_potIntD hβ hy).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    norm_potIntD_le hβ hy (le_of_lt ht)

/-- **Differentiation under the integral sign** for the radial potential. -/
theorem hasFDerivAt_radialPotential (hβ : DecayingClosedOneForm β R₀ K) {y : E}
    (hy : y ∈ exterior R₀) :
    HasFDerivAt (radialPotential β) (-∫ t in Ioi (1 : ℝ), potIntD β y t) y := by
  have hy' : R₀ < ‖y‖ := hy
  set ε := (‖y‖ - R₀) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set ρ := (‖y‖ + R₀) / 2
  have hρ : 0 < ρ := by have := hβ.pos; positivity
  have hball : ∀ x ∈ Metric.ball y ε, x ∈ exterior R₀ ∧ ρ ≤ ‖x‖ := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    constructor
    · show R₀ < ‖x‖; linarith
    · show (‖y‖ + R₀) / 2 ≤ ‖x‖; linarith
  refine HasFDerivAt.neg (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun t => 2 * K / ρ ^ 2 * t ^ (-2 : ℝ)) (Metric.ball_mem_nhds y hε) ?_
    (integrable_potInt hβ hy) ((continuousOn_potIntD hβ hy).aestronglyMeasurable
      measurableSet_Ioi) ?_ (integrableOn_rpow_neg_two.const_mul _) ?_)
  · filter_upwards [Metric.ball_mem_nhds y hε] with x hx
    exact (continuousOn_potInt hβ (hball x hx).1).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx => ?_
    obtain ⟨hxe, hxρ⟩ := hball x hx
    refine (norm_potIntD_le hβ hxe (le_of_lt ht)).trans ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    have hK2 : 0 ≤ 2 * K := by have := hβ.knn; linarith
    gcongr
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx =>
      hasFDerivAt_potInt hβ (hball x hx).1 (le_of_lt ht)

/-- **`df = β`**: the radial potential is a primitive of the closed decaying one-form. -/
theorem fderiv_radialPotential (hβ : DecayingClosedOneForm β R₀ K) {y : E}
    (hy : y ∈ exterior R₀) : fderiv ℝ (radialPotential β) y = β y := by
  have hy0 := hβ.pos_norm hy
  rw [(hasFDerivAt_radialPotential hβ hy).fderiv]
  ext u
  have hint := integrable_potIntD hβ hy
  have hiu := hint.apply_continuousLinearMap u
  simp only [neg_apply]
  rw [ContinuousLinearMap.integral_apply hint]
  -- the integrand is the derivative of `G t = t β_{ty}(u)`
  set G : ℝ → ℝ := fun t => t * β (t • y) u
  set G' : ℝ → ℝ := fun t => β (t • y) u + t * fderiv ℝ β (t • y) y u
  have hpt : ∀ t ∈ Ioi (1 : ℝ), potIntD β y t u = G' t := fun t ht => by
    rw [potIntD_apply, hβ.closed _ (smul_mem_exterior hy (le_of_lt ht)) u y]
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt G (G' t) t := fun t ht => by
    have hz := smul_mem_exterior hy ht
    have h0 : HasDerivAt (fun s : ℝ => s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    have h1 : HasDerivAt (fun s : ℝ => β (s • y)) (fderiv ℝ β (t • y) y) t :=
      (hβ.hasFDerivAt hz).comp_hasDerivAt t h0
    have h2 : HasDerivAt (fun s : ℝ => β (s • y) u) (fderiv ℝ β (t • y) y u) t :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => s * β (s • y) u)
        (1 * β (t • y) u + t * fderiv ℝ β (t • y) y u) t := (hasDerivAt_id' t).mul h2
    exact h3.congr_deriv (by rw [one_mul])
  have hG'int : IntegrableOn G' (Ioi 1) := IntegrableOn.congr_fun hiu hpt measurableSet_Ioi
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => K * ‖u‖ / ‖y‖ ^ 2 * t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (K * ‖u‖ / ‖y‖ ^ 2)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hd := hβ.decay _ (smul_mem_exterior hy ht)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd
    have hb : |β (t • y) u| ≤ ‖β (t • y)‖ * ‖u‖ := by
      rw [← Real.norm_eq_abs]; exact (β (t • y)).le_opNorm u
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    calc t * |β (t • y) u| ≤ t * (K / (t * ‖y‖) ^ 2 * ‖u‖) := by
          gcongr; exact hb.trans (by gcongr)
      _ = K * ‖u‖ / ‖y‖ ^ 2 * t⁻¹ := by field_simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hG'int hlim
  have hsub : ∫ t in Ioi (1 : ℝ), potIntD β y t u = ∫ t in Ioi (1 : ℝ), G' t :=
    setIntegral_congr_fun measurableSet_Ioi hpt
  rw [hsub, hftc]
  simp [G]

/-- **Decay of the potential**: `|f(y)| ≤ K / ‖y‖`. -/
theorem abs_radialPotential_le (hβ : DecayingClosedOneForm β R₀ K) {y : E}
    (hy : y ∈ exterior R₀) : |radialPotential β y| ≤ K / ‖y‖ := by
  rw [radialPotential, abs_neg, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le (integrableOn_rpow_neg_two.const_mul (K / ‖y‖))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => norm_potInt_le hβ hy (le_of_lt ht))
  rwa [integral_const_mul, integral_rpow_neg_two, mul_one] at this

/-- **Uniqueness of the shift up to an exact differential** (`α ↦ α + df`, a change of time
section `t ↦ t + f`): two `C¹` shift one-forms on the exterior `‖y‖ > R₀` with the same exterior
derivative `dα₁ = dα₂` and difference decaying as `‖α₁ - α₂‖ ≤ K ‖y‖⁻²`,
`‖D(α₁ - α₂)‖ ≤ K ‖y‖⁻³` differ by `df` for a function `f` with `|f(y)| ≤ K / ‖y‖`. -/
theorem shift_unique_up_to_exact {α₁ α₂ : E → E →L[ℝ] ℝ} {R₀ K : ℝ} (hR₀ : 0 < R₀) (hK : 0 ≤ K)
    (h₁ : ContDiffOn ℝ 1 α₁ (exterior R₀)) (h₂ : ContDiffOn ℝ 1 α₂ (exterior R₀))
    (hd : ∀ y ∈ exterior R₀, ∀ u v,
      fderiv ℝ α₁ y u v - fderiv ℝ α₁ y v u = fderiv ℝ α₂ y u v - fderiv ℝ α₂ y v u)
    (hdecay : ∀ y ∈ exterior R₀, ‖α₁ y - α₂ y‖ ≤ K / ‖y‖ ^ 2)
    (hdecay' : ∀ y ∈ exterior R₀, ‖fderiv ℝ α₁ y - fderiv ℝ α₂ y‖ ≤ K / ‖y‖ ^ 3) :
    ∃ f : E → ℝ, ∀ y ∈ exterior R₀, HasFDerivAt f (α₁ y - α₂ y) y ∧ |f y| ≤ K / ‖y‖ := by
  set β : E → E →L[ℝ] ℝ := fun y => α₁ y - α₂ y with hβdef
  have hfd : ∀ y ∈ exterior R₀, fderiv ℝ β y = fderiv ℝ α₁ y - fderiv ℝ α₂ y := fun y hy => by
    have hn := (isOpen_exterior R₀).mem_nhds hy
    exact (((h₁.differentiableOn one_ne_zero) y hy).differentiableAt hn).hasFDerivAt.sub
      (((h₂.differentiableOn one_ne_zero) y hy).differentiableAt hn).hasFDerivAt |>.fderiv
  have hβ : DecayingClosedOneForm β R₀ K :=
    { pos := hR₀
      knn := hK
      smooth := h₁.sub h₂
      closed := fun y hy u v => by
        rw [hfd y hy]
        simp only [_root_.sub_apply]
        linarith [hd y hy u v]
      decay := hdecay
      decay' := fun y hy => by rw [hfd y hy]; exact hdecay' y hy }
  refine ⟨radialPotential β, fun y hy => ⟨?_, abs_radialPotential_le hβ hy⟩⟩
  have h := hasFDerivAt_radialPotential hβ hy
  rw [← (h.fderiv), fderiv_radialPotential hβ hy] at h
  exact h

end ShiftExact

end StationaryEnds
