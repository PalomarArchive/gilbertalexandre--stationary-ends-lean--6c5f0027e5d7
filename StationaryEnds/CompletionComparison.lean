module

public import StationaryEnds.PuncturedIsometry

/-!
# Lemma 12. Smooth conformal comparison and normalization at the vertex

The punctured comparison gives positive smooth multipliers. The Hessians
of the two defining factors determine their value at the vertex. The
transition acts on the chosen orthonormal frames by its actual derivative.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

variable {q qi q' qi' : Coefficients} {Ω Ω' c : Coord → ℝ} {F G : Coord → Coord}

theorem Completed.pull_hessian (a : Completed q qi Ω) (hf : ContDiffAt ℝ 2 F 0) (h0 : F 0 = 0)
    (i j : Fin 3) : pd i (pd j (fun x => Ω (F x))) 0 =
      2 * ((jacMat F 0)ᵀ * jacMat F 0) i j := by
  have hΩ : ContDiffAt ℝ 2 Ω (F 0) := by rw [h0]; exact a.regular
  have he : pd j (fun x => Ω (F x)) =ᶠ[𝓝 0] fun x =>
      ∑ m, jacMat F x m j * pd m Ω (F x) := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt.eventually (hΩ.eventually (by norm_num))] with x hx hy
    exact pd_comp (hy.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num)) j
  have hJ (m : Fin 3) := (contDiffAt_jacMat hf (m := 1)
    (by norm_num) m j).differentiableAt (by norm_num)
  have hp (m : Fin 3) : DifferentiableAt ℝ (fun x => pd m Ω (F x)) 0 :=
    (differentiableAt_pd_of_c2 hΩ m).comp 0 (hf.differentiableAt (by norm_num))
  rw [pd_congr he, pd_sum _ (fun m _ => (hJ m).fun_mul (hp m)), Matrix.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pd_mul (hJ m) (hp m), pd_comp (differentiableAt_pd_of_c2 hΩ m)
    (hf.differentiableAt (by norm_num)), h0]
  simp [a.gradient, a.hessian, Matrix.one_apply, Matrix.transpose_apply]
  ring

theorem Completed.product_hessian (a : Completed q qi Ω) (hc : ContDiffAt ℝ 2 c 0)
    (i j : Fin 3) : pd i (pd j (fun x => c x * Ω x)) 0 = 2 * c 0 * (1 : Mat) i j := by
  rw [pd2_mul hc a.regular]
  simp [a.vertex, a.gradient, a.hessian]
  ring

theorem pull_continuous (hq : SmoothMetric q' qi') (hf : ContDiffAt ℝ 2 F 0) (h0 : F 0 = 0)
    (i j : Fin 3) : ContinuousAt (fun x => pullMetric F q' x i j) 0 := by
  have hJ := contDiffAt_jacMat hf (m := 1) (by norm_num)
  have hQ (a b : Fin 3) : ContDiffAt ℝ 1 (fun x => q' (F x) a b) 0 :=
    ContDiffAt.comp (f := F) (g := fun y => q' y a b) 0
      (by rw [h0]; exact (hq.smooth a b).of_le (by norm_num)) (hf.of_le (by norm_num))
  simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply]
  exact (ContDiffAt.sum fun a _ => (ContDiffAt.sum fun b _ =>
    (hJ b i).mul (hQ b a)).mul (hJ a j)).continuousAt


theorem metric_extension (a : Completed q qi Ω) (b : Completed q' qi' Ω')
    (hf : ContDiffAt ℝ 2 F 0) (h0 : F 0 = 0) (hc : ContinuousAt c 0)
    (he : pullMetric F q' =ᶠ[𝓝[≠] 0] confMetric c q) :
    pullMetric F q' =ᶠ[𝓝 0] confMetric c q := by
  refine fill_eq he ?_
  ext i j
  have ha := pull_continuous b.smooth hf h0 i j
  have hb : ContinuousAt (fun x => confMetric c q x i j) 0 :=
    hc.mul (a.smooth.smooth i j).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left nhdsWithin_le_nhds)
    (hb.tendsto.mono_left nhdsWithin_le_nhds) (he.mono fun _ h => congrArg (fun g : Mat =>
      g i j) h)

theorem normalized (a : Completed q qi Ω) (b : Completed q' qi' Ω')
    (hf : ContDiffAt ℝ 2 F 0) (h0 : F 0 = 0) {κ : Coord → ℝ} (hk : ContDiffAt ℝ 2 κ 0)
    (hs : (fun x => Ω' (F x)) =ᶠ[𝓝 0] fun x => Real.exp (κ x) * Ω x)
    (hp : pullMetric F q' =ᶠ[𝓝 0] confMetric (fun x => Real.exp (2 * κ x)) q) :
    κ 0 = 0 ∧ (jacMat F 0)ᵀ * jacMat F 0 = 1 := by
  have he := hp.eq_of_nhds
  rw [pullMetric, confMetric, h0, b.frame, a.frame, Matrix.mul_one] at he
  have ht := pd_congr (show pd 0 (fun x => Ω' (F x)) =ᶠ[𝓝 0]
      pd 0 (fun x => Real.exp (κ x) * Ω x) from
      hs.eventuallyEq_nhds.mono fun _ hx => pd_congr hx 0) 0
  rw [b.pull_hessian hf h0, a.product_hessian hk.exp, he,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, mul_one] at ht
  have hz : κ 0 = 0 := by
    have h := Real.exp_injective (mul_left_cancel₀ two_ne_zero ht)
    linarith
  exact ⟨hz, by rw [he, hz, mul_zero, Real.exp_zero, one_smul]⟩

structure Extension (q : Coefficients) (Ω : Coord → ℝ) (q' : Coefficients) (Ω' : Coord → ℝ)
    (F : Coord → Coord) (κ : Coord → ℝ) : Prop where
  regular : ContDiffAt ℝ ∞ F 0
  scale : ContDiffAt ℝ ∞ κ 0
  vertex : F 0 = 0
  value : κ 0 = 0
  frame : (jacMat F 0)ᵀ * jacMat F 0 = 1
  factors : (fun x => Ω' (F x)) =ᶠ[𝓝 0] fun x => Real.exp (κ x) * Ω x
  pull : pullMetric F q' =ᶠ[𝓝 0] confMetric (fun x => Real.exp (2 * κ x)) q


theorem OrbitIsometry.extension (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G)
    (a : Completed q qi Ω) (b : Completed q' qi' Ω') :
    ∃ κ, Extension q Ω q' Ω' F κ := by
  obtain ⟨hf, r, hr, hc⟩ := h.smooth a b
  let c := Function.update (fun x => (Ω' (F x) / Ω x) ^ 2) 0 r
  let κ := fun x => Real.log (c x) / 2
  have hn : c 0 ≠ 0 := by simp [c, hr.ne']
  have hk : ContDiffAt ℝ ∞ κ 0 := (hc.log hn).div_const _
  have hs : ∀ᶠ x in 𝓝[≠] 0, Real.exp (κ x) = Ω' (F x) / Ω x := by
    filter_upwards [self_mem_nhdsWithin, a.positive, h.tends.eventually b.positive] with x hx hu hv
    have h' := div_pos hv hu
    unfold κ c
    rw [Function.update_of_ne hx, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _
      two_ne_zero, Real.exp_log h']
  have he : (fun x => Ω' (F x)) =ᶠ[𝓝 0] fun x => Real.exp (κ x) * Ω x := by
    refine fill_eq ?_ (by simp [h.vertex, a.vertex, b.vertex])
    filter_upwards [hs, a.positive] with x hx hu
    rw [hx, div_mul_cancel₀ _ hu.ne']
  have h₂ := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hp : pullMetric F q' =ᶠ[𝓝 0] confMetric (fun x => Real.exp (2 * κ x)) q := by
    refine metric_extension a b h₂ h.vertex ((continuousAt_const.mul hk.continuousAt).rexp) ?_
    filter_upwards [(h.transition a b).pull, hs] with x hx hs'
    rw [hx, confMetric, confMetric, two_mul, Real.exp_add, hs', sq]
  obtain ⟨hz, ho⟩ := normalized a b h₂ h.vertex (hk.of_le (by norm_num)) he hp
  exact ⟨κ, hf, hk, h.vertex, hz, ho, he, hp⟩

/-- Lemma 12 for arbitrary smooth completions with only C² defining functions. -/
theorem smooth_comparison (a : Completed q qi Ω) (b : Completed q' qi' Ω')
    (h : OrbitIsometry (physical q Ω) (physical q' Ω') F G) :
    ∃ κ κ₂', Extension q Ω q' Ω' F κ ∧ Extension q' Ω' q Ω G κ₂' ∧
      G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id := by
  obtain ⟨κ, hκ⟩ := h.extension a b
  obtain ⟨κ₂', hκ₂⟩ := h.inverse.extension b a
  exact ⟨κ, κ₂', hκ, hκ₂, h.full_left, h.full_right⟩

end

end StationaryEnds.Comparison
