module

public import StationaryEnds.PowerEstimates

/-!
# Decay of scalars preserved by an asymptotic translation

A quadratic cone and a bounded increasing function replace integration
of the flow. At a positive maximum of a weighted squared scalar, the
directional derivative along the translation field cannot vanish.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

def cone (d x : E3) (s : ℝ) (y : E3) : ℝ :=
  (⟪d,y⟫ + s) ^ 2 - ‖y - x‖ ^ 2 / 4

def barrier (d x : E3) (s : ℝ) (H : E3 → ℝ) (y : E3) : ℝ :=
  H y ^ 2 * (1 - Real.exp (-cone d x s y))

variable {d x y b c : E3} {s r : ℝ} {H : E3 → ℝ}

theorem cone_boundary (hd : ‖d‖ = 1) (hs : |s| = r) (hx : 6*r < ‖x‖) (hy : ‖y‖ = r) :
    cone d x s y < 0 := by
  have hr := norm_nonneg y
  rw [hy] at hr
  have ha := (abs_add_le ⟪d,y⟫ s).trans
    (add_le_add_left (abs_real_inner_le_norm d y) |s|)
  rw [hd, hy, hs, one_mul] at ha
  have hn := norm_sub_norm_le x y
  rw [norm_sub_rev, hy] at hn
  have hc : 4*r < ‖y-x‖ := by linarith
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  unfold cone
  nlinarith [sq_lt_sq₀ (by positivity : (0:ℝ) ≤ 4*r) (norm_nonneg _) |>.mpr hc]

theorem cone_derivative (hd : ‖b‖ / 2 < ⟪d,b⟫) (hp : 0 < cone d x s y) :
    2 * (⟪d,y⟫ + s) * ⟪d,b⟫ - 2 * ⟪y-x,b⟫ / 4 ≠ 0 := by
  have hdp : 0 < ⟪d,b⟫ := (by positivity : (0:ℝ) ≤ ‖b‖/2).trans_lt hd
  have h₁ : ‖y-x‖ < 2 * |⟪d,y⟫ + s| := by
    unfold cone at hp
    nlinarith [abs_nonneg (⟪d,y⟫ + s), sq_abs (⟪d,y⟫ + s)]
  have h₂ := (abs_real_inner_le_norm (y-x) b).trans
    (mul_le_mul_of_nonneg_left (by linarith : ‖b‖ ≤ 2 * ⟪d,b⟫) (norm_nonneg _))
  have h₃ := h₂.trans_lt (mul_lt_mul_of_pos_right h₁ (by positivity))
  intro he
  have h₄ : ⟪y-x,b⟫ = 4 * (⟪d,y⟫ + s) * ⟪d,b⟫ := by linarith
  rw [h₄, abs_mul, abs_mul, abs_of_pos hdp, abs_of_pos (by norm_num : (0:ℝ) < 4)] at h₃
  linarith

theorem barrier_pos : 0 < barrier d x s H y ↔ H y ≠ 0 ∧ 0 < cone d x s y := by
  unfold barrier
  constructor
  · intro hp
    have h := pos_of_mul_pos_right hp (sq_nonneg _)
    refine ⟨fun he => by simp [he] at hp, ?_⟩
    simpa using Real.exp_lt_one_iff.mp (sub_pos.mp h)
  · rintro ⟨h, hh⟩
    exact mul_pos (sq_pos_of_ne_zero h) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)))

theorem barrier_no_max (hd : ‖b‖ / 2 < ⟪d,b⟫) (hp : 0 < barrier d x s H y)
    (hH : DifferentiableAt ℝ H y) (hZ : fderiv ℝ H y b = 0) :
    ¬IsLocalMax (barrier d x s H) y := by
  intro hmax
  obtain ⟨hn, hc⟩ := barrier_pos.mp hp
  let p := fun t : ℝ => y + t • b
  have hp₀ : p 0 = y := by simp [p]
  have hp' : HasDerivAt p b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add y
  have hh : HasDerivAt (fun t => H (p t)) 0 0 := by
    have h : HasFDerivAt H (fderiv ℝ H y) (p 0) := by rw [hp₀]; exact hH.hasFDerivAt
    simpa only [Function.comp_def, hZ] using h.comp_hasDerivAt 0 hp'
  have hi : HasDerivAt (fun t => ⟪d,p t⟫) ⟪d,b⟫ 0 := by
    simpa [Function.comp_def] using (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt 0 hp'
  let D := 2 * (⟪d,y⟫ + s) * ⟪d,b⟫ - 2 * ⟪y-x,b⟫ / 4
  have hC : HasDerivAt (fun t => cone d x s (p t)) D 0 := by
    simpa [cone, D, hp₀] using ((hi.add_const s).pow 2).fun_sub ((hp'.sub_const x).norm_sq.div_const 4)
  have hb := (hh.pow 2).mul (hC.neg.exp.const_sub 1)
  have hm : IsLocalMax (fun t => barrier d x s H (p t)) 0 := by
    have ht : Tendsto p (𝓝 0) (𝓝 y) := hp₀ ▸ hp'.continuousAt.tendsto
    filter_upwards [ht.eventually hmax] with t ht'
    simpa only [hp₀] using ht'
  have hfalse := hm.hasDerivAt_eq_zero hb
  simp [hp₀, hn, D, Real.exp_ne_zero] at hfalse
  apply cone_derivative hd hc
  linarith

theorem barrier_le : barrier d x s H y ≤ H y ^ 2 := by
  unfold barrier
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (Real.exp_pos _).le)

theorem barrier_continuous (hh : ContinuousAt H y) : ContinuousAt (barrier d x s H) y := by
  unfold barrier cone
  fun_prop

theorem invariant_zero {B : E3 → E3} (hl : Tendsto H ADM.infinity (𝓝 0))
    (hr : 0 < r) (hd : ‖d‖ = 1)
    (h : ∀ y : E3, r ≤ ‖y‖ → DifferentiableAt ℝ H y ∧ fderiv ℝ H y (B y) = 0 ∧
      ‖B y‖ / 2 < ⟪d, B y⟫)
    (hx : 6 * r < ‖x‖) : H x = 0 := by
  by_contra hn
  let s := if 0 ≤ ⟪d,x⟫ then r else -r
  have hs : |s| = r := by unfold s; split <;> simp [abs_of_pos hr]
  have hnx : ⟪d,x⟫ + s ≠ 0 := by unfold s; split <;> linarith
  have hb : 0 < barrier d x s H x := by
    refine barrier_pos.mpr ⟨hn, ?_⟩
    simpa [cone] using sq_pos_of_ne_zero hnx
  have hh : Tendsto (fun t => H t ^ 2) ADM.infinity (𝓝 0) := by simpa using hl.pow 2
  obtain ⟨R, _, hR⟩ := ADM.eventually_iff.mp (hh.eventually (gt_mem_nhds hb))
  let T := max (R+1) ‖x‖
  let S := {z : E3 | r ≤ ‖z‖ ∧ ‖z‖ ≤ T}
  have hsx : x ∈ S := ⟨by linarith, le_max_right _ _⟩
  have hsc : IsCompact S := by
    have he : S = Metric.closedBall 0 T ∩ {z : E3 | r ≤ ‖z‖} := by ext z; simp [S, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (barrier d x s H) S := by
    intro z hz
    exact (barrier_continuous (h z hz.1).1.continuousAt).continuousWithinAt
  obtain ⟨y, hy, hm⟩ := hsc.exists_isMaxOn ⟨x, hsx⟩ hcont
  have hby := hb.trans_le (hm hsx)
  have hy₁ : r < ‖y‖ := by
    refine lt_of_le_of_ne hy.1 ?_
    intro he
    exact (cone_boundary hd hs hx he.symm).not_ge (barrier_pos.mp hby).2.le
  have hy₂ : ‖y‖ < T := by
    refine lt_of_le_of_ne hy.2 ?_
    intro he
    have hyR : R < ‖y‖ := he.symm ▸ lt_of_lt_of_le (by linarith : R < R+1) (le_max_left _ _)
    exact (hR y hyR).not_ge ((hm hsx).trans barrier_le)
  obtain ⟨hH, hz, hyb⟩ := h y hy.1
  exact barrier_no_max hyb hby hH hz (hm.isLocalMax
    ((continuous_norm.continuousAt.preimage_mem_nhds (Icc_mem_nhds hy₁ hy₂))))

theorem asymptotic_translation {B : E3 → E3} (hc : c ≠ 0)
    (hb : Tendsto B ADM.infinity (𝓝 c)) (hl : Tendsto H ADM.infinity (𝓝 0))
    (hz : ∀ᶠ y in ADM.infinity, DifferentiableAt ℝ H y ∧ fderiv ℝ H y (B y) = 0) :
    ∀ᶠ y in ADM.infinity, H y = 0 := by
  obtain ⟨d, hd, hdc⟩ := polar (norm_pos_iff.mpr hc)
  have hdi : ⟪d,c⟫ = ‖c‖ := by
    have he : ⟪d, ‖c‖ • d⟫ = ‖c‖ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hd]; ring
    rwa [hdc] at he
  have hB : ∀ᶠ y in ADM.infinity, ‖B y‖ / 2 < ⟪d, B y⟫ :=
    (hb.norm.div_const 2).eventually_lt ((tendsto_const_nhds (x := d)).inner hb)
      (by rw [hdi]; exact half_lt_self (norm_pos_iff.mpr hc))
  obtain ⟨R, hR, hr⟩ := ADM.eventually_iff.mp (hz.and hB)
  filter_upwards [ADM.eventually_gt (6 * (R+1))] with x hx
  refine invariant_zero (B := B) hl (by positivity : 0 < R+1) hd ?_ hx
  intro y hy
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hr y (by linarith)
  exact ⟨h₁, h₂, h₃⟩

def spatialInfinity : Filter Space := comap eucR atTop

theorem to_spatial : Tendsto ofLpL ADM.infinity spatialInfinity := by
  rw [spatialInfinity, tendsto_comap_iff]
  have he : eucR ∘ ofLpL = fun y : E3 => ‖y‖ := by
    ext x
    exact (norm_eq_eucR_ofLp x).symm
  rw [he]
  exact tendsto_comap

theorem from_spatial : Tendsto toLpL spatialInfinity ADM.infinity := by
  rw [ADM.infinity, tendsto_comap_iff]
  have he : (fun y : E3 => ‖y‖) ∘ toLpL = eucR := by
    ext x
    exact norm_toLp_eq_eucR x
  rw [he]
  exact tendsto_comap

theorem translated_scalar {B : Space → Space} {v : Space} {S : Space → ℝ} (hv : v ≠ 0)
    (hb : Tendsto B spatialInfinity (𝓝 v)) (hl : Tendsto S spatialInfinity (𝓝 0))
    (hz : ∀ᶠ y in spatialInfinity, DifferentiableAt ℝ S y ∧ fderiv ℝ S y (B y) = 0) :
    ∀ᶠ y in spatialInfinity, S y = 0 := by
  have hc : toLpL v ≠ 0 := by
    intro he
    have h := congrArg ofLpL he
    rw [map_zero] at h
    exact hv h
  have hd : ∀ᶠ x in ADM.infinity, DifferentiableAt ℝ (S ∘ ofLpL) x ∧
      fderiv ℝ (S ∘ ofLpL) x ((toLpL ∘ B ∘ ofLpL) x) = 0 := by
    filter_upwards [to_spatial.eventually hz] with x hx
    have he := hx.1.hasFDerivAt.comp x ofLpL.hasFDerivAt
    rw [he.fderiv]
    exact ⟨he.differentiableAt, hx.2⟩
  have h := asymptotic_translation hc (toLpL.continuous.continuousAt.tendsto.comp
    (hb.comp to_spatial)) (hl.comp to_spatial) hd
  exact from_spatial.eventually h

end

end StationaryEnds.Killing
