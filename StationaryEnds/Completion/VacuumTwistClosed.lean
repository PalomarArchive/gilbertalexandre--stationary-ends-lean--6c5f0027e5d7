module

public import StationaryEnds.Completion.VacuumTwistAffine
public import StationaryEnds.Completion.CompactAdapter

/-!
# Closure of the twist covector in stationary vacuum

At each point an affine transformation of the whole stationary product
sets the orbit metric to the identity, the squared Killing norm to one,
and the shift to zero. Ricci covariance transports vacuum to that frame.
The mixed equations yield closure there, and the covector transformation
law returns it to the original coordinates.
-/

@[expose] public section

namespace StationaryEnds.Completion.Twist

open Matrix Filter Topology Set Eikonal
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {p : Fin 4 → ℝ} {α : Point → Point} {γ γi : Point → Eikonal.Mat} {V : Point → ℝ}
  {l : ℝ} {M : Eikonal.Mat}

/-- An affine time change and an affine spatial frame give exactly
the transformed stationary ansatz on the full product. -/
theorem stationary_pull (hv : ContDiffAt ℝ 3 V (spat p)) (hv₀ : V (spat p) ≠ 0)
    (hl : l ≠ 0) (c : Point) (M : Eikonal.Mat) (α : Point → Point)
    (γ : Point → Eikonal.Mat) :
    let Ψ := affMap (spat p) M
    pullMetric (affMap p (affA l c M)) (stat4 V α γ) =ᶠ[𝓝 0]
      stat4 (fun y => l^2 * V (Ψ y)) (formChange (spat p) M l⁻¹ c α)
        (fun y => l^2 • pullMetric Ψ γ y) := by
  intro Ψ
  have ht : Tendsto Ψ (𝓝 0) (𝓝 (spat p)) := by
    have ht := tendsto_affMap (spat p) M 0
    rwa [affMap_zero] at ht
  have he : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), V (Ψ (spat q)) ≠ 0 :=
    eventually_spat (p:=0) (by
      rw [spat_zero]
      exact ht.eventually (hv.continuousAt.eventually (isOpen_ne.mem_nhds hv₀)))
  filter_upwards [he] with q hq
  rw [pullMetric_affMap]
  change (affA l c M)ᵀ * stationaryMetric4D (V (spat (affMap p (affA l c M) q)))
    (α (spat (affMap p (affA l c M) q))) (γ (spat (affMap p (affA l c M) q))) *
    affA l c M = _
  rw [spat_affMap,affA_conj hl hq]
  change _ = stationaryMetric4D _ _ (l^2 • pullMetric (affMap (spat p) M) γ (spat q))
  rw [pullMetric_affMap]
  rfl

theorem normalize (hv : 0 < V (spat p)) (hg : (γ (spat p)).PosDef) :
    ∃ (l : ℝ) (M : Eikonal.Mat) (c : Point), 0 < l ∧ 0 < M.det ∧
      l^2 * V (affMap (spat p) M 0) = 1 ∧
      formChange (spat p) M l⁻¹ c α 0 = 0 ∧
      l^2 • pullMetric (affMap (spat p) M) γ 0 = 1 := by
  let l := (√(V (spat p)))⁻¹
  let M := l⁻¹ • frameMat (γ (spat p))
  have hl : 0 < l := inv_pos.mpr (Real.sqrt_pos.mpr hv)
  obtain ⟨ha,hb⟩ := frameMat_spec hg
  refine ⟨l,M,-(Mᵀ *ᵥ α (spat p)),hl,?_,?_,?_,?_⟩
  · unfold M
    rw [Matrix.det_smul,Fintype.card_fin]
    exact mul_pos (pow_pos (inv_pos.mpr hl) _) hb
  · unfold l
    rw [affMap_zero,inv_pow,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']
  · rw [formChange,affMap_zero,neg_add_cancel,smul_zero]
  · rw [pullMetric_affMap]
    change l^2 • (Mᵀ * γ (affMap (spat p) M 0) * M) = 1
    unfold M
    rw [affMap_zero,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,ha,smul_smul,smul_smul,show l^2 * l⁻¹ * l⁻¹ = 1 by field_simp,one_smul]

/-- The one-form `V² * dα` is closed on the stationary vacuum region.
This implication starts with four-dimensional vacuum alone. -/
theorem closed_of_vacuum (hv : ContDiffAt ℝ 3 V (spat p))
    (ha : ∀ i, ContDiffAt ℝ 3 (fun y => α y i) (spat p)) (hg : MetricC3 γ γi (spat p))
    (hv₀ : 0 < V (spat p)) (hg₀ : (γ (spat p)).PosDef)
    (hr : ∀ μ ν, ricci (stat4 V α γ) (fun q => (stat4 V α γ q)⁻¹) μ ν p = 0)
    (i j : Fin 3) :
    derivatives (dual γ V α) (spat p) i j = derivatives (dual γ V α) (spat p) j i := by
  obtain ⟨l,M,c,hl,hM,hv₁,ha₁,hg₁⟩ := normalize (α:=α) hv₀ hg₀
  let Ψ := affMap (spat p) M
  let Φ := affMap p (affA l c M)
  let U := fun y => l^2 * V (Ψ y)
  let β := formChange (spat p) M l⁻¹ c α
  let G := fun y => l^2 • pullMetric Ψ γ y
  let I := fun y => (l^2)⁻¹ • (M⁻¹ * γi (Ψ y) * M⁻¹ᵀ)
  have hΨ : Ψ 0 = spat p := affMap_zero _ _
  have hΦ : Φ 0 = p := affMap_zero _ _
  have he : MetricC3 γ γi (Ψ 0) := hΨ.symm ▸ hg
  have hu : ContDiffAt ℝ 3 V (Ψ 0) := by rw [hΨ]; exact hv
  have hβ (k : Fin 3) : ContDiffAt ℝ 3 (fun y => α y k) (Ψ 0) := by rw [hΨ]; exact ha k
  have hG : MetricC3 G I 0 :=
    (MetricC3.pull_affMap (isUnit_iff_ne_zero.mpr hM.ne') he).smul_metric (by positivity)
  have hs : ContDiffAt ℝ 3 U 0 :=
    contDiffAt_const.mul (hu.comp 0 (contDiff_affMap _ _).contDiffAt)
  have hb (k : Fin 3) : ContDiffAt ℝ 3 (fun y => β y k) 0 :=
    formChange_smooth hβ _ _ k
  have hC : MetricC3 (stat4 U β G) (stat4Inv U β I) 0 :=
    metricC3_stat4 hs (show U 0 ≠ 0 by change l^2 * V (affMap (spat p) M 0) ≠ 0; rw [hv₁]; norm_num)
      hb hG
  have ht : MetricC3 (stat4 V α γ) (stat4Inv V α γi) (Φ 0) := by
    rw [hΦ]
    exact metricC3_stat4 hv hv₀.ne' ha hg
  have hcurv (μ ν : Fin 4) : ricci (stat4 U β G) (stat4Inv U β I) μ ν 0 = 0 := by
    have hi : stat4Inv U β I =ᶠ[𝓝 0] fun q => (stat4 U β G q)⁻¹ :=
      hC.inv.mono fun _ hx => (Matrix.inv_eq_right_inv hx).symm
    rw [ricci_congr (EventuallyEq.refl _ _) hi]
    exact Punctured.vacuum_pullback (Punctured.metricC3_literal hC)
      (Punctured.metricC3_literal ht) (contDiff_affMap _ _).contDiffAt
      (stationary_pull hv hv₀.ne' hl.ne' c M α γ) (by rw [hΦ]; exact hr) μ ν
  have hclosed := normal_closed (p:=0) hs hb hG hv₁ ha₁ hg₁ hcurv
  have hd (a b : Fin 3) : ContDiffAt ℝ 1 (fun y => γ y a b) (Ψ 0) :=
    (he.smooth a b).of_le (by norm_num)
  have hp : 0 < (γ (Ψ 0)).det := by rw [hΨ]; exact hg₀.det_pos
  have h := closed_of_transform hl hM (fun k => (hβ k).of_le (by norm_num))
    (hu.of_le (by norm_num)) hd hp c hclosed i j
  rwa [affMap_zero] at h

end StationaryEnds.Completion.Twist
