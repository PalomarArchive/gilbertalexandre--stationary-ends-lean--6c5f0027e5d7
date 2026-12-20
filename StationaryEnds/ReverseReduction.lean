module

public import StationaryEnds.OrbitTransport
public import StationaryEnds.FourDRicci

/-!
# Recovering the orbit equations from stationary vacuum

The time and spatial blocks of the four-dimensional Ricci tensor determine the
orbit Ricci tensor and the norm equation. Exactness of the twist gives the
second Ernst equation. In the Hansen variables these are the field equations
for a full compact completion.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open Filter Topology Matrix XSpace Unrestricted

section Jets

variable (V1 w1 : Fin 3 → ℝ) (V2 a : Fin 3 → Fin 3 → ℝ)
  (b d1 : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)

set_option maxHeartbeats 500000 in
/-- Time component of the stationary Ricci tensor in a normalized frame. -/
theorem ricJet_stationary_time
    (hd1 : ∀ i j k, d1 i j k = d1 j i k)
    (ha : ∀ k i, a k i - a i k = ∑ j, levi k i j * w1 j) :
    ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a b d1 c) 0 0 =
      (1/2) * ((∑ i, (V2 i i - ∑ k, chrAt 1 (dG3 d1) k i i * V1 k)) -
        (∑ i, V1 i ^ 2 - ∑ i, w1 i ^ 2)) := by
  have ha10 : a 1 0 = a 0 1 - w1 2 := by
    have := ha 1 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha20 : a 2 0 = a 0 2 + w1 1 := by
    have := ha 2 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha21 : a 2 1 = a 1 2 - w1 0 := by
    have := ha 2 1; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  unfold ricJet ricAt riemAt dchrJet
  simp only [eta4_conj_dG4]
  simp [chrAt, Fin.sum_univ_four, eta4, blk4, dG4, d2G4, dG3,
    Fin.sum_univ_three, Matrix.one_apply, ha10, ha20, ha21,
    hd1 1 0 0, hd1 1 0 1, hd1 2 0 0, hd1 2 0 2, hd1 2 1 1, hd1 2 1 2]
  ring

set_option maxHeartbeats 3000000 in
/-- Spatial block after subtracting the time component. No second derivative
of the shift survives in either block. -/
theorem ricJet_stationary_space
    (hV2 : ∀ k l, V2 k l = V2 l k)
    (hd1 : ∀ i j k, d1 i j k = d1 j i k)
    (ha : ∀ k i, a k i - a i k = ∑ j, levi k i j * w1 j) (i j : Fin 3) :
    ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a b d1 c) i.succ j.succ -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j *
        ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a b d1 c) 0 0 =
      ricJet 1 (dG3 d1) (d2G3 c) i j - (1/2) * (V1 i * V1 j + w1 i * w1 j) := by
  have ha10 : a 1 0 = a 0 1 - w1 2 := by
    have := ha 1 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha20 : a 2 0 = a 0 2 + w1 1 := by
    have := ha 2 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha21 : a 2 1 = a 1 2 - w1 0 := by
    have := ha 2 1; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  rw [ricJet_stationary_time V1 w1 V2 a b d1 c hd1 ha]
  unfold ricJet ricAt riemAt dchrJet
  simp only [eta4_conj_dG4]
  fin_cases i <;> fin_cases j <;>
    simp [chrAt, Fin.sum_univ_four, eta4, blk4, dG4, d2G4, dG3, d2G3,
      Fin.sum_univ_three, Matrix.one_apply, ha10, ha20, ha21] <;>
    simp only [hV2 1 0, hV2 2 0, hV2 2 1, hd1 1 0 0, hd1 1 0 1, hd1 1 0 2, hd1 2 0 0,
      hd1 2 0 1, hd1 2 0 2, hd1 2 1 0, hd1 2 1 1, hd1 2 1 2] <;>
    ring

end Jets

section Reduction

variable {V W : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

/-- The three equations in norm and twist variables at an orbit point. -/
structure OrbitEquations (γ γi : Point → Mat) (V W : Point → ℝ) (y : Point) : Prop where
  ric : ∀ i j, ricci γ γi i j y =
    (pd i V y * pd j V y + pd i W y * pd j W y) / (2 * V y ^ 2)
  norm : covLap γ γi V y = (V y)⁻¹ *
    (invQuad (γi y) (grad V y) (grad V y) - invQuad (γi y) (grad W y) (grad W y))
  twist : covLap γ γi W y = 2 * (V y)⁻¹ * invQuad (γi y) (grad V y) (grad W y)

/-- The twist potential equation follows from the commuting mixed derivatives of the shift. -/
theorem twistCurl_of_exact {y : Point}
    (hα : ∀ i, ContDiffAt ℝ 2 (fun z => α z i) y)
    (htw : ∀ᶠ z in 𝓝 y, ∀ i j,
      pd i (fun w => α w j) z - pd j (fun w => α w i) z = twistComp γ γi V W z i j) :
    twistCurl γ γi V W y = 0 := by
  have hpd : ∀ i j, DifferentiableAt ℝ (pd i (fun z => α z j)) y := fun i j =>
    differentiableAt_pd_of_c2 (hα j) i
  have he (m i j : Fin 3) : pd m (fun z => twistComp γ γi V W z i j) y =
      pd m (pd i (fun z => α z j)) y - pd m (pd j (fun z => α z i)) y := by
    have hev : (fun z => twistComp γ γi V W z i j) =ᶠ[𝓝 y]
        fun z => pd i (fun w => α w j) z - pd j (fun w => α w i) z :=
      htw.mono fun z hz => (hz i j).symm
    rw [pd_congr hev m, pd_sub (hpd i j) (hpd j i)]
  rw [twistCurl, he, he, he, pd_comm (hα 2) 0 1, pd_comm (hα 1) 0 2, pd_comm (hα 0) 1 2]
  ring

/-- Recover all three equations at a normalized point. -/
theorem orbitEquations_normal {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p))
    (hW : ContDiffAt ℝ 2 W (spat p)) (hV1 : V (spat p) = 1) (hα0 : α (spat p) = 0)
    (hγ1 : γ (spat p) = 1)
    (htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j,
      pd i (fun w => α w j) z - pd j (fun w => α w i) z = twistComp γ γi V W z i j)
    (hv : ∀ μ ν, ricci (stat4 V α γ) (stat4Inv V α γi) μ ν p = 0) :
    OrbitEquations γ γi V W (spat p) := by
  set y := spat p with hy
  have hN := hγ.metricNear
  have hγi1 : γi y = 1 := by
    have := hN.inv_mul; rw [hγ1, Matrix.mul_one] at this; exact this
  have hV0 : V y ≠ 0 := by rw [hV1]; norm_num
  have hC := metricC3_stat4 hV hV0 hα hγ
  -- the jets
  set V1 : Fin 3 → ℝ := fun k => pd k V y
  set V2 : Fin 3 → Fin 3 → ℝ := fun l k => pd l (pd k V) y
  set w1 : Fin 3 → ℝ := fun k => pd k W y
  set a : Fin 3 → Fin 3 → ℝ := fun k i => pd k (fun z => α z i) y
  set b : Fin 3 → Fin 3 → Fin 3 → ℝ := fun l k i => pd l (pd k (fun z => α z i)) y
  set d1 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => pd k (fun z => γ z i j) y
  set c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j l k => pd l (pd k (fun z => γ z i j)) y
  have hα2 : ∀ i, ContDiffAt ℝ 2 (fun z => α z i) y := fun i => (hα i).of_le (by norm_num)
  have hV2s : ∀ k l, V2 k l = V2 l k := fun k l => pd_comm (hV.of_le (by norm_num)) k l
  have hsymev : ∀ i j, (fun z => γ z i j) =ᶠ[𝓝 y] fun z => γ z j i := fun i j =>
    hγ.symm.mono fun z hz => symm_apply_of_transpose hz i j
  have hd1s : ∀ i j k, d1 i j k = d1 j i k := fun i j k => pd_congr (hsymev i j) k
  have ha : ∀ k i, a k i - a i k = ∑ j, levi k i j * w1 j := fun k i => by
    have := htw.self_of_nhds k i
    rw [twistComp_normal hγ1 hγi1 hV1] at this
    exact this
  have hdG3 : (fun l => dMat γ l y) = dG3 d1 := by funext l; ext i j; rfl
  have hd2G3 : (fun l k => d2Mat γ l k y) = d2G3 c := by funext l k; ext i j; rfl
  have hj (μ ν : Fin 4) : ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a b d1 c) μ ν = 0 := by
    have e := hv μ ν
    rw [ricci_eq_ricJet hC, show stat4Inv V α γi p = eta4 by
      rw [stat4Inv, hV1, hα0, hγi1, stationaryMetric4DInv_normal],
      dMat_stat4_normal hV hα hγ.smooth hV1 hα0 hγ1,
      d2Mat_stat4_normal hV hα hγ.smooth hV1 hα0 hγ1] at e
    exact e
  constructor
  · intro i j
    rw [ricci_eq_ricJet hγ, hγi1, hdG3, hd2G3, hV1]
    have e := ricJet_stationary_space V1 w1 V2 a b d1 c hV2s hd1s ha i j
    rw [hj, hj, mul_zero, sub_zero, eq_comm, sub_eq_zero] at e
    rw [e]
    ring
  · simp only [covLap, covLapAt, covHessAt, hγi1, hdG3, hV1, inv_one, one_mul, invQuad_one,
      grad, Matrix.one_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    have e := ricJet_stationary_time V1 w1 V2 a b d1 c hd1s ha
    rw [hj, eq_comm, mul_eq_zero, or_iff_right (by norm_num : (1/2 : ℝ) ≠ 0), sub_eq_zero] at e
    exact e
  · apply sub_eq_zero.mp
    rw [← twistCurl_normal hN hγ1 hV1 (hV.differentiableAt (by norm_num)) hW]
    exact twistCurl_of_exact hα2 htw

set_option maxHeartbeats 1500000 in
/-- Reverse stationary reduction in arbitrary spatial coordinates. We assume that
the chosen twist potential gives the curvature of the shift near the point.
Only one value of the time coordinate is needed for vacuum. -/
theorem orbitEquations_of_vacuum {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p))
    (hW : ContDiffAt ℝ 2 W (spat p)) (hVpos : 0 < V (spat p)) (hγpos : (γ (spat p)).PosDef)
    (htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j,
      pd i (fun w => α w j) z - pd j (fun w => α w i) z = twistComp γ γi V W z i j)
    (hv : ∀ μ ν, ricci (stat4 V α γ) (fun q => (stat4 V α γ q)⁻¹) μ ν p = 0) :
    OrbitEquations γ γi V W (spat p) := by
  set y0 := spat p with hy0
  -- the normalizing frame
  set l : ℝ := (√(V y0))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (Real.sqrt_pos.2 hVpos)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have hVl : V y0 = (l ^ 2)⁻¹ := by
    rw [hl, inv_pow, Real.sq_sqrt hVpos.le, inv_inv]
  obtain ⟨hL, hLdet⟩ := frameMat_spec hγpos
  set M : Matrix (Fin 3) (Fin 3) ℝ := l⁻¹ • frameMat (γ y0) with hM
  have hMdet : 0 < M.det := by
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (inv_pos.2 hl0) 3) hLdet
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hMdet.ne'
  set c : Fin 3 → ℝ := -(Mᵀ *ᵥ α y0) with hc
  set Ψ := affMap y0 M with hΨ
  have hΨ0 : Ψ 0 = y0 := affMap_zero y0 M
  have hΨd : ∀ z, DifferentiableAt ℝ Ψ z := fun z =>
    (contDiff_affMap y0 M (k := 1)).differentiable one_ne_zero z
  have hT : Tendsto Ψ (𝓝 0) (𝓝 y0) := by
    have := tendsto_affMap y0 M 0; rwa [affMap_zero] at this
  -- the normalized data
  set V' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * V (Ψ y) with hV'
  set α' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => l⁻¹ • (c + Mᵀ *ᵥ α (Ψ y)) with hα'
  set γP : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => M⁻¹ * γi (Ψ y) * M⁻¹ᵀ with hγP
  set γ' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => l ^ 2 • pullMetric Ψ γ y with hγ'
  set γi' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => (l ^ 2)⁻¹ • γP y with hγi'
  set W' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * W (Ψ y) with hW'
  have hγ0 : MetricC3 γ γi (Ψ 0) := by rw [hΨ0]; exact hγ
  have hCP : MetricC3 (pullMetric Ψ γ) γP 0 := MetricC3.pull_affMap hMu hγ0
  have hC' : MetricC3 γ' γi' 0 := hCP.smul_metric hl2
  have hV0' : ContDiffAt ℝ 3 V (Ψ 0) := by rw [hΨ0]; exact hV
  have hW0' : ContDiffAt ℝ 2 W (Ψ 0) := by rw [hΨ0]; exact hW
  have hVc : ContDiffAt ℝ 3 V' 0 :=
    contDiffAt_const.mul (hV0'.comp 0 (contDiff_affMap y0 M).contDiffAt)
  have hWc : ContDiffAt ℝ 2 W' 0 :=
    contDiffAt_const.mul (hW0'.comp 0 (contDiff_affMap y0 M).contDiffAt)
  have hαfun : ∀ i, (fun z => α' z i) = fun z => l⁻¹ * (c i + ∑ k, M k i * α (Ψ z) k) :=
    fun i => funext fun z => by
      simp only [hα', Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
  have hαc : ∀ i, ContDiffAt ℝ 3 (fun z => α' z i) 0 := fun i => by
    rw [hαfun i]
    refine contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.sum fun k _ =>
      contDiffAt_const.mul ?_))
    have : ContDiffAt ℝ 3 (fun z => α z k) (Ψ 0) := by rw [hΨ0]; exact hα k
    exact this.comp 0 (contDiff_affMap y0 M).contDiffAt
  have hV1' : V' 0 = 1 := by
    simp only [hV', hΨ0, hVl]; field_simp
  have hα0' : α' 0 = 0 := by
    simp only [hα', hΨ0, hc, neg_add_cancel, smul_zero]
  have hγ1' : γ' 0 = 1 := by
    show l ^ 2 • pullMetric (affMap y0 M) γ 0 = 1
    rw [pullMetric_affMap]
    show l ^ 2 • (Mᵀ * γ (affMap y0 M 0) * M) = 1
    rw [affMap_zero, hM, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hL, smul_smul, smul_smul]
    rw [show l ^ 2 * l⁻¹ * l⁻¹ = 1 by field_simp, one_smul]
  -- gradients of the normalized data
  have hgradV : grad V' 0 = l ^ 2 • (Mᵀ *ᵥ grad V y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hV']
    rw [pd_const_mul (f := fun x => V (Ψ x)) ((hV0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hV0'.differentiableAt (by norm_num)), affMap_zero]
  have hgradW : grad W' 0 = l ^ 2 • (Mᵀ *ᵥ grad W y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hW']
    rw [pd_const_mul (f := fun x => W (Ψ x)) ((hW0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hW0'.differentiableAt (by norm_num)), affMap_zero]
  have hPinv : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), γP z * pullMetric Ψ γ z = 1 :=
    hCP.inv.mono fun z hz => mul_eq_one_comm.mp hz
  have htw' : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), ∀ i j,
      pd i (fun w => α' w j) z - pd j (fun w => α' w i) z = twistComp γ' γi' V' W' z i j := by
    have hαev : ∀ᶠ y in 𝓝 y0, ∀ k, DifferentiableAt ℝ (fun w => α w k) y :=
      Filter.eventually_all.2 fun k => eventually_differentiableAt_of_c2 ((hα k).of_le
        (by norm_num))
    have hWev : ∀ᶠ y in 𝓝 y0, DifferentiableAt ℝ W y := eventually_differentiableAt_of_c2 hW
    filter_upwards [hT.eventually htw, hT.eventually hαev, hT.eventually hWev] with z h1 h2 h3
    intro i j
    have hpα : ∀ a b, pd a (fun w => α' w b) z =
        l⁻¹ * ∑ k, M k b * (Mᵀ *ᵥ grad (fun w => α w k) (Ψ z)) a := fun a b => by
      have hd : ∀ k, DifferentiableAt ℝ (fun w => M k b * α (Ψ w) k) z := fun k =>
        ((h2 k).comp z (hΨd z)).const_mul _
      rw [hαfun b, pd_const_mul (DifferentiableAt.fun_add (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun k _ => hd k)), pd_add (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun k _ => hd k),
        pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl), pd_sum _ fun k _ => hd k,
        zero_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pd_const_mul (f := fun w => α (Ψ w) k) ((h2 k).comp z (hΨd z)),
        pd_comp_affMap (f := fun w => α w k) (h2 k)]
    rw [hpα, hpα, show twistComp γ' γi' V' W' z i j = l⁻¹ * ∑ m, ∑ n, M m i * M n j *
      twistComp γ γi V W (Ψ z) m n from twistComp_aff hl0 hMdet h3 i j]
    simp only [← h1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad, Fin.sum_univ_three]
    ring
  -- the four-dimensional reduction
  have hC4 : MetricC3 (stat4 V α γ) (stat4Inv V α γi) p := metricC3_stat4 hV hVpos.ne' hα hγ
  have hC4' : MetricC3 (stat4 V' α' γ') (stat4Inv V' α' γi') 0 :=
    metricC3_stat4 hVc (by rw [spat_zero, hV1']; norm_num) hαc hC'
  set A := affA l c M with hA
  set Φ := affMap p A with hΦ
  have hΦ0 : Φ 0 = p := affMap_zero p A
  have hVne : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), V (Ψ (spat q)) ≠ 0 := by
    have h1 : ∀ᶠ y in 𝓝 y0, V y ≠ 0 :=
      hV.continuousAt.eventually (isOpen_ne.mem_nhds hVpos.ne')
    exact eventually_spat (p := 0) (by rw [spat_zero]; exact hT.eventually h1)
  have hpullΨ : ∀ y, pullMetric Ψ γ y = Mᵀ * γ (Ψ y) * M := fun y => by
    simp only [pullMetric, hΨ, jacMat_affMap]
  have hpull : pullMetric Φ (stat4 V α γ) =ᶠ[𝓝 0] stat4 V' α' γ' := by
    filter_upwards [hVne] with q hq
    rw [pullMetric_affMap]
    show Aᵀ * stat4 V α γ (affMap p A q) * A = stat4 V' α' γ' q
    have e1 : stat4 V α γ (affMap p A q) =
        stationaryMetric4D (V (Ψ (spat q))) (α (Ψ (spat q))) (γ (Ψ (spat q))) := by
      rw [stat4, hA, spat_affMap]
    rw [e1, hA, affA_conj hl0.ne' hq]
    show _ = stationaryMetric4D (l ^ 2 * V (Ψ (spat q))) (l⁻¹ • (c + Mᵀ *ᵥ α (Ψ (spat q))))
      (l ^ 2 • pullMetric Ψ γ (spat q))
    rw [hpullΨ]
  have hpr := fun b d => ricci_pull (hΦ0 ▸ hC4) (contDiff_affMap p A).contDiffAt
    (fun r s => (hC4'.smoothInv r s).differentiableAt (by norm_num))
    (by filter_upwards [hpull, hC4'.inv] with z h1 h2; rw [h1]; exact mul_eq_one_comm.mp h2) b d
  have hinv : stat4Inv V α γi =ᶠ[𝓝 p] fun q => (stat4 V α γ q)⁻¹ :=
    hC4.inv.mono fun _ h => (Matrix.inv_eq_right_inv h).symm
  have hv' (b d : Fin 4) : ricci (stat4 V' α' γ') (stat4Inv V' α' γi') b d 0 = 0 := by
    have e := hpr b d
    rw [ricci_congr hpull (Filter.EventuallyEq.refl _ _), affMap_zero] at e
    rw [e]
    simp only [ricci_congr (Filter.EventuallyEq.refl _ _) hinv, hv, mul_zero, Finset.sum_const_zero]
  have hnorm : OrbitEquations γ' γi' V' W' 0 :=
    orbitEquations_normal hVc hαc hC' hWc hV1' hα0' hγ1' htw' hv'
  constructor
  · let R : Mat := Matrix.of fun i j => ricci γ γi i j y0 -
      (pd i V y0 * pd j V y0 + pd i W y0 * pd j W y0) / (2 * V y0 ^ 2)
    have hR : Mᵀ * R * M = 0 := by
      ext b d
      have e := hnorm.ric b d
      have hb : ∀ e, pd e V' 0 = l ^ 2 * (Mᵀ *ᵥ grad V y0) e := fun e => by
        rw [← smul_eq_mul, ← Pi.smul_apply, ← hgradV]; rfl
      have hbW : ∀ e, pd e W' 0 = l ^ 2 * (Mᵀ *ᵥ grad W y0) e := fun e => by
        rw [← smul_eq_mul, ← Pi.smul_apply, ← hgradW]; rfl
      rw [show ricci γ' γi' = ricci (pullMetric Ψ γ) γP from ricci_smul hl2,
        ricci_pull hγ0 (contDiff_affMap y0 M).contDiffAt
          (fun r s => (hCP.smoothInv r s).differentiableAt (by norm_num)) hPinv b d,
        jacMat_affMap, hΨ0, hb, hb, hbW, hbW, hV1'] at e
      simp only [R, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [hVl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad,
        Fin.sum_univ_three] at e ⊢
      linear_combination (norm := (field_simp; ring)) e
    have hR0 := eq_zero_of_transpose_mul_mul hMu hR
    intro i j
    exact sub_eq_zero.mp (congrFun (congrFun hR0 i) j)
  · have e := hnorm.norm
    rw [show covLap γ' γi' V' 0 = (l ^ 2)⁻¹ * covLap (pullMetric Ψ γ) γP V' 0 from
      covLap_smul hl2 V' 0,
      show covLap (pullMetric Ψ γ) γP V' 0 = l ^ 2 * covLap (pullMetric Ψ γ) γP (fun x => V (Ψ x)) 0
        from covLap_const_mul hl2 (fun x => V (Ψ x)) 0,
      covLap_pull hγ0.metricNear (contDiff_affMap y0 M).contDiffAt
        (hV0'.of_le (by norm_num)) hPinv.self_of_nhds, hΨ0, hgradV, hgradW, hV1',
      inv_mul_cancel_left₀ hl2] at e
    rw [e]
    simp only [hγi', hγP, hΨ0, invQuad_smul_mat, invQuad_smul_left, invQuad_smul_right,
      invQuad_conj hMu, hVl]
    field_simp
  · have e := hnorm.twist
    rw [show covLap γ' γi' W' 0 = (l ^ 2)⁻¹ * covLap (pullMetric Ψ γ) γP W' 0 from
      covLap_smul hl2 W' 0,
      show covLap (pullMetric Ψ γ) γP W' 0 = l ^ 2 * covLap (pullMetric Ψ γ) γP (fun x => W (Ψ x)) 0
        from covLap_const_mul hl2 (fun x => W (Ψ x)) 0,
      covLap_pull hγ0.metricNear (contDiff_affMap y0 M).contDiffAt hW0' hPinv.self_of_nhds,
      hΨ0, hgradV, hgradW, hV1', inv_mul_cancel_left₀ hl2] at e
    rw [e]
    simp only [hγi', hγP, hΨ0, invQuad_smul_mat, invQuad_smul_left, invQuad_smul_right,
      invQuad_conj hMu, hVl]
    field_simp

end Reduction

section Hansen

variable {γ γi : Point → Mat} {x : Point}

/-- Additivity on real-valued twice continuously differentiable functions. -/
theorem covLap_real_add (γ γi : Point → Mat) {f g : Point → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    covLap γ γi (fun y => f y + g y) x = covLap γ γi f x + covLap γ γi g x := by
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  exact (covLap_clm_comp γ γi (a+b) (hf.prodMk hg)).trans
    (congrArg₂ (· + ·) (covLap_clm_comp γ γi a (hf.prodMk hg)).symm
      (covLap_clm_comp γ γi b (hf.prodMk hg)).symm)

private theorem hansen_difference (m j : ℝ) :
    ernstChi m j - m = (1/2) * ernstV m j + ernstOmega m j * j := by
  rw [ernstOmega, ernstV]
  have hp := ernstChi_add_pos m j
  field_simp
  linear_combination 4 * ernstChi_sq m j

private theorem hansen_plus (m j : ℝ) :
    ernstV m j * (ernstChi m j + m) = 1/2 := by
  rw [ernstV]
  have hp := ernstChi_add_pos m j
  field_simp

private theorem hansen_current (m j : ℝ) :
    j = (ernstChi m j + m) * ernstOmega m j := by
  rw [ernstOmega, ernstV]
  have hp := ernstChi_add_pos m j
  field_simp

private theorem covLap_real_mul (γ γi : Point → Mat) {f g : Point → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hH : (γi x)ᵀ = γi x) :
    covLap γ γi (fun y => f y * g y) x = f x * covLap γ γi g x + g x * covLap γ γi f x +
      2 * invQuad (γi x) (grad f x) (grad g x) :=
  covLap_mul hf hg hH


/-- Inverse Ernst transformation on the positive sheet. The plus and minus
components are obtained from `V(χ + Z_M) = 1/2` and `χ - Z_M = V/2 + W Z_J`.
The same scalar equation follows for all three Hansen components. -/
theorem OrbitEquations.hansen {Y : Point → Point} (hY : ContDiffAt ℝ 2 Y x)
    (hχ : ∀ᶠ z in 𝓝 x, Y z 2 = ernstChi (Y z 0) (Y z 1)) (hH : (γi x)ᵀ = γi x)
    (h : OrbitEquations γ γi (ernstVf Y) (ernstOmegaf Y) x) :
    covLap γ γi Y x = (2 * curvedTrace γi minkowski21L Y x) • Y x := by
  set lam := curvedTrace γi minkowski21L Y x with hlam
  set P : Point → ℝ := fun z => Y z 2 + Y z 0 with hPdef
  set D : Point → ℝ := fun z => Y z 2 - Y z 0 with hDdef
  set Z : Point → ℝ := fun z => Y z 1 with hZdef
  set V := ernstVf Y with hVdef
  set W := ernstOmegaf Y with hWdef
  have hcomp : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun z => Y z k) x := contDiffAt_pi.1 hY
  have hP : ContDiffAt ℝ 2 P x := (hcomp 2).add (hcomp 0)
  have hZ : ContDiffAt ℝ 2 Z x := hcomp 1
  have hV : ContDiffAt ℝ 2 V x := (contDiffAt_ernstVf hY).1
  have hW : ContDiffAt ℝ 2 W x := (contDiffAt_ernstVf hY).2
  have hv : 0 < V x := ernstV_pos _ _
  have hVP : (fun z => V z * P z) =ᶠ[𝓝 x] fun _ => (1/2 : ℝ) := hχ.mono fun z hz => by
    simp only [hPdef, hz]
    exact hansen_plus _ _
  have hPW : Z =ᶠ[𝓝 x] fun z => P z * W z := hχ.mono fun z hz => by
    simp only [hPdef, hz]
    exact hansen_current _ _
  have hD : D =ᶠ[𝓝 x] fun z => (1/2) * V z + W z * Z z := hχ.mono fun z hz => by
    simp only [hDdef, hz]
    exact hansen_difference _ _
  have hPx : P x = 1 / (2 * V x) := by
    have e : V x * P x = 1/2 := hVP.self_of_nhds
    field_simp
    linear_combination 2 * e
  have hOx : Z x = P x * W x := hPW.self_of_nhds
  have hDx : D x = (1/2) * V x + W x * Z x := hD.self_of_nhds
  have hPd := hP.differentiableAt (by norm_num)
  have hgP : grad P x = (-(P x / V x)) • grad V x := by
    funext i
    simp only [grad, Pi.smul_apply, smul_eq_mul]
    have e := pd_eventually_const hVP i
    rw [pd_mul (hV.differentiableAt (by norm_num)) hPd] at e
    field_simp
    linear_combination e
  have hgZ : grad Z x = P x • grad W x + W x • grad P x := by
    rw [grad_congr hPW]
    funext i
    simp only [grad, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [pd_mul hPd (hW.differentiableAt (by norm_num))]
    ring
  have hTr : lam = (invQuad (γi x) (grad V x) (grad V x) +
      invQuad (γi x) (grad W x) (grad W x)) / (2 * V x ^ 2) := by
    rw [hlam, curvedTrace]
    simp only [stressT_ernst_Vω (hY.differentiableAt (by norm_num)) hχ, invQuad, grad]
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlapP : covLap γ γi P x = 2 * lam * P x := by
    have e := covLap_real_mul γ γi hV hP hH
    rw [covLap_congr_fun hVP, covLap_const_fun, h.norm, hgP, invQuad_smul_right] at e
    apply mul_left_cancel₀ hv.ne'
    rw [hTr]
    linear_combination (norm := (field_simp; ring)) -e
  have hlapZ : covLap γ γi Z x = 2 * lam * Z x := by
    rw [covLap_congr_fun hPW, covLap_real_mul γ γi hP hW hH, hlapP, h.twist,
      hgP, invQuad_smul_left, hOx]
    field_simp
    ring
  have hlapD : covLap γ γi D x = 2 * lam * D x := by
    rw [covLap_congr_fun hD, covLap_real_add γ γi (contDiffAt_const.mul hV) (hW.mul hZ),
      covLap_const_mul (by norm_num : (1/2 : ℝ) ≠ 0), covLap_real_mul γ γi hW hZ hH,
      h.norm, hlapZ, h.twist, hgZ, hgP, invQuad_add_right, invQuad_smul_right,
      invQuad_smul_right, invQuad_smul_right, invQuad_comm hH (grad W x) (grad V x),
      hDx, hOx, hPx, hTr]
    field_simp
    ring
  let π := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have eP : covLap γ γi P x = covLap γ γi Y x 2 + covLap γ γi Y x 0 :=
    covLap_clm_comp γ γi (π 2 + π 0) hY
  have eD : covLap γ γi D x = covLap γ γi Y x 2 - covLap γ γi Y x 0 :=
    covLap_clm_comp γ γi (π 2 - π 0) hY
  have eZ : covLap γ γi Z x = covLap γ γi Y x 1 := covLap_clm_comp γ γi (π 1) hY
  rw [hlapP, hPdef] at eP
  rw [hlapD, hDdef] at eD
  rw [hlapZ, hZdef] at eZ
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change covLap γ γi Y x 0 = 2 * lam * Y x 0
    linear_combination (eD - eP) / 2
  · exact eZ.symm
  · change covLap γ γi Y x 2 = 2 * lam * Y x 2
    linear_combination -(eD + eP) / 2

end Hansen

section Chart

open scoped ContDiff

/-- The compact metric is positive definite on a neighborhood of infinity. -/
theorem Chart.eventually_posDef {Ω : Point → ℝ} {g : Point → Mat} (h : Chart Ω g) :
    ∀ᶠ x in 𝓝 0, (g x).PosDef := by
  have hnear : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, |g x i j - (1 : Mat) i j| ≤ 1/6 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have h0 : |g 0 i j - (1 : Mat) i j| < 1/6 := by rw [h.base, sub_self, abs_zero]; norm_num
    exact (((h.metric i j).continuousAt.sub continuousAt_const).abs.eventually
      (gt_mem_nhds h0)).mono fun _ hz => le_of_lt hz
  exact (h.symm.and hnear).mono fun _ hx => posDef_of_near_one hx.1 hx.2

/-- Positivity survives the conformal rescaling throughout the punctured chart. -/
theorem Chart.physical_posDef {Ω : Point → ℝ} {g : Point → Mat} (h : Chart Ω g) :
    ∀ᶠ x in 𝓝[≠] 0, (confMetric (factor Ω) g x).PosDef := by
  filter_upwards [h.pos, h.eventually_posDef.filter_mono nhdsWithin_le_nhds] with x hΩ hg
  exact hg.smul (inv_pos.mpr (sq_pos_of_pos hΩ))

theorem potentials_smooth {Ω M J : Point → ℝ} {x : Point} {k : WithTop ℕ∞}
    (hΩ : AnalyticAt ℝ Ω x) (hM : AnalyticAt ℝ M x) (hJ : AnalyticAt ℝ J x)
    (hp : 0 < Ω x) : ContDiffAt ℝ k (potentials Ω M J) x := by
  have hs : ContDiffAt ℝ k (fun z => √(Ω z)) x := hΩ.contDiffAt.sqrt hp.ne'
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hs.mul hM.contDiffAt
  · exact hs.mul hJ.contDiffAt
  · exact (chi_an hΩ hM hJ).contDiffAt.sqrt (chi_pos hp).ne'

theorem potentials_positive_sheet {Ω M J : Point → ℝ} {x : Point} (hp : 0 < Ω x) :
    potentials Ω M J x 2 = ernstChi (potentials Ω M J x 0) (potentials Ω M J x 1) := by
  change √(chiSq Ω M J x) = √(1/4 + (√(Ω x) * M x)^2 + (√(Ω x) * J x)^2)
  rw [chiSq, mul_pow, mul_pow, Real.sq_sqrt hp.le]
  congr 1
  ring

/-- A stationary Ricci-flat metric with a `C³` shift gives a full orbit completion.
The compact axes have opposite orientation to the physical axes, hence the plus
sign of the twist after inversion. -/
theorem fullCompletion_of_vacuum_c3 {Ω M J : Point → ℝ} {g : Point → Mat} {α : Point → Point}
    (h : Chart Ω g) (hM : AnalyticAt ℝ M 0) (hJ : AnalyticAt ℝ J 0)
    (hv :
      let Y := potentials Ω M J
      let V := ernstVf Y
      let W := ernstOmegaf Y
      let γ := confMetric (factor Ω) g
      let γi := confInv (factor Ω) (inverse g)
      ∀ᶠ x in 𝓝[≠] (0 : Point), ContDiffAt ℝ 3 α x ∧
        (∀ i j, pd i (fun w => α w j) x - pd j (fun w => α w i) x = twistComp γ γi V W x i j) ∧
        ∀ μ ν, ricci (stat4 V α γ) (fun p => (stat4 V α γ p)⁻¹) μ ν (Fin.cons (0:ℝ) x) = 0) :
    FullCompletion Ω M J g := by
  let Y := potentials Ω M J
  let V := ernstVf Y
  let W := ernstOmegaf Y
  let γ := confMetric (factor Ω) g
  let γi := confInv (factor Ω) (inverse g)
  have he : ∀ᶠ x in 𝓝[≠] (0 : Point),
      (∀ i j, ricci γ γi i j x = stressT minkowski21L Y i j x) ∧
      (∀ k : Fin 3, covLap γ γi (fun z => Y z k) x =
        2 * curvedTrace γi minkowski21L Y x * Y x k) := by
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr hv,
      h.physical_c3, h.physical_posDef, h.pos, h.an.eventually_analyticAt.filter_mono
      nhdsWithin_le_nhds, hM.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hJ.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx hloc hc hp ho hΩ hM' hJ'
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hx)] at hloc
    have hY : ContDiffAt ℝ 3 Y x := potentials_smooth hΩ hM' hJ' ho
    obtain ⟨hV, hW⟩ := contDiffAt_ernstVf hY
    have hχ : ∀ᶠ z in 𝓝 x, Y z 2 = ernstChi (Y z 0) (Y z 1) :=
      (hΩ.continuousAt.eventually (lt_mem_nhds ho)).mono fun _ hz => potentials_positive_sheet hz
    let p : Fin 4 → ℝ := Fin.cons (0 : ℝ) x
    have hs : spat p = x := by funext i; simp only [spat, p, Fin.cons_succ]
    have hsp := hloc.self_of_nhds
    have hO : OrbitEquations γ γi V W x := by
      rw [← hs]
      refine orbitEquations_of_vacuum ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsp.2.2
      · rw [hs]; exact hV
      · rw [hs]; exact contDiffAt_pi.mp hsp.1
      · rw [hs]; exact hc
      · rw [hs]; exact hW.of_le (by norm_num)
      · exact ernstV_pos _ _
      · rw [hs]; exact hp
      · rw [hs]; exact hloc.mono fun _ hz => hz.2.1
    have hY2 : ContDiffAt ℝ 2 Y x := hY.of_le (by norm_num)
    have hL := hO.hansen hY2 hχ hc.metricNear.inv_symm
    constructor
    · intro i j
      rw [stressT_ernst_Vω (hY.differentiableAt (by norm_num)) hχ]
      exact hO.ric i j
    · intro k
      have e := covLap_clm_comp γ γi
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) hY2
      rw [hL] at e
      exact e
  refine ⟨⟨h, hM, hJ, he.mono fun _ hx => hx.1⟩, ?_⟩
  filter_upwards [he] with x hx
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact hx.2 0
  · exact hx.2 1

/-- Reverse reduction for the smooth stationary spacetime germ. -/
theorem fullCompletion_of_vacuum {Ω M J : Point → ℝ} {g : Point → Mat} {α : Point → Point}
    (h : Chart Ω g) (hM : AnalyticAt ℝ M 0) (hJ : AnalyticAt ℝ J 0)
    (hv :
      let Y := potentials Ω M J
      let V := ernstVf Y
      let W := ernstOmegaf Y
      let γ := confMetric (factor Ω) g
      let γi := confInv (factor Ω) (inverse g)
      ∀ᶠ x in 𝓝[≠] (0 : Point), ContDiffAt ℝ ∞ α x ∧
        (∀ i j, pd i (fun w => α w j) x - pd j (fun w => α w i) x = twistComp γ γi V W x i j) ∧
        ∀ μ ν, ricci (stat4 V α γ) (fun p => (stat4 V α γ p)⁻¹) μ ν (Fin.cons (0:ℝ) x) = 0) :
    FullCompletion Ω M J g := by
  exact fullCompletion_of_vacuum_c3 (α := α) h hM hJ
    (hv.mono fun _ hx => ⟨hx.1.of_le (by simp), hx.2⟩)

end Chart

end StationaryEnds.Eikonal
