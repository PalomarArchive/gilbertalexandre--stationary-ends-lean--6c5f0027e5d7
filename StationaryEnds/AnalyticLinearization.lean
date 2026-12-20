module

public import StationaryEnds.EikonalGerms
public import StationaryEnds.VacuumEnd.PhysicalTwist

/-!
# Analytic linearization of the perturbed Euler field

For an analytic vector field Z(x) = x + O(|x|²), solve Z·dF = F with
F(0) = 0 and dF(0) = I. Dilation makes the nonlinear part of the field
small in the same weighted series algebra as the eikonal equation. The
equation for each coordinate is a linear contraction on the whole space.
The analytic inverse supplies the desired radial parametrization.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set
open scoped ContDiff NNReal

noncomputable section

namespace Straighten

def drift (B : Fin 3 → XSpace 0) (u : XSpace 1) : XSpace 0 :=
  -(∑ i, B i * dX i u)

def step (B : Fin 3 → XSpace 0) (v : Point) (u : XSpace 1) : XSpace 1 :=
  linX v + eulerMinusOneInv (drift B u)

variable {B : Fin 3 → XSpace 0} {u : XSpace 1} {v : Point}

theorem contraction (hb : ∀ i, ‖B i‖ ≤ 1 / 100) (v : Point) :
    ContractingWith (1 / 2) (step B v) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  have he : step B v f - step B v g =
      eulerMinusOneInv (-(∑ i, B i * dX i (f - g))) := by
    rw [step, step, add_sub_add_left_eq_sub, ← map_sub]
    congr 1
    simp only [drift, map_sub, mul_sub, Finset.sum_sub_distrib]
    abel
  rw [dist_eq_norm, dist_eq_norm, he]
  have hh (i : Fin 3) : ‖B i * dX i (f - g)‖ ≤ 3 / 100 * ‖f - g‖ := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul (hb i) (norm_dX_le i (f - g)) (norm_nonneg _) (by norm_num)
    linarith
  refine (norm_eulerMinusOneInv_apply_le _).trans ?_
  rw [norm_neg]
  have h := (norm_sum_le Finset.univ (fun i => B i * dX i (f - g))).trans (Finset.sum_le_sum fun i _ => hh i)
  simp at h ⊢
  linarith [norm_nonneg (f - g)]

theorem low (hb : ∀ i, LowDeg 2 (B i)) (u : XSpace 1) : LowDeg 2 (drift B u) := by
  refine LowDeg.neg (lowDeg_sum _ fun i _ => ?_)
  exact (hb i).mul (fun _ h => absurd h (Nat.not_lt_zero _) : LowDeg 0 (dX i u))

theorem coeff_step (hf : step B v u = u) (m : QIdx) :
    coeff u m = coeff (linX v) m + coeff (eulerMinusOneInv (drift B u)) m := by
  exact (congrArg (fun f => coeff f m) hf.symm).trans (coeff_add _ _ _)

theorem euler_eq (hb : ∀ i, LowDeg 2 (B i)) (hf : step B v u = u) :
    eulerX 0 u - inc0 u = drift B u := by
  refine XSpace.ext fun m => ?_
  rw [coeff_sub, coeff_eulerX, coeff_incl, coeff_step hf]
  have h := eulerMinusOneInv_solves (drift B u) (low hb u) m
  by_cases hm : qDeg m = 1
  · rw [hm] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · rw [coeff_linX_of_ne v hm, zero_add]
    linear_combination h


theorem zero (hf : step B v u = u) : evalX u 0 = 0 := by
  rw [evalX_zero_point, coeff_step hf, coeff_linX_of_ne _ (by simp [qDeg_zero]),
    coeff_eulerMinusOneInv]
  simp [qDeg_zero]

theorem point_derivative (hf : step B v u = u) (y : Point) :
    fderiv ℝ (evalX u) 0 y = ∑ a, y a * v a := by
  rw [fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_evalX u zero_mem_openCube, evalX_zero_point, coeff_pderivX_zero,
    coeff_step hf, coeff_linX_ue, coeff_eulerMinusOneInv]
  have : ¬2 ≤ qDeg (ue i, 0) := by fin_cases i <;> simp [qDeg, ue]
  simp [this]

theorem equation (hb : ∀ i, LowDeg 2 (B i)) (hf : step B v u = u) {x : Point}
    (hx : x ∈ openCube) :
    fderiv ℝ (evalX u) x (x + fun i => evalX (B i) x) = evalX u x := by
  have h := congrArg (fun f => evalX f x) (euler_eq hb hf)
  have hv := inBox_of_mem_openCube hx
  rw [evalX_sub _ _ hv, evalX_eulerX _ hv, evalX_incl, drift, evalX_neg _ hv,
    evalX_sum _ _ hv] at h
  simp only [evalX_mul _ _ hv] at h
  simp only [fderiv_apply_eq_sum_pd, Pi.add_apply, add_mul, Finset.sum_add_distrib, pd_evalX u hx]
  change (∑ i, _ ) + (∑ i, _ ) = _
  linarith


theorem scalar {D : Point → Point} (ha : ∀ i, AnalyticAt ℝ (fun x => D x i) 0)
    (hz : ∀ i, Vanishes 2 (fun x => D x i)) (j : Fin 3) :
    ∃ U : Point → ℝ, AnalyticAt ℝ U 0 ∧ U 0 = 0 ∧
      HasFDerivAt U (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) 0 ∧
      ∀ᶠ x in 𝓝 0, fderiv ℝ U x (x + D x) = U x := by
  have hb := eventually_all.mpr fun i => eventually_lift (p := 0) (d := 1) (by decide)
    (by decide : 1 < 2) (ha i) (hz i) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨ε, hε, he⟩ := (eventually_mem_nhdsWithin.and hb).exists
  have hn : ε ≠ 0 := ne_of_gt (show 0 < ε from hε)
  choose B hB using he
  let v : Point := Pi.single j 1
  obtain ⟨u, hf⟩ : ∃ u, step B v u = u :=
    ⟨_, (contraction (fun i => (hB i).2.1) v).fixedPoint_isFixedPt⟩
  let U := fun x : Point => ε * evalX u (ε⁻¹ • x)
  have h0 : ε⁻¹ • (0 : Point) ∈ openCube := by rw [smul_zero]; exact zero_mem_openCube
  have han : AnalyticAt ℝ U 0 := analyticAt_const.mul ((analyticAt_evalX u h0).comp
    (by fun_prop : AnalyticAt ℝ (fun z : Point => ε⁻¹ • z) 0))
  have hd (x : Point) (hx : ε⁻¹ • x ∈ openCube) (w : Point) :
      fderiv ℝ U x w = fderiv ℝ (evalX u) (ε⁻¹ • x) w := by
    have hlin : HasFDerivAt (fun z : Point => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ Point) x :=
      (hasFDerivAt_id x).const_smul ε⁻¹
    have hv := (((analyticAt_evalX u hx).differentiableAt.hasFDerivAt.comp x
      hlin).const_mul ε)
    change fderiv ℝ (fun z => ε * (evalX u ∘ (fun y : Point => ε⁻¹ • y)) z) x w = _
    rw [hv.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    field_simp
  refine ⟨U, han, by simp [U, zero hf], ?_, ?_⟩
  · have he : fderiv ℝ U 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
      ext w
      rw [hd 0 h0, smul_zero, point_derivative hf]
      simp [v, Pi.single_apply]
    exact he ▸ han.differentiableAt.hasFDerivAt
  · have ht : Tendsto (fun z : Point => ε⁻¹ • z) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using (show Continuous (fun z : Point => ε⁻¹ • z) by fun_prop).tendsto 0
    filter_upwards [ht.eventually (openCube_mem_nhds zero_mem_openCube)] with x hx
    have hv := equation (fun i => (hB i).1) hf hx
    rw [hd _ hx, show U x = ε • evalX u (ε⁻¹ • x) from rfl, ← hv, ← map_smul,
      smul_add, smul_inv_smul₀ hn]
    have he : ε • (fun i => evalX (B i) (ε⁻¹ • x)) = D x := by
      ext i
      rw [Pi.smul_apply, (hB i).2.2 _ (inBox_of_mem_openCube hx), smul_inv_smul₀ hn,
        pow_one, smul_eq_mul, mul_div_cancel₀ _ hn]
    rw [he]


theorem vector {D : Point → Point} (ha : ∀ i, AnalyticAt ℝ (fun x => D x i) 0)
    (hz : ∀ i, Vanishes 2 (fun x => D x i)) :
    ∃ F : Point → Point, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ Point) 0 ∧
      ∀ᶠ x in 𝓝 0, fderiv ℝ F x (x + D x) = F x := by
  choose u hu using scalar ha hz
  let F : Point → Point := fun x i => u i x
  have hf : AnalyticAt ℝ F 0 := ContDiffAt.analyticAt (contDiffAt_pi.mpr fun i =>
    (hu i).1.contDiffAt)
  refine ⟨F, hf, funext fun i => (hu i).2.1, ?_, ?_⟩
  · exact hasFDerivAt_pi.mpr (fun i => (hu i).2.2.1)
  · filter_upwards [eventually_all.mpr fun i => (hu i).2.2.2, hf.eventually_analyticAt]
      with x hx han
    have hd := hasFDerivAt_pi.mpr (fun i => (differentiableAt_pi.mp han.differentiableAt i).hasFDerivAt)
    change fderiv ℝ (fun x i => F x i) x (x + D x) = F x
    rw [hd.fderiv]
    exact funext hx

end Straighten

/-- A pair of inverse analytic coordinate germs fixing the vertex and the frame. -/
structure Change (G F : Point → Point) : Prop where
  analytic : AnalyticAt ℝ G 0
  inverse_analytic : AnalyticAt ℝ F 0
  vertex : G 0 = 0
  inverse_vertex : F 0 = 0
  frame : HasFDerivAt G (ContinuousLinearMap.id ℝ Point) 0
  inverse_frame : HasFDerivAt F (ContinuousLinearMap.id ℝ Point) 0
  left : F ∘ G =ᶠ[𝓝 0] id
  right : G ∘ F =ᶠ[𝓝 0] id

theorem inverse_germ {F : Point → Point} (hf : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ Point) 0) :
    ∃ G : Point → Point, Change G F := by
  have hc : ContDiffAt ℝ ω F 0 := hf.contDiffAt
  let L := ContinuousLinearEquiv.refl ℝ Point
  have hd' : HasFDerivAt F (L : Point →L[ℝ] Point) 0 := hd
  have he : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt hd' he
  let G := hc.localInverse hd' he
  have hg : ContDiffAt ℝ ω G (F 0) := hc.to_localInverse hd' he
  have hv : G (F 0) = 0 := hc.localInverse_apply_image hd' he
  have hgd : HasFDerivAt G (ContinuousLinearMap.id ℝ Point) (F 0) :=
    hs.to_localInverse.hasFDerivAt
  have hl : F ∘ G =ᶠ[𝓝 (F 0)] id := hs.eventually_right_inverse
  rw [h0] at hg hv hgd hl
  exact ⟨G, hg.analyticAt, hf, hv, h0, hgd, hd, hl, hs.eventually_left_inverse⟩


namespace Change

variable {F G : Point → Point}

theorem symm (h : Change G F) : Change F G :=
  ⟨h.inverse_analytic, h.analytic, h.inverse_vertex, h.vertex, h.inverse_frame, h.frame,
    h.right, h.left⟩

theorem tends (h : Change G F) : Tendsto G (𝓝 0) (𝓝 0) := by
  simpa only [h.vertex] using h.analytic.continuousAt.tendsto

theorem punctured (h : Change G F) : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨h.tends.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [h.left.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hn
  intro he
  change G x = 0 at he
  change F (G x) = x at hx
  rw [he, h.inverse_vertex] at hx
  exact hn hx.symm

theorem derivative_inverse (h : Change G F) :
    ∀ᶠ x in 𝓝 0, ∀ v : Point, fderiv ℝ G (F x) (fderiv ℝ F x v) = v := by
  filter_upwards [h.right.eventuallyEq_nhds, h.inverse_analytic.eventually_analyticAt,
    h.symm.tends.eventually h.analytic.eventually_analyticAt] with x he hf hg
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg.differentiableAt hf.differentiableAt, fderiv_id] at hd
  exact fun v => DFunLike.congr_fun hd v

end Change

/-- Linearization at the identity derivative, in the parametrization direction. -/
theorem linearize {Z : Point → Point}
    (ha : ∀ i, AnalyticAt ℝ (fun x => Z x i - x i) 0)
    (hz : ∀ i, Vanishes 2 (fun x => Z x i - x i)) :
    ∃ G F, Change G F ∧ ∀ᶠ x in 𝓝 0, fderiv ℝ G x x = Z (G x) := by
  obtain ⟨F, hf, h0, hd, he⟩ := Straighten.vector (D := fun x => Z x - x) ha hz
  obtain ⟨G, hg⟩ := inverse_germ hf h0 hd
  refine ⟨G, F, hg, ?_⟩
  filter_upwards [hg.tends.eventually he, hg.left, hg.tends.eventually hg.derivative_inverse]
    with x hx hl hi
  have h := hi (Z (G x))
  change F (G x) = x at hl
  rw [add_sub_cancel, hl] at hx
  rw [hx, hl] at h
  exact h

end

end StationaryEnds.Eikonal
