module

public import StationaryEnds.Theorem1Classification
public import StationaryEnds.VacuumEndComplete

/-!
# A universal radius for the prescribed analytic solution

A common positive factorial bound gives a dilation proportional to
`1/(C+L)`. The metric estimate holds on the entire evaluation cube.
Undilation preserves the radial Einstein–Ernst equations and gives
convergence of the Taylor series centered at the origin throughout
the asserted ball.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.MomentRadius

open Set Filter Topology XSpace
open scoped ContDiff


open Theorem1 CoordinateHansen

variable {M J : (n : ℕ) → Tensor n} {C L ρ : ℝ} {U : Pot2}

lemma geometric_budget :
    ∑' n : ℕ, ((n : ℝ)+1)^2 * (1/2:ℝ)^n = 12 := by
  let u (n : ℕ) := (2*(n:ℝ)^2 + 8*n + 12) * (1/2:ℝ)^n
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hu : Summable u := by
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hr
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have h₀ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert ((h₂.mul_left 2).add (h₁.mul_left 8)).add (h₀.mul_left 12) using 1
    funext n
    unfold u
    ring
  have hd (n : ℕ) : ((n:ℝ)+1)^2 * (1/2:ℝ)^n = u n - u (n+1) := by
    unfold u
    rw [pow_succ]
    push_cast
    ring
  simp_rw [hd]
  rw [hu.tsum_sub ((summable_nat_add_iff 1).mpr hu),hu.tsum_eq_zero_add]
  simp [u]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

theorem metric_positive (hU : ‖U‖ ≤ delta0) {x : Fin 3 → ℝ} (hx : InBox x) :
    (gEv U x).PosDef := by
  apply posDef_of_near_one (gEv_transpose hU x)
  intro i j
  have P := innerParams_of_le delta0_pos le_rfl
  have hg := (est_gG P.hδ P.hδ1 P.hβ 0).size U (aFix U)
    ⟨hU,(norm_aFix_le delta0_pos le_rfl hU).1⟩
  have hb : ‖gG (aFix U)‖ ≤ 1/6 := hg.trans (by norm_num [beta0,delta0])
  have he : evalX ((1 : Mat) i j) x = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply,h,evalX_one]
  rw [gEv,Matrix.of_apply,gm,Matrix.add_apply,evalX_add _ _ hx,he,add_sub_cancel_left]
  exact (abs_evalX_le _ hx).trans ((mat_entry_le _ _ _).trans hb)

def scale (C L : ℝ) := delta0 / (24*(C+L))

lemma scale_pos (hC : 0 < C) (hL : 0 < L) : 0 < scale C L :=
  div_pos delta0_pos (by positivity)

lemma scale_small (hC : 0 < C) (hL : 0 < L) : 3 * scale C L * L ≤ 1/2 := by
  have hd : delta0 ≤ 1 := by norm_num [delta0]
  unfold scale
  field_simp
  nlinarith

lemma scale_seed (hC : 0 < C) (hL : 0 < L) : scale C L * (C*12) ≤ delta0/2 := by
  unfold scale
  field_simp
  have := delta0_pos
  nlinarith

def Growth (C L : ℝ) (M : (n : ℕ) → Tensor n) :=
  ∀ n, ‖M n‖ ≤ C * L ^ n * n.factorial

/-- A symmetric list need not be trace-free for the small-radius
series and jet estimates. -/
theorem symmetric_series (hC : 0 < C) (hL : 0 < L) (hM : ∀ n, IsSymm (M n))
    (hg : Growth C L M) (hρ : 0 < ρ) (hr : 3 * ρ * L ≤ 1/2) :
    ‖harmonicPotential ρ M‖ ≤ C * 12 ∧ Summable (fun n => ρ^n • stfPoly n (M n)) ∧
    ∀ n, jetAtZero n (harmonicPotential ρ M) = ρ ^ n • M n := by
  have hb (n : ℕ) : ‖ρ ^ n • stfPoly n (M n)‖ ≤ C * (((n:ℝ)+1)^2 * (1/2)^n) := by
    rw [norm_smul,norm_pow,Real.norm_eq_abs,abs_of_pos hρ]
    calc
      _ ≤ ρ^n * (((n:ℝ)+1)^2 * 3^n / n.factorial * (C*L^n*n.factorial)) := by
        exact mul_le_mul_of_nonneg_left ((norm_stfPoly_le _).trans
          (mul_le_mul_of_nonneg_left (hg n) (by positivity))) (by positivity)
      _ = C * (((n:ℝ)+1)^2 * (3*ρ*L)^n) := by
        have hn : 0 < (n.factorial:ℝ) := by positivity
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hs : Summable (fun n => ρ^n • stfPoly n (M n)) :=
    Summable.of_norm_bounded (summable_sq_geom.mul_left C) hb
  refine ⟨?_,hs,?_⟩
  · rw [harmonicPotential,← geometric_budget,← tsum_mul_left]
    exact tsum_of_norm_bounded (summable_sq_geom.mul_left C).hasSum hb
  intro n
  rw [harmonicPotential,jetAtZero,ContinuousLinearMap.map_tsum (jetL 2 n) hs]
  simp only [map_smul]
  rw [tsum_eq_single n (fun k hkn => by rw [← jetAtZero,jetAtZero_stfPoly_ne hkn,smul_zero]),
    ← jetAtZero,jetAtZero_stfPoly (hM n)]

theorem potential (hC : 0 < C) (hL : 0 < L) (hM : ∀ n, M n ∈ stf n)
    (hg : Growth C L M) (hρ : 0 < ρ) (hr : 3 * ρ * L ≤ 1/2) :
    ‖harmonicPotential ρ M‖ ≤ C * 12 ∧ lapX (harmonicPotential ρ M) = 0 ∧
    ∀ n, jetAtZero n (harmonicPotential ρ M) = ρ ^ n • M n := by
  obtain ⟨hb,hs,hj⟩ := symmetric_series hC hL (fun n => (hM n).1) hg hρ hr
  refine ⟨hb,?_,hj⟩
  rw [harmonicPotential,ContinuousLinearMap.map_tsum lapX hs]
  simp only [map_smul,lapX_stfPoly (hM _),smul_zero,tsum_zero]

theorem fixed (hC : 0 < C) (hL : 0 < L) (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hg : Growth C L M) (hj : Growth C L J) :
    let ρ := scale C L
    ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      IsRadialEESolution (1/4) (gEv U) (evalX U.1) (evalX U.2) ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n+1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n+1) • J n) := by
  let ρ := scale C L
  have hρ := scale_pos hC hL
  have hr := scale_small hC hL
  obtain ⟨hnM,hlM,hjM⟩ := potential hC hL hM hg hρ hr
  obtain ⟨hnJ,hlJ,hjJ⟩ := potential hC hL hJ hj hρ hr
  have hseed : ‖harmonicSeed ρ M J‖ ≤ delta0/2 := by
    rw [harmonicSeed,norm_prod_le_iff,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact ⟨(mul_le_mul_of_nonneg_left hnM hρ.le).trans (scale_seed hC hL),
      (mul_le_mul_of_nonneg_left hnJ hρ.le).trans (scale_seed hC hL)⟩
  obtain ⟨U,⟨hU,hfix⟩,_⟩ := existsUnique_outer calF_outerBounds hseed
  have hvM (n : ℕ) : stfProj n (jetAtZero n U.1) = ρ ^ (n+1) • M n := by
    rw [(outer_fixed_jets hfix n).1]
    change stfProj n (jetL 2 n (ρ • harmonicPotential ρ M)) = _
    rw [map_smul,← jetAtZero,hjM,map_smul,map_smul,stfProj_of_mem (hM n),
      smul_smul,← pow_succ']
  have hvJ (n : ℕ) : stfProj n (jetAtZero n U.2) = ρ ^ (n+1) • J n := by
    rw [(outer_fixed_jets hfix n).2]
    change stfProj n (jetL 2 n (ρ • harmonicPotential ρ J)) = _
    rw [map_smul,← jetAtZero,hjJ,map_smul,map_smul,stfProj_of_mem (hJ n),
      smul_smul,← pow_succ']
  refine ⟨U,hU,isRadialEESolution_gEv hU hvM hvJ ?_ (analyticOnNhd_evalX _)
    (analyticOnNhd_evalX _),hvM,hvJ⟩
  intro x hx
  apply outer_fixed_laplacian hfix _ _ hx
  · simp [harmonicSeed,map_smul,ρ,hlM]
  · simp [harmonicSeed,map_smul,ρ,hlJ]

abbrev V := Fin 3 → ℝ
abbrev H := Matrix (Fin 3) (Fin 3) ℝ

/-- Convergence of the actual Taylor series centered at the origin. -/
def Converges (f : V → ℝ) (x : V) : Prop :=
  HasSum (fun n => (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 (fun _ => x)) (f x)

theorem converges {p : ℕ} (f : XSpace p) {x : V} (hx : InBox x) :
    Converges (evalX f) x := by
  refine (hasSum_radJet f hx).congr_fun ?_
  intro n
  rw [coeff_radJet,radCoeffL_apply,← jetSeries_diag,jetSeries,tensorML_smul,
    ← taylorTensor_evalX,tensorML_taylorTensor]

lemma scaled_series {c d : ℝ} (hc : c ≠ 0) {f : V → ℝ} (hf : AnalyticAt ℝ f 0)
    {x : V} (hs : Converges f (c • x)) :
    Converges (fun y => d * f (c • y)) x := by
  let L := homCLE (n := 3) c hc
  have he : (fun y => d * f (c • y)) = (d • f) ∘ L := rfl
  unfold Converges at hs ⊢
  refine (hs.mul_left d).congr_fun ?_
  intro n
  have h₁ := L.iteratedFDerivWithin_comp_right (d • f) uniqueDiffOn_univ (mem_univ (L 0)) n
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ,map_zero] at h₁
  have h₂ : iteratedFDeriv ℝ n (d • f) 0 = d • iteratedFDeriv ℝ n f 0 :=
    iteratedFDeriv_const_smul_apply hf.contDiffAt
  rw [he,h₁,h₂]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,_root_.smul_apply,
    ContinuousLinearEquiv.coe_coe,L,homCLE_apply,smul_eq_mul]
  ring

theorem converges_homPot {p : ℕ} (f : XSpace p) (hρ : 0 < ρ)
    {x : V} (hx : x ∈ Metric.ball (0:V) (ρ/4)) :
    Converges (homPot ρ⁻¹ (evalX f)) x :=
  scaled_series (inv_ne_zero hρ.ne') (analyticAt_evalX _ zero_mem_openCube)
    (converges f (inBox_of_mem_openCube (inv_smul_mem_openCube hρ hx)))

theorem converges_metric (hρ : 0 < ρ) {x : V} (hx : x ∈ Metric.ball (0:V) (ρ/4))
    (i j : Fin 3) :
    Converges (fun y => homMat ρ⁻¹ (gEv U) y i j) x := by
  have hh := scaled_series (d := 1) (inv_ne_zero hρ.ne')
    (analyticAt_evalX (gm (aFix U) i j) zero_mem_openCube)
    (converges _ (inBox_of_mem_openCube (inv_smul_mem_openCube hρ hx)))
  simpa only [one_mul] using! hh

/-- The conclusion of Proposition 11, including ordinary convergence
at every point in the ball, the normalized coefficients of the metric,
its positivity, both families of moments and analytic uniqueness. -/
structure Solution (R : ℝ) (M J : (n : ℕ) → Tensor n)
    (g : V → H) (u v : V → ℝ) : Prop where
  equations : IsRadialEESolution R g u v
  order : ∀ i j, Unrestricted.IsO (fun x => g x i j - (1:H) i j) 2
  series : ∀ x ∈ Metric.ball (0:V) R, (g x).PosDef ∧
    Converges u x ∧ Converges v x ∧ ∀ i j, Converges (fun y => g y i j) x
  jets : ∀ n, stfProj n (taylorTensor n u) = M n ∧ stfProj n (taylorTensor n v) = J n
  moments : ∀ n, ghMoment g (fun y => (g y)⁻¹) u n = M n ∧
    ghMoment g (fun y => (g y)⁻¹) v n = J n
  unique : ∀ {r : ℝ} {G : V → H} {a b : V → ℝ}, IsRadialEESolution r G a b →
    (∀ n, stfProj n (taylorTensor n a) = M n) → (∀ n, stfProj n (taylorTensor n b) = J n) →
    ∀ x ∈ Metric.ball (0:V) (min R r), g x = G x ∧ u x = a x ∧ v x = b x

lemma Solution.euclidean {R : ℝ} {g : V → H} {u v : V → ℝ} (h : Solution R M J g u v)
    {x : V} (hx : eucR x < R) :
    (g x).PosDef ∧ Converges u x ∧ Converges v x ∧
      ∀ i j, Converges (fun y => g y i j) x :=
  h.series x (mem_ball_zero_iff.mpr ((norm_le_eucR x).trans_lt hx))

theorem realize (hC : 0 < C) (hL : 0 < L) (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n)
    (hg : Growth C L M) (hj : Growth C L J) :
    let ρ := scale C L
    ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ Solution (ρ/4) M J (homMat ρ⁻¹ (gEv U))
      (homPot ρ⁻¹ (evalX U.1)) (homPot ρ⁻¹ (evalX U.2)) := by
  let ρ := scale C L
  have hρ : 0 < ρ := scale_pos hC hL
  obtain ⟨U,hU,hE,hjM,hjJ⟩ := fixed hC hL hM hJ hg hj
  have hs := isRadialEESolution_hom (inv_pos.mpr hρ) hE
  rw [show (1/4:ℝ) / ρ⁻¹ = ρ/4 by field_simp] at hs
  have h₁ := stfProj_taylorTensor_homPot_undil hρ hjM
  have h₂ := stfProj_taylorTensor_homPot_undil hρ hjJ
  refine ⟨U,hU,hs,hs.isO_g_sub_one (by positivity),?_,fun n => ⟨h₁ n,h₂ n⟩,?_,?_⟩
  · intro x hx
    exact ⟨metric_positive hU (inBox_of_mem_openCube (inv_smul_mem_openCube hρ hx)),
      converges_homPot _ hρ hx,converges_homPot _ hρ hx,converges_metric hρ hx⟩
  · intro n
    exact ⟨(ghMoment_undil hU hρ (analyticOnNhd_evalX U.1) n).trans (h₁ n),
      (ghMoment_undil hU hρ (analyticOnNhd_evalX U.2) n).trans (h₂ n)⟩
  intro r G a b hG ha hb
  exact analytic_radial_solution_unique (isRadialEESolution_mono (min_le_left _ r) hs)
    (isRadialEESolution_mono (min_le_right _ _) hG)
    (fun n => (h₁ n).trans (ha n).symm) (fun n => (h₂ n).trans (hb n).symm)

def K₀ : ℝ := 96/delta0

theorem K₀_pos : 0 < K₀ := div_pos (by norm_num) delta0_pos

/-- A single positive constant works for all moment lists and every
positive pair of constants witnessing the factorial bound. -/
theorem universal_radius :
    ∃ K > (0:ℝ), ∀ C L : ℝ, 0 < C → 0 < L → ∀ M J : (n : ℕ) → Tensor n,
      (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      (∀ n, ‖M n‖ + ‖J n‖ ≤ C * L ^ n * n.factorial) →
      ∃ g u v, Solution (1 / (K*(C+L))) M J g u v := by
  refine ⟨K₀,K₀_pos,?_⟩
  intro C L hC hL M J hM hJ h
  have hg : Growth C L M := fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (h n)
  have hj : Growth C L J := fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (h n)
  obtain ⟨U,_,hs⟩ := realize hC hL hM hJ hg hj
  have he : 1 / (K₀ * (C+L)) = scale C L / 4 := by
    have := delta0_pos
    unfold K₀ scale
    field_simp
    norm_num
  rw [he]
  exact ⟨_,_,_,hs⟩
end StationaryEnds.MomentRadius
