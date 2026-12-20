module

public import StationaryEnds.EllipticRegularity.Sobolev

/-!
# Localized Sobolev bounds and iterated coordinate derivatives

* `local_sobolev_sq_le`: the localized embedding
  `|w(x)|² ≤ C ρ⁻⁴ (∫_{B(x,ρ)} w² + ∫_{B(x,ρ)} |∇w|² + ∫_{B(x,ρ)} |∇²w|²)` for `0 < ρ ≤ 1`,
  from `sobolev_sq_le` applied to a cutoff of `w`.
* `ddl l f`: the iterated coordinate derivative `∂_{l₁} ⋯ ∂_{lₖ} f` along a list of indices.
* `iteratedFDeriv_ev_eq_ddl`: `Dⁿf(x)(e_{l₁}, …, e_{lₙ}) = ∂_{l₁} ⋯ ∂_{lₙ} f(x)`.
* `norm_iteratedFDeriv_le_sum`: `‖Dⁿf(x)‖ ≤ Σ_l |∂_l f(x)|`, so coordinate bounds control the
  Fréchet derivatives up to a factor `3ⁿ`.
* `opA_const_ddl`: constant-coefficient operators commute with all `∂_l` on smooth functions.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric
open scoped ContDiff

/-! ### Localized Sobolev bound -/

/-- The constant coefficients `δᵢⱼ` of the flat Laplacian. -/
def kdA : Fin 3 → Fin 3 → R3 → ℝ := fun i j _ => kd i j

theorem opA_kdA (f : R3 → ℝ) (x : R3) : opA kdA f x = lapl f x := by
  unfold opA kdA lapl kd
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem lapl_sq_le_hessSq (f : R3 → ℝ) (x : R3) : lapl f x ^ 2 ≤ 3 * hessSq f x := by
  have h1 : lapl f x ^ 2 ≤ 3 * ∑ i, dd i (dd i f) x ^ 2 := by
    have := sum_abs_sq_le (fun i => dd i (dd i f) x)
    refine le_trans ?_ this
    rw [lapl, sq_le_sq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _)
  refine h1.trans ?_
  gcongr
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => dd i (dd j f) x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Localized Sobolev bound.** -/
theorem local_sobolev_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ (w : R3 → ℝ) (x : R3) (ρ : ℝ),
    ContDiff ℝ ∞ w → 0 < ρ → ρ ≤ 1 →
    |w x| ^ 2 ≤ C / ρ ^ 4 * ((∫ y in ball x ρ, w y ^ 2) + (∫ y in ball x ρ, gradSq w y) +
      ∫ y in ball x ρ, hessSq w y) := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  set S := sobolevConst
  have hS := sobolevConst_nonneg
  refine ⟨2 * S * (1 + 9 + 5184 * K ^ 2 + 15552 * K ^ 2) + 1, by positivity,
    fun w x ρ hw hρ hρ1 => ?_⟩
  obtain ⟨χ, hχ⟩ := hcut x (ρ / 2) ρ (by positivity) (by linarith)
  set v : R3 → ℝ := fun z => χ z * w z with hvdef
  have hvT : IsTest v := ⟨hχ.smooth.mul hw, hχ.compact.mul_right⟩
  have hvsupp : tsupport v ⊆ ball x ρ :=
    (tsupport_mul_subset_left (f := χ) (g := w)).trans hχ.tsupport_sub
  have hvx : v x = w x := by
    simp [v, hχ.eq_one x (mem_closedBall_self (by positivity))]
  have hsob := sobolev_sq_le hvT x
  rw [hvx] at hsob
  have hgap : ρ - ρ / 2 = ρ / 2 := by ring
  -- `∫ v² ≤ ∫_B w²`
  have hiW : IntegrableOn (fun y => w y ^ 2) (ball x ρ) :=
    integrableOn_ball_of_continuous (hw.continuous.pow 2) x ρ
  have hiG : IntegrableOn (fun y => gradSq w y) (ball x ρ) :=
    integrableOn_ball_of_continuous (continuous_gradSq hw) x ρ
  have hiH : IntegrableOn (fun y => hessSq w y) (ball x ρ) :=
    integrableOn_ball_of_continuous (continuous_hessSq hw) x ρ
  have hv0 : ∀ y, y ∉ ball x ρ → v y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hvsupp h))
  have hI1 : ∫ y, v y ^ 2 ≤ ∫ y in ball x ρ, w y ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x ρ) fun y hy => by
      rw [hv0 y hy]; ring]
    refine setIntegral_mono_on (integrableOn_ball_of_continuous (hvT.continuous.pow 2) x ρ)
      hiW measurableSet_ball fun y _ => ?_
    simp only [v, mul_pow]
    have h1 : χ y ^ 2 ≤ 1 := by
      have := hχ.le_one y; have := hχ.nonneg y; nlinarith
    nlinarith [sq_nonneg (w y)]
  -- `∫ (Δv)² ≤ ∫_B (9 |∇²w|² + c₁ |∇w|² + c₂ w²)`
  have hlapl0 : ∀ y, y ∉ ball x ρ → lapl v y = 0 := fun y hy => by
    simp [lapl, dd_dd_eq_zero_of_notMem_tsupport (fun h => hy (hvsupp h))]
  have hpt : ∀ y, lapl v y ^ 2 ≤ 9 * hessSq w y + 5184 * K ^ 2 / ρ ^ 2 * gradSq w y +
      15552 * K ^ 2 / ρ ^ 4 * w y ^ 2 := fun y => by
    have h1 := sq_opA_mul_cutoff_le hχ (by linarith : ρ / 2 < ρ) hw (a := kdA) (y := y)
      fun i j => (abs_kd_le i j).trans (by norm_num)
    rw [opA_kdA, opA_kdA, hgap] at h1
    have h2 := lapl_sq_le_hessSq w y
    have e1 : 1296 * K ^ 2 / (ρ / 2) ^ 2 = 5184 * K ^ 2 / ρ ^ 2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    have e2 : 972 * K ^ 2 / (ρ / 2) ^ 4 = 15552 * K ^ 2 / ρ ^ 4 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e1, e2] at h1
    linarith
  have hI2 : ∫ y, lapl v y ^ 2 ≤ ∫ y in ball x ρ, (9 * hessSq w y +
      5184 * K ^ 2 / ρ ^ 2 * gradSq w y + 15552 * K ^ 2 / ρ ^ 4 * w y ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x ρ) fun y hy => by
      rw [hlapl0 y hy]; ring]
    refine setIntegral_mono_on (integrableOn_ball_of_continuous ?_ x ρ)
      (((hiH.const_mul 9).add (hiG.const_mul _)).add (hiW.const_mul _)) measurableSet_ball
      fun y _ => hpt y
    unfold lapl
    exact (continuous_finsetSum _ fun i _ => ((hvT.dd i).dd i).continuous).pow 2
  have e1 := integral_add ((hiH.const_mul 9).add (hiG.const_mul (5184 * K ^ 2 / ρ ^ 2)))
    (hiW.const_mul (15552 * K ^ 2 / ρ ^ 4))
  have e2 := integral_add (hiH.const_mul 9) (hiG.const_mul (5184 * K ^ 2 / ρ ^ 2))
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul] at hI2
  set IW := ∫ y in ball x ρ, w y ^ 2
  set IG := ∫ y in ball x ρ, gradSq w y
  set IH := ∫ y in ball x ρ, hessSq w y
  have hIW : 0 ≤ IW := setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have hIG : 0 ≤ IG := setIntegral_nonneg measurableSet_ball fun y _ => gradSq_nonneg w y
  have hIH : 0 ≤ IH := setIntegral_nonneg measurableSet_ball fun y _ => hessSq_nonneg w y
  -- assemble, using `ρ ≤ 1`
  have hρ2 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
  have hρ4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hρ4p : 0 < ρ ^ 4 := by positivity
  have hb : (∫ y, v y ^ 2) + ∫ y, lapl v y ^ 2 ≤
      (1 + 9 + 5184 * K ^ 2 + 15552 * K ^ 2) / ρ ^ 4 * (IW + IG + IH) := by
    have t1 : IW ≤ IW / ρ ^ 4 := le_div_self hIW hρ4p hρ4
    have t2 : 9 * IH ≤ 9 * IH / ρ ^ 4 := le_div_self (by positivity) hρ4p hρ4
    have t3 : 5184 * K ^ 2 / ρ ^ 2 * IG ≤ 5184 * K ^ 2 / ρ ^ 4 * IG := by
      gcongr
    have hsum : (1 + 9 + 5184 * K ^ 2 + 15552 * K ^ 2) / ρ ^ 4 * (IW + IG + IH) =
        IW / ρ ^ 4 + 9 * IH / ρ ^ 4 + 5184 * K ^ 2 / ρ ^ 4 * IG + 15552 * K ^ 2 / ρ ^ 4 * IW +
          (IG / ρ ^ 4 + 9 * IW / ρ ^ 4 + 9 * IG / ρ ^ 4 + IH / ρ ^ 4 +
            5184 * K ^ 2 / ρ ^ 4 * (IW + IH) + 15552 * K ^ 2 / ρ ^ 4 * (IG + IH)) := by ring
    have hrest : 0 ≤ IG / ρ ^ 4 + 9 * IW / ρ ^ 4 + 9 * IG / ρ ^ 4 + IH / ρ ^ 4 +
        5184 * K ^ 2 / ρ ^ 4 * (IW + IH) + 15552 * K ^ 2 / ρ ^ 4 * (IG + IH) := by positivity
    rw [hsum]
    linarith
  calc |w x| ^ 2 ≤ 2 * S * ((∫ y, v y ^ 2) + ∫ y, lapl v y ^ 2) := hsob
    _ ≤ 2 * S * ((1 + 9 + 5184 * K ^ 2 + 15552 * K ^ 2) / ρ ^ 4 * (IW + IG + IH)) := by
        gcongr
    _ ≤ (2 * S * (1 + 9 + 5184 * K ^ 2 + 15552 * K ^ 2) + 1) / ρ ^ 4 * (IW + IG + IH) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right
          hρ4p]
        nlinarith [mul_nonneg hIW hIG, add_nonneg (add_nonneg hIW hIG) hIH]

/-! ### Iterated coordinate derivatives -/

/-- The iterated coordinate derivative `∂_{l₁} ⋯ ∂_{lₖ} f`. -/
noncomputable def ddl : List (Fin 3) → (R3 → ℝ) → R3 → ℝ
  | [], f => f
  | i :: l, f => dd i (ddl l f)

@[simp] theorem ddl_nil (f : R3 → ℝ) : ddl [] f = f := rfl

@[simp] theorem ddl_cons (i : Fin 3) (l : List (Fin 3)) (f : R3 → ℝ) :
    ddl (i :: l) f = dd i (ddl l f) := rfl

theorem contDiff_ddl {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ l, ContDiff ℝ ∞ (ddl l f)
  | [] => hf
  | i :: l => contDiff_dd (contDiff_ddl hf l) i

/-- **Coordinate form of the iterated Fréchet derivative.** -/
theorem iteratedFDeriv_ev_eq_ddl {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (l : Fin n → Fin 3) (x : R3),
      iteratedFDeriv ℝ n f x (fun k => ev (l k)) = ddl (List.ofFn l) f x
  | 0, l, x => by simp
  | n + 1, l, x => by
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, ddl_cons]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)) x
    rw [← fderiv_continuousMultilinear_apply_const_apply hdiff]
    have h : (fun y => iteratedFDeriv ℝ n f y (Fin.tail fun k => ev (l k))) =
        ddl (List.ofFn fun i => l i.succ) f := by
      funext y
      exact iteratedFDeriv_ev_eq_ddl hf n (fun i => l i.succ) y
    rw [h]
    rfl

theorem ev_expand (m : R3) : m = ∑ i, m i • ev i := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr m
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
  exact h.symm

/-- **Fréchet norm from coordinate derivatives**: `‖Dⁿf(x)‖ ≤ Σ_l |Dⁿf(x)(e_l)|`. -/
theorem norm_iteratedFDeriv_le_sum (f : R3 → ℝ) (n : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ n f x‖ ≤
      ∑ l : Fin n → Fin 3, |iteratedFDeriv ℝ n f x (fun k => ev (l k))| := by
  set M := iteratedFDeriv ℝ n f x
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun m => ?_
  have hm : m = fun k => ∑ i, m k i • ev i := funext fun k => ev_expand (m k)
  have hMm : M m = M (fun k => ∑ i, m k i • ev i) := by rw [← hm]
  rw [hMm, ContinuousMultilinearMap.map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul]
  simp only [Real.norm_eq_abs, Finset.abs_prod]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _)
    fun k _ => ?_) (abs_nonneg _)
  have h := PiLp.norm_apply_le (m k) (l k)
  simpa [Real.norm_eq_abs] using h

theorem norm_iteratedFDeriv_le_of_ddl {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} {x : R3}
    {B : ℝ} (hB : ∀ l : Fin n → Fin 3, |ddl (List.ofFn l) f x| ≤ B) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 3 ^ n * B := by
  refine (norm_iteratedFDeriv_le_sum f n x).trans ?_
  calc ∑ l : Fin n → Fin 3, |iteratedFDeriv ℝ n f x (fun k => ev (l k))|
      ≤ ∑ _l : Fin n → Fin 3, B := Finset.sum_le_sum fun l _ => by
        rw [iteratedFDeriv_ev_eq_ddl hf]; exact hB l
    _ = 3 ^ n * B := by simp

theorem abs_ddl_le_norm {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {n : ℕ} (l : Fin n → Fin 3)
    (x : R3) : |ddl (List.ofFn l) f x| ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  rw [← iteratedFDeriv_ev_eq_ddl hf, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ n f x).le_opNorm _).trans_eq ?_
  simp [norm_ev]

/-! ### Commutation with constant-coefficient operators -/

/-- Constant coefficients as functions. -/
def constA (c : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → R3 → ℝ := fun i j _ => c i j

theorem dd_sum_const_mul {g : Fin 3 → Fin 3 → R3 → ℝ} (hg : ∀ i j, Differentiable ℝ (g i j))
    (c : Fin 3 → Fin 3 → ℝ) (k : Fin 3) (x : R3) :
    dd k (fun y => ∑ i, ∑ j, c i j * g i j y) x = ∑ i, ∑ j, c i j * dd k (g i j) x := by
  unfold dd
  rw [fderiv_fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((hg i j) x).const_mul (c i j)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sum fun j _ => ((hg i j) x).const_mul (c i j)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_const_mul ((hg i j) x)]
  simp

theorem opA_const_dd (c : Fin 3 → Fin 3 → ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin 3) :
    opA (constA c) (dd k f) = dd k (opA (constA c) f) := by
  have hd : ∀ {g : R3 → ℝ}, ContDiff ℝ ∞ g → Differentiable ℝ g := fun hg =>
    hg.differentiable (by simp)
  funext x
  have h1 : opA (constA c) f = fun y => ∑ i, ∑ j, c i j * dd i (dd j f) y := rfl
  rw [h1, dd_sum_const_mul (fun i j => hd (contDiff_dd (contDiff_dd hf j) i)) c k x]
  simp only [opA, constA]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : dd j (dd k f) = dd k (dd j f) := funext fun y =>
    dd_comm (hf.contDiffAt.of_le (by simp)) j k
  have e2 : dd i (dd k (dd j f)) x = dd k (dd i (dd j f)) x :=
    dd_comm ((contDiff_dd hf j).contDiffAt.of_le (by simp)) i k
  rw [e1, e2]

theorem contDiff_opA_const (c : Fin 3 → Fin 3 → ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (opA (constA c) f) := by
  have h1 : opA (constA c) f = fun y => ∑ i, ∑ j, c i j * dd i (dd j f) y := rfl
  rw [h1]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (contDiff_dd (contDiff_dd hf j) i)

/-- **Constant-coefficient operators commute with every `∂_l`.** -/
theorem opA_const_ddl (c : Fin 3 → Fin 3 → ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ l, opA (constA c) (ddl l f) = ddl l (opA (constA c) f)
  | [] => rfl
  | i :: l => by
    rw [ddl_cons, opA_const_dd c (contDiff_ddl hf l), opA_const_ddl c hf l, ddl_cons]

end StationaryEnds.Elliptic
