module

public import StationaryEnds.Completion.PuncturedRegularity

/-!
# Small closed-ball norms under dilation

An analytic germ of order n has a C^{j,μ} norm after dilation
bounded by a fixed multiple of tⁿ. The estimate is uniform in
0 ≤ μ ≤ 1 and includes the boundary of the unit ball.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Punctured

variable {R t : ℝ} {f : Scalar} {n : ℕ}

lemma ddl_dilate_on (t a : ℝ) (h : ContDiffOn ℝ ∞ f (ball 0 R)) (l : List (Fin 3)) :
    EqOn (ddl l (fun x => a * f (t • x))) (fun x => a * t^l.length * ddl l f (t • x))
      ((fun x => t • x) ⁻¹' ball (0:R3) R) := by
  have hopen := isOpen_ball (x := (0:R3)) (ε := R) |>.preimage (continuous_const_smul t)
  induction l with
  | nil => intro x _; simp
  | cons i l ih =>
    intro y hy
    have hd := differentiableAt_of_contDiffOn isOpen_ball (contDiffOn_ddl isOpen_ball h l)
      (show t • y ∈ ball 0 R from hy)
    rw [ddl_cons,dd_eqOn hopen ih i hy,dd_scale hd,ddl_cons,List.length_cons,pow_succ]
    ring

lemma analytic_jet_bound (ha : AnalyticAt ℝ f 0) (hd : Decay n f)
    (l : List (Fin 3)) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:R3), |ddl l f x| ≤ C * ‖x‖ ^ (n-l.length) := by
  have hc := (analytic_ddl ha l).continuousAt
  have he : Decay (↑(n-l.length:ℕ)) (ddl l f) := by
    by_cases hl : l.length ≤ n
    · rw [Nat.cast_sub hl]
      exact hd.all_of_analytic ha l
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    exact decay_zero hc
  obtain ⟨C,hC,hb⟩ := (he.order hc).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb.bound] with x hx
  rwa [norm_pow,norm_norm,Real.norm_eq_abs] at hx

lemma analytic_dilation_jet (ha : AnalyticAt ℝ f 0) (hd : Decay n f) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a : ℝ, ∀ l : List (Fin 3), l.length ≤ j →
      ∀ x ∈ closedBall (0:R3) 1,
        DifferentiableAt ℝ (ddl l (fun y => a * f (t • y))) x ∧
        |ddl l (fun y => a * f (t • y)) x| ≤ |a| * C * t^n := by
  classical
  let V := {l : List (Fin 3) // l.length ≤ j}
  let : Fintype V := (List.finite_length_le (Fin 3) j).fintype
  choose C hC hB using fun l : V => analytic_jet_bound ha hd l.1
  let D := (∑ l, C l) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun l _ => (hC l).le)) zero_lt_one
  have hmax (l : V) : C l ≤ D := (Finset.single_le_sum
    (f := C) (fun q _ => (hC q).le) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and (eventually_all.mpr hB))
  have hreg : AnalyticOnNhd ℝ f (ball 0 r) := fun x hx => (hb x hx).1
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht htr ht1
  change 0 < t at ht
  change t < 1 at ht1
  intro a l hl x hx
  have htx := dilate_mem ht htr hx
  have han : AnalyticAt ℝ (fun y => a * f (t • y)) x :=
    analyticAt_const.fun_mul ((hreg _ htx).comp ((t • ContinuousLinearMap.id ℝ R3).analyticAt x))
  refine ⟨(analytic_ddl han l).differentiableAt,?_⟩
  rw [ddl_dilate_on t a hreg.contDiffOn_of_completeSpace l htx,abs_mul,abs_mul,
    abs_of_pos (pow_pos ht _)]
  have hw : ‖t • x‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hx)
  let L : V := ⟨l,hl⟩
  calc
    _ ≤ |a| * t^l.length * (C L * ‖t • x‖^(n-l.length)) :=
      mul_le_mul_of_nonneg_left ((hb _ htx).2 L) (by positivity)
    _ ≤ |a| * t^l.length * (D * t^(n-l.length)) := by
      have := (hC L).le
      have := hmax L
      gcongr
    _ = |a| * D * t^(l.length+(n-l.length)) := by rw [pow_add]; ring
    _ ≤ |a| * D * t^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le ht1.le (by omega)) (by positivity)

lemma cjNorm_of_jet_bound {μ C : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {j : ℕ} (h : ∀ l : List (Fin 3), l.length ≤ j+1 → ∀ x ∈ closedBall (0:R3) 1,
      DifferentiableAt ℝ (ddl l f) x ∧ |ddl l f x| ≤ C) :
    cjNorm μ j (closedBall 0 1) f ≤ ENNReal.ofReal (((∑ i, ‖cproj i‖) + 3) * C) := by
  let K : NNReal := ⟨(∑ i, ‖cproj i‖) * C,by positivity⟩
  refine cjNorm_le fun l hl => ?_
  have hd := h l (by omega)
  have hL : LipschitzOnWith K (ddl l f) (closedBall 0 1) := by
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun x hx => (hd x hx).1) ?_
    intro x hx
    change ‖fderiv ℝ (ddl l f) x‖ ≤ (∑ i, ‖cproj i‖) * C
    rw [(hasFDerivAt_dd_expand (hd x hx).1).fderiv,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (h (i::l) (by simp; omega) x hx).2 (norm_nonneg _)
  rw [add_mul]
  exact c0N_of_lipschitz hL hC (fun x hx => (hd x hx).2) hμ hμ1

theorem analytic_dilation (ha : AnalyticAt ℝ f 0) (hd : Decay n f) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ ∈ Icc (0:ℝ) 1, ∀ a : ℝ,
      cjNorm μ j (closedBall 0 1) (fun x => a * f (t • x)) ≤
        ENNReal.ofReal (|a| * C * t^n) := by
  obtain ⟨C,hC,he⟩ := analytic_dilation_jet ha hd (j+1)
  refine ⟨((∑ i, ‖cproj i‖) + 3)*C,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  intro μ hμ a
  exact (cjNorm_of_jet_bound (by positivity : 0 ≤ |a| * C * t^n) hμ.1 hμ.2 (ht a)).trans_eq
    (congrArg ENNReal.ofReal (by ring))

theorem finite_dilation {ι : Type*} [Fintype ι] {u : ι → Scalar}
    (ha : ∀ i, AnalyticAt ℝ (u i) 0) (hd : ∀ i, Decay n (u i)) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ ∈ Icc (0:ℝ) 1, ∀ (a : ℝ) i,
      cjNorm μ j (closedBall 0 1) (fun x => a * u i (t • x)) ≤
        ENNReal.ofReal (|a| * C * t^n) := by
  classical
  choose C hC he using fun i => analytic_dilation (ha i) (hd i) j
  have hs : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨(∑ i, C i)+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr he,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  intro μ hμ a i
  have h₁ := (Finset.single_le_sum (f := C) (fun k _ => (hC k).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  exact (ht i μ hμ a).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) (by positivity)))

end StationaryEnds.Completion.Coupled
