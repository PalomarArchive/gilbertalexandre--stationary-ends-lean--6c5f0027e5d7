module

public import StationaryEnds.EllipticRegularity.Analyticity

/-!
# The Leibniz rule for iterated coordinate derivatives and `L²` product bounds

* `splits l`: the `2^|l|` ordered ways of distributing the indices of `l` between two factors;
  `sum_splits_eq` counts them by length (`C(|l|, i)` splits put `i` indices on the left).
* `ddl_mul`: the higher-order Leibniz rule `∂_l (f g) = Σ_{(l₁, l₂)} ∂_{l₁} f ∂_{l₂} g`, and
  `ddl_mul_eq_add`: its form with the term `f ∂_l g` split off (the commutator `[∂_l, f]`).
* `ddl_dd_comm`, `ddl_append`: `∂_l` commutes with every `∂ᵢ` on smooth functions.
* `nb x₀ ρ f = (∫_{B(x₀,ρ)} f²)^{1/2}`, with Minkowski (`nb_add_le`, `nb_list_sum_le`) and the
  sup–`L²` product bound `nb_mul_le`.
* `LB`/`SB`: `L²` and sup bounds of all derivatives of a given order on a ball.
* `nb_ddl_mul_le`, `abs_ddl_mul_le`, `nb_ddl_comm_le`: majorant bounds for the derivatives of a
  product (and of a commutator), placing the sup norm on the factor carrying fewer derivatives.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric
open scoped ContDiff

/-! ### Splitting a list between two factors -/

/-- All ordered distributions of the entries of `l` between a left and a right list. -/
def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: l => (splits l).map (fun p => (a :: p.1, p.2)) ++ (splits l).map (fun p => (p.1, a :: p.2))

theorem length_add_of_mem_splits {α : Type*} :
    ∀ {l : List α} {p : List α × List α}, p ∈ splits l → p.1.length + p.2.length = l.length
  | [], p, hp => by
    simp only [splits, List.mem_singleton] at hp
    subst hp; rfl
  | a :: l, p, hp => by
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := length_add_of_mem_splits hq
      simp only [List.length_cons]; omega
    · have := length_add_of_mem_splits hq
      simp only [List.length_cons]; omega

theorem sum_range_choose_succ (n : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (φ (i + 1) (n - i) + φ i (n - i + 1)) =
      ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) * φ i (n + 1 - i) := by
  rw [Finset.sum_range_succ' (fun i => ((n + 1).choose i : ℝ) * φ i (n + 1 - i))]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_range_succ (fun i => (n.choose (i + 1) : ℝ) * φ (i + 1) (n + 1 - (i + 1)))]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero]
  have h1 : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * φ (i + 1) (n + 1 - (i + 1)) =
      (n.choose i : ℝ) * φ (i + 1) (n - i) := fun i _ => by
    rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * φ i (n - i + 1) =
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * φ (i + 1) (n + 1 - (i + 1)) +
        φ 0 (n + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n - (i + 1) + 1 = n + 1 - (i + 1) by omega]
  rw [Finset.sum_congr rfl h1, h2]
  ring

/-- **Counting splits by length.** -/
theorem sum_splits_eq {α : Type*} (φ : ℕ → ℕ → ℝ) : ∀ l : List α,
    ((splits l).map fun p => φ p.1.length p.2.length).sum =
      ∑ i ∈ Finset.range (l.length + 1), (l.length.choose i : ℝ) * φ i (l.length - i)
  | [] => by simp [splits]
  | a :: l => by
    have ih := sum_splits_eq (fun i j => φ (i + 1) j + φ i (j + 1)) l
    simp only [splits, List.map_append, List.map_map, List.sum_append, List.length_cons]
    rw [← sum_range_choose_succ, ← ih, ← List.sum_map_add]
    rfl

/-- Splitting off the unique split whose left part is empty. -/
theorem sum_splits_nil_add {α M : Type*} [AddCommMonoid M] (h : List α × List α → M) :
    ∀ l : List α, ((splits l).map h).sum =
      h ([], l) + ((splits l).map fun p => if p.1 = [] then 0 else h p).sum
  | [] => by simp [splits]
  | a :: l => by
    have ih := sum_splits_nil_add (fun p => h (p.1, a :: p.2)) l
    simp only [splits, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      reduceCtorEq, ↓reduceIte] at ih ⊢
    rw [ih]
    abel

/-! ### Calculus of iterated coordinate derivatives -/

theorem differentiable_of_smooth {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

theorem ddl_append (l l' : List (Fin 3)) (f : R3 → ℝ) : ddl (l ++ l') f = ddl l (ddl l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, ddl_cons, ih]

theorem ddl_dd (l : List (Fin 3)) (i : Fin 3) (f : R3 → ℝ) : ddl l (dd i f) = ddl (l ++ [i]) f := by
  rw [ddl_append]; rfl

/-- `∂_l` commutes with every coordinate derivative on smooth functions. -/
theorem ddl_dd_comm {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ∀ l : List (Fin 3), ddl l (dd i f) = dd i (ddl l f)
  | [] => rfl
  | a :: l => by
    rw [ddl_cons, ddl_dd_comm hf i l, ddl_cons]
    funext x
    exact dd_comm ((contDiff_ddl hf l).contDiffAt.of_le (by simp)) a i

theorem dd_fun_add {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) : dd i (fun y => f y + g y) = fun y => dd i f y + dd i g y :=
  funext fun y => dd_add (hf y) (hg y) i

theorem ddl_add {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ l : List (Fin 3), ddl l (fun y => f y + g y) = fun y => ddl l f y + ddl l g y
  | [] => rfl
  | a :: l => by
    rw [ddl_cons, ddl_add hf hg l]
    exact dd_fun_add (differentiable_of_smooth (contDiff_ddl hf l))
      (differentiable_of_smooth (contDiff_ddl hg l)) a

theorem dd_const_mul (c : ℝ) {f : R3 → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) :
    dd i (fun y => c * f y) = fun y => c * dd i f y := by
  funext y
  simp [dd, fderiv_const_mul (hf y)]

theorem ddl_const_mul (c : ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ l : List (Fin 3), ddl l (fun y => c * f y) = fun y => c * ddl l f y
  | [] => rfl
  | a :: l => by
    rw [ddl_cons, ddl_const_mul c hf l]
    exact dd_const_mul c (differentiable_of_smooth (contDiff_ddl hf l)) a

theorem dd_const (c : ℝ) (i : Fin 3) : dd i (fun _ : R3 => c) = fun _ => 0 := by
  funext y; simp [dd]

theorem ddl_const_of_ne_nil (c : ℝ) : ∀ {l : List (Fin 3)}, l ≠ [] →
    ddl l (fun _ : R3 => c) = fun _ => 0
  | [], h => (h rfl).elim
  | a :: [], _ => dd_const c a
  | a :: b :: l, _ => by
    rw [ddl_cons, ddl_const_of_ne_nil c (List.cons_ne_nil b l)]
    exact dd_const 0 a

theorem dd_list_sum {β : Type*} (L : List β) (h : β → R3 → ℝ)
    (hh : ∀ b ∈ L, Differentiable ℝ (h b)) (i : Fin 3) (x : R3) :
    dd i (fun y => (L.map fun b => h b y).sum) x = (L.map fun b => dd i (h b) x).sum := by
  induction L with
  | nil => simp [dd]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := hh b List.mem_cons_self
    have hL : ∀ c ∈ L, Differentiable ℝ (h c) := fun c hc => hh c (List.mem_cons_of_mem b hc)
    have hd : Differentiable ℝ (fun y => (L.map fun c => h c y).sum) := by
      clear ih
      induction L with
      | nil => simp
      | cons c L ih2 =>
        simp only [List.map_cons, List.sum_cons]
        exact (hL c List.mem_cons_self).add
          (ih2 (fun d hd => hh d (by simp at hd ⊢; tauto)) fun d hd => hL d
            (List.mem_cons_of_mem c hd))
    rw [dd_add (hb x) (hd x), ih hL]

/-- **The higher-order Leibniz rule.** -/
theorem ddl_mul {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ l : List (Fin 3), ddl l (fun y => f y * g y) =
      fun y => ((splits l).map fun p => ddl p.1 f y * ddl p.2 g y).sum
  | [] => by funext y; simp [splits]
  | a :: l => by
    rw [ddl_cons, ddl_mul hf hg l]
    funext x
    have hdiff : ∀ p ∈ splits l, Differentiable ℝ (fun y => ddl p.1 f y * ddl p.2 g y) :=
      fun p _ => (differentiable_of_smooth (contDiff_ddl hf p.1)).mul
        (differentiable_of_smooth (contDiff_ddl hg p.2))
    rw [dd_list_sum (splits l) (fun p y => ddl p.1 f y * ddl p.2 g y) hdiff a x]
    simp only [splits, List.map_append, List.map_map, List.sum_append, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, ddl_cons]
    rw [dd_mul (differentiable_of_smooth (contDiff_ddl hf p.1) x)
      (differentiable_of_smooth (contDiff_ddl hg p.2) x)]
    ring

/-- The Leibniz rule with the term `f ∂_l g` split off: the rest is the commutator `[∂_l, f] g`. -/
theorem ddl_mul_eq_add {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin 3)) (y : R3) :
    ddl l (fun z => f z * g z) y = f y * ddl l g y +
      ((splits l).map fun p => if p.1 = [] then 0 else ddl p.1 f y * ddl p.2 g y).sum := by
  rw [ddl_mul hf hg l]
  exact sum_splits_nil_add (fun p => ddl p.1 f y * ddl p.2 g y) l

/-! ### `L²` norms on balls -/

/-- The `L²` norm on the ball `B(x₀, ρ)`. -/
noncomputable def nb (x₀ : R3) (ρ : ℝ) (f : R3 → ℝ) : ℝ := √(∫ x in ball x₀ ρ, f x ^ 2)

theorem nb_nonneg (x₀ : R3) (ρ : ℝ) (f : R3 → ℝ) : 0 ≤ nb x₀ ρ f := Real.sqrt_nonneg _

theorem integral_sq_nonneg (x₀ : R3) (ρ : ℝ) (f : R3 → ℝ) : 0 ≤ ∫ x in ball x₀ ρ, f x ^ 2 :=
  setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _

theorem sq_nb (x₀ : R3) (ρ : ℝ) (f : R3 → ℝ) : nb x₀ ρ f ^ 2 = ∫ x in ball x₀ ρ, f x ^ 2 :=
  Real.sq_sqrt (integral_sq_nonneg x₀ ρ f)

theorem memLp_two_ball {f : R3 → ℝ} (hf : Continuous f) (x₀ : R3) (ρ : ℝ) :
    MemLp f (ENNReal.ofReal 2) (volume.restrict (ball x₀ ρ)) := by
  rw [show ENNReal.ofReal 2 = 2 by simp]
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (integrableOn_ball_of_continuous (hf.pow 2) x₀ ρ)

/-- **Cauchy–Schwarz on a ball.** -/
theorem integral_mul_le_nb {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (x₀ : R3)
    (ρ : ℝ) : ∫ x in ball x₀ ρ, f x * g x ≤ nb x₀ ρ f * nb x₀ ρ g := by
  have hH := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_two_ball hf x₀ ρ) (memLp_two_ball hg x₀ ρ)
  have e : ∀ (h : R3 → ℝ), (fun x => ‖h x‖ ^ (2 : ℝ)) = fun x => h x ^ 2 := fun h => by
    funext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e f, e g, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  refine le_trans ?_ hH
  refine integral_mono (integrableOn_ball_of_continuous (hf.mul hg) x₀ ρ)
    (integrableOn_ball_of_continuous ((hf.norm).mul hg.norm) x₀ ρ) fun x => ?_
  simp only [Real.norm_eq_abs]
  rw [← abs_mul]; exact le_abs_self _

/-- **Minkowski on a ball.** -/
theorem nb_add_le {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun x => f x + g x) ≤ nb x₀ ρ f + nb x₀ ρ g := by
  have hif : Integrable (fun x => f x ^ 2) (volume.restrict (ball x₀ ρ)) :=
    integrableOn_ball_of_continuous (hf.pow 2) x₀ ρ
  have hig : Integrable (fun x => g x ^ 2) (volume.restrict (ball x₀ ρ)) :=
    integrableOn_ball_of_continuous (hg.pow 2) x₀ ρ
  have hifg : Integrable (fun x => 2 * (f x * g x)) (volume.restrict (ball x₀ ρ)) :=
    (integrableOn_ball_of_continuous (hf.mul hg) x₀ ρ).const_mul 2
  have hi1 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) (volume.restrict (ball x₀ ρ)) :=
    hif.add hifg
  have e : ∫ x in ball x₀ ρ, (f x + g x) ^ 2 =
      (∫ x in ball x₀ ρ, f x ^ 2) + 2 * (∫ x in ball x₀ ρ, f x * g x) +
        ∫ x in ball x₀ ρ, g x ^ 2 := by
    have h1 : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    rw [h1, integral_add hi1 hig, integral_add hif hifg, integral_const_mul]
  have hcs := integral_mul_le_nb hf hg x₀ ρ
  unfold nb
  rw [Real.sqrt_le_left (by positivity), e]
  have h1 := Real.sq_sqrt (integral_sq_nonneg x₀ ρ f)
  have h2 := Real.sq_sqrt (integral_sq_nonneg x₀ ρ g)
  unfold nb at hcs
  nlinarith

theorem continuous_list_sum {β : Type*} (L : List β) (h : β → R3 → ℝ)
    (hh : ∀ b ∈ L, Continuous (h b)) : Continuous (fun y => (L.map fun b => h b y).sum) := by
  induction L with
  | nil => simp [continuous_const]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hh b List.mem_cons_self).add (ih fun c hc => hh c (List.mem_cons_of_mem b hc))

theorem nb_list_sum_le {β : Type*} (L : List β) (h : β → R3 → ℝ)
    (hh : ∀ b ∈ L, Continuous (h b)) (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun y => (L.map fun b => h b y).sum) ≤ (L.map fun b => nb x₀ ρ (h b)).sum := by
  induction L with
  | nil => simp [nb]
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : ∀ c ∈ L, Continuous (h c) := fun c hc => hh c (List.mem_cons_of_mem b hc)
    exact (nb_add_le (hh b List.mem_cons_self) (continuous_list_sum L h hL) x₀ ρ).trans
      (add_le_add le_rfl (ih hL))

theorem nb_le_of_sq_le {f g : R3 → ℝ} (hg : Continuous g) {x₀ : R3} {ρ : ℝ}
    (h : ∀ x ∈ ball x₀ ρ, f x ^ 2 ≤ g x ^ 2) (hf : Continuous f) : nb x₀ ρ f ≤ nb x₀ ρ g :=
  Real.sqrt_le_sqrt (setIntegral_mono_on (integrableOn_ball_of_continuous (hf.pow 2) x₀ ρ)
    (integrableOn_ball_of_continuous (hg.pow 2) x₀ ρ) measurableSet_ball h)

theorem nb_const_mul (c : ℝ) {f : R3 → ℝ} (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun x => c * f x) = |c| * nb x₀ ρ f := by
  unfold nb
  have e : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * f x ^ 2 := by funext x; ring
  rw [e, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Sup–`L²` product bound.** -/
theorem nb_mul_le {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) {x₀ : R3} {ρ X : ℝ}
    (hX : 0 ≤ X) (h : ∀ x ∈ ball x₀ ρ, |f x| ≤ X) :
    nb x₀ ρ (fun x => f x * g x) ≤ X * nb x₀ ρ g := by
  have h1 : nb x₀ ρ (fun x => f x * g x) ≤ nb x₀ ρ (fun x => X * g x) := by
    refine nb_le_of_sq_le (g := fun x => X * g x) (continuous_const.mul hg) (fun x hx => ?_)
      (hf.mul hg)
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  rw [nb_const_mul, abs_of_nonneg hX] at h1
  exact h1

theorem nb_mono {f : R3 → ℝ} (hf : Continuous f) (x₀ : R3) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    nb x₀ ρ f ≤ nb x₀ ρ' f :=
  Real.sqrt_le_sqrt (setIntegral_ball_mono (hf.pow 2) (fun _ => sq_nonneg _) (ball_subset_ball h))

theorem nb_const (c : ℝ) (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun _ => c) = |c| * √(volume.real (ball x₀ ρ)) := by
  unfold nb
  rw [setIntegral_const, smul_eq_mul, Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq_eq_abs,
    mul_comm]

theorem nb_zero (x₀ : R3) (ρ : ℝ) : nb x₀ ρ (fun _ => 0) = 0 := by simp [nb]

theorem nb_le_of_abs_le {f : R3 → ℝ} (hf : Continuous f) {x₀ : R3} {ρ X : ℝ} (hX : 0 ≤ X)
    (h : ∀ x ∈ ball x₀ ρ, |f x| ≤ X) : nb x₀ ρ f ≤ X * √(volume.real (ball x₀ ρ)) := by
  have h1 := nb_mul_le hf continuous_const hX h (g := fun _ => 1)
  simp only [mul_one] at h1
  rw [nb_const, abs_one, one_mul] at h1
  exact h1

/-! ### Bounds of all derivatives of one order -/

/-- `L²` bound of all derivatives of order `j` on `B(x₀, ρ)`. -/
def LB (x₀ : R3) (f : R3 → ℝ) (j : ℕ) (ρ X : ℝ) : Prop :=
  ∀ l : List (Fin 3), l.length = j → nb x₀ ρ (ddl l f) ≤ X

/-- Sup bound of all derivatives of order `j` on `B(x₀, ρ)`. -/
def SB (x₀ : R3) (f : R3 → ℝ) (j : ℕ) (ρ X : ℝ) : Prop :=
  ∀ l : List (Fin 3), l.length = j → ∀ x ∈ ball x₀ ρ, |ddl l f x| ≤ X

theorem LB.mono_bound {x₀ : R3} {f : R3 → ℝ} {j : ℕ} {ρ X Y : ℝ} (h : LB x₀ f j ρ X)
    (hXY : X ≤ Y) : LB x₀ f j ρ Y := fun l hl => (h l hl).trans hXY

theorem SB.mono_bound {x₀ : R3} {f : R3 → ℝ} {j : ℕ} {ρ X Y : ℝ} (h : SB x₀ f j ρ X)
    (hXY : X ≤ Y) : SB x₀ f j ρ Y := fun l hl x hx => (h l hl x hx).trans hXY

theorem LB.dd {x₀ : R3} {f : R3 → ℝ} {j : ℕ} {ρ X : ℝ} (h : LB x₀ f (j + 1) ρ X) (i : Fin 3) :
    LB x₀ (dd i f) j ρ X := fun l hl => by
  rw [ddl_dd]; exact h _ (by simp [hl])

theorem SB.dd {x₀ : R3} {f : R3 → ℝ} {j : ℕ} {ρ X : ℝ} (h : SB x₀ f (j + 1) ρ X) (i : Fin 3) :
    SB x₀ (dd i f) j ρ X := fun l hl x hx => by
  rw [ddl_dd]; exact h _ (by simp [hl]) x hx

theorem SB_nonneg {x₀ : R3} {f : R3 → ℝ} {j : ℕ} {ρ X : ℝ} (h : SB x₀ f j ρ X) (hρ : 0 < ρ) :
    0 ≤ X :=
  (abs_nonneg _).trans (h (List.replicate j 0) (by simp) x₀ (mem_ball_self hρ))

/-! ### Derivatives of products -/

/-- The majorant term for `i` of the `k` derivatives on the left factor: the sup norm sits on the
factor carrying fewer derivatives. -/
noncomputable def pterm (sf yf sg yg : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if 2 * i ≤ k then sf i * yg (k - i) else yf i * sg (k - i)

theorem nb_split_le {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x₀ : R3}
    {ρ : ℝ} {k : ℕ} {sf yf sg yg : ℕ → ℝ} {p : List (Fin 3) × List (Fin 3)}
    (hp : p.1.length + p.2.length = k) (hsf0 : ∀ i, 0 ≤ sf i) (hsg0 : ∀ i, 0 ≤ sg i)
    (hfs : ∀ i, 2 * i ≤ k → SB x₀ f i ρ (sf i)) (hfy : ∀ i ≤ k, LB x₀ f i ρ (yf i))
    (hgs : ∀ i, 2 * i ≤ k → SB x₀ g i ρ (sg i))
    (hgy : ∀ i, i + p.1.length = k → LB x₀ g i ρ (yg i)) :
    nb x₀ ρ (fun y => ddl p.1 f y * ddl p.2 g y) ≤ pterm sf yf sg yg k p.1.length := by
  have hcf := (contDiff_ddl hf p.1).continuous
  have hcg := (contDiff_ddl hg p.2).continuous
  unfold pterm
  split_ifs with h
  · have h2 : k - p.1.length = p.2.length := by omega
    rw [h2]
    exact (nb_mul_le hcf hcg (hsf0 _) (hfs _ h p.1 rfl)).trans
      (mul_le_mul_of_nonneg_left (hgy _ (by omega) p.2 rfl) (hsf0 _))
  · have h2 : k - p.1.length = p.2.length := by omega
    rw [h2]
    have e : (fun y => ddl p.1 f y * ddl p.2 g y) = fun y => ddl p.2 g y * ddl p.1 f y := by
      funext y; ring
    rw [e, mul_comm]
    exact (nb_mul_le hcg hcf (hsg0 _) (hgs _ (by omega) p.2 rfl)).trans
      (mul_le_mul_of_nonneg_left (hfy _ (by omega) p.1 rfl) (hsg0 _))

/-- **`L²` majorant of the derivatives of a product.** -/
theorem nb_ddl_mul_le {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x₀ : R3}
    {ρ : ℝ} {k : ℕ} {sf yf sg yg : ℕ → ℝ} (hsf0 : ∀ i, 0 ≤ sf i) (hsg0 : ∀ i, 0 ≤ sg i)
    (hfs : ∀ i, 2 * i ≤ k → SB x₀ f i ρ (sf i)) (hfy : ∀ i ≤ k, LB x₀ f i ρ (yf i))
    (hgs : ∀ i, 2 * i ≤ k → SB x₀ g i ρ (sg i)) (hgy : ∀ i ≤ k, LB x₀ g i ρ (yg i)) :
    LB x₀ (fun y => f y * g y) k ρ
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * pterm sf yf sg yg k i) := by
  intro l hl
  rw [ddl_mul hf hg l]
  have hc : ∀ p ∈ splits l, Continuous (fun y => ddl p.1 f y * ddl p.2 g y) := fun p _ =>
    (contDiff_ddl hf p.1).continuous.mul (contDiff_ddl hg p.2).continuous
  refine (nb_list_sum_le (splits l) (fun p y => ddl p.1 f y * ddl p.2 g y) hc x₀ ρ).trans ?_
  have hle : ((splits l).map fun p => nb x₀ ρ (fun y => ddl p.1 f y * ddl p.2 g y)).sum ≤
      ((splits l).map fun p => pterm sf yf sg yg k p.1.length).sum :=
    List.sum_le_sum fun p hp => nb_split_le hf hg ((length_add_of_mem_splits hp).trans hl)
      hsf0 hsg0 hfs hfy hgs fun i hi => hgy i (by omega)
  refine hle.trans (le_of_eq ?_)
  have := sum_splits_eq (fun i _ => pterm sf yf sg yg k i) l
  rw [hl] at this
  exact this

/-- **`L²` majorant of the commutator `[∂_l, f] g`.** -/
theorem nb_ddl_comm_le {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x₀ : R3}
    {ρ : ℝ} {k : ℕ} {sf yf sg yg : ℕ → ℝ} (hsf0 : ∀ i, 0 ≤ sf i) (hsg0 : ∀ i, 0 ≤ sg i)
    (hfs : ∀ i, 2 * i ≤ k → SB x₀ f i ρ (sf i)) (hfy : ∀ i ≤ k, LB x₀ f i ρ (yf i))
    (hgs : ∀ i, 2 * i ≤ k → SB x₀ g i ρ (sg i)) (hgy : ∀ i < k, LB x₀ g i ρ (yg i))
    {l : List (Fin 3)} (hl : l.length = k) :
    nb x₀ ρ (fun y => ((splits l).map fun p =>
        if p.1 = [] then 0 else ddl p.1 f y * ddl p.2 g y).sum) ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (if i = 0 then 0 else pterm sf yf sg yg k i) := by
  have hc : ∀ p ∈ splits l,
      Continuous (fun y => if p.1 = [] then 0 else ddl p.1 f y * ddl p.2 g y) := fun p _ => by
    split_ifs
    · exact continuous_const
    · exact (contDiff_ddl hf p.1).continuous.mul (contDiff_ddl hg p.2).continuous
  refine (nb_list_sum_le (splits l) _ hc x₀ ρ).trans ?_
  have hle : ((splits l).map fun p => nb x₀ ρ
        (fun y => if p.1 = [] then 0 else ddl p.1 f y * ddl p.2 g y)).sum ≤
      ((splits l).map fun p =>
        if p.1.length = 0 then 0 else pterm sf yf sg yg k p.1.length).sum := by
    refine List.sum_le_sum fun p hp => ?_
    by_cases h0 : p.1 = []
    · simp [h0, nb]
    · have hlen : p.1.length ≠ 0 := by simpa using h0
      simp only [h0, hlen, ↓reduceIte]
      have hp' := (length_add_of_mem_splits hp).trans hl
      exact nb_split_le hf hg hp' hsf0 hsg0 hfs hfy hgs fun i hi => hgy i (by omega)
  refine hle.trans (le_of_eq ?_)
  have := sum_splits_eq (fun i _ => if i = 0 then 0 else pterm sf yf sg yg k i) l
  rw [hl] at this
  exact this

theorem abs_list_sum_le (L : List ℝ) : |L.sum| ≤ (L.map abs).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Sup majorant of the derivatives of a product.** -/
theorem abs_ddl_mul_le {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x₀ : R3}
    {ρ : ℝ} {k : ℕ} {sf sg : ℕ → ℝ} (hsf0 : ∀ i, 0 ≤ sf i)
    (hfs : ∀ i ≤ k, SB x₀ f i ρ (sf i)) (hgs : ∀ i ≤ k, SB x₀ g i ρ (sg i)) :
    SB x₀ (fun y => f y * g y) k ρ
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (sf i * sg (k - i))) := by
  intro l hl x hx
  rw [ddl_mul hf hg l]
  have hle : |((splits l).map fun p => ddl p.1 f x * ddl p.2 g x).sum| ≤
      ((splits l).map fun p => sf p.1.length * sg (k - p.1.length)).sum := by
    refine (abs_list_sum_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun p hp => ?_
    have hlen := (length_add_of_mem_splits hp).trans hl
    have h2 : k - p.1.length = p.2.length := by omega
    simp only [Function.comp_apply, abs_mul]
    rw [h2]
    exact mul_le_mul (hfs _ (by omega) p.1 rfl x hx) (hgs _ (by omega) p.2 rfl x hx)
      (abs_nonneg _) (hsf0 _)
  refine hle.trans (le_of_eq ?_)
  have := sum_splits_eq (fun i _ => sf i * sg (k - i)) l
  rw [hl] at this
  exact this

end StationaryEnds.Elliptic
