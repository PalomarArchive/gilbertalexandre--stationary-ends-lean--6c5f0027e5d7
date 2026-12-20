module

public import StationaryEnds.QuotientBinomial
public import StationaryEnds.RadialGauge

/-!
# The quotient-binomial Banach algebras `X_p` (Lemma 5)

Elements of `XSpace p` are absolutely convergent *representations* `∑ c_{α j} x^α s^j`, indexed by
`QIdx = (Fin 3 → ℕ) × ℕ`, with the weighted `ℓ¹` norm `∑ |c_{α j}| (n + 1)^p / C(n, j)` of
`eq. (3.2)`, `n = |α| + 2j`. The space is realised isometrically as Mathlib's `lp _ 1` after
scaling coordinate `m` by `idxWeight p m`, so completeness is inherited from `lp`.
-/

@[expose] public section

namespace StationaryEnds

open scoped BigOperators ENNReal

/-! ### Multi-indices and weights -/

/-- Multi-index `(α, j)` of the representation monomial `x^α s^j`. -/
abbrev QIdx := (Fin 3 → ℕ) × ℕ

/-- Total degree `|α| + 2 j` of `x^α s^j`. -/
def qDeg (m : QIdx) : ℕ := m.1 0 + m.1 1 + m.1 2 + 2 * m.2

/-- Weight of the multi-index `m` in `X_p`. -/
noncomputable def idxWeight (p : ℕ) (m : QIdx) : ℝ := qWeight p (qDeg m) m.2

theorem snd_le_qDeg (m : QIdx) : m.2 ≤ qDeg m := by unfold qDeg; omega

theorem two_snd_le_qDeg (m : QIdx) : 2 * m.2 ≤ qDeg m := by unfold qDeg; omega

theorem idxWeight_pos (p : ℕ) (m : QIdx) : 0 < idxWeight p m :=
  qWeight_pos (snd_le_qDeg m)

theorem qDeg_add (a b : QIdx) : qDeg (a + b) = qDeg a + qDeg b := by
  simp only [qDeg, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem qDeg_zero : qDeg 0 = 0 := rfl

theorem idxWeight_zero (p : ℕ) : idxWeight p 0 = 1 := by
  simp [idxWeight, qWeight, qDeg_zero]

/-- Submultiplicativity of the index weights (`qWeight_submul`). -/
theorem idxWeight_add_le (p : ℕ) (a b : QIdx) :
    idxWeight p (a + b) ≤ idxWeight p a * idxWeight p b := by
  unfold idxWeight
  rw [qDeg_add]
  exact qWeight_submul (snd_le_qDeg a) (snd_le_qDeg b)

theorem idxWeight_mono {p q : ℕ} (hpq : p ≤ q) (m : QIdx) : idxWeight p m ≤ idxWeight q m := by
  unfold idxWeight qWeight
  have hc : (0 : ℝ) < ((qDeg m).choose m.2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (snd_le_qDeg m)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg
    (qDeg m) : (0 : ℝ) ≤ _)]) hpq) hc.le

/-! ### The Banach spaces -/

/-- The quotient-binomial representation space `X_p`, isometric to `ℓ¹(QIdx)` after scaling
coordinate `m` by `idxWeight p m`. -/
def XSpace (_p : ℕ) : Type := lp (fun _ : QIdx => ℝ) 1

namespace XSpace

variable {p : ℕ}

noncomputable instance : NormedAddCommGroup (XSpace p) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : QIdx => ℝ) 1))

noncomputable instance : NormedSpace ℝ (XSpace p) := inferInstanceAs (NormedSpace ℝ (lp (fun _ : QIdx => ℝ) 1))

instance : CompleteSpace (XSpace p) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : QIdx => ℝ) 1))

/-- The underlying scaled `ℓ¹` element. -/
def toLp (f : XSpace p) : lp (fun _ : QIdx => ℝ) 1 := f

/-- Reinterpret a scaled `ℓ¹` element. -/
def ofLp (p : ℕ) (u : lp (fun _ : QIdx => ℝ) 1) : XSpace p := u

@[simp] theorem toLp_ofLp (u : lp (fun _ : QIdx => ℝ) 1) : toLp (ofLp p u) = u := rfl

theorem toLp_add (f g : XSpace p) : toLp (f + g) = toLp f + toLp g := rfl

theorem toLp_smul (c : ℝ) (f : XSpace p) : toLp (c • f) = c • toLp f := rfl

theorem norm_toLp (f : XSpace p) : ‖toLp f‖ = ‖f‖ := rfl

/-- The coefficient `c_m` of `x^α s^j`, `m = (α, j)`. -/
noncomputable def coeff (f : XSpace p) (m : QIdx) : ℝ := toLp f m / idxWeight p m

theorem toLp_apply (f : XSpace p) (m : QIdx) : toLp f m = coeff f m * idxWeight p m := by
  rw [coeff, div_mul_cancel₀ _ (idxWeight_pos p m).ne']

@[simp] theorem coeff_add (f g : XSpace p) (m : QIdx) :
    coeff (f + g) m = coeff f m + coeff g m := by
  simp only [coeff, toLp_add, lp.coeFn_add, Pi.add_apply, add_div]

@[simp] theorem coeff_smul (c : ℝ) (f : XSpace p) (m : QIdx) :
    coeff (c • f) m = c * coeff f m := by
  simp only [coeff, toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

@[simp] theorem coeff_zero (m : QIdx) : coeff (0 : XSpace p) m = 0 := by
  show (0 : lp (fun _ : QIdx => ℝ) 1) m / idxWeight p m = 0
  simp

@[simp] theorem coeff_neg (f : XSpace p) (m : QIdx) : coeff (-f) m = -coeff f m := by
  have h := coeff_smul (-1) f m
  simpa using h

@[simp] theorem coeff_sub (f g : XSpace p) (m : QIdx) :
    coeff (f - g) m = coeff f m - coeff g m := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-- Extensionality: a series is determined by its coefficients. -/
theorem ext {f g : XSpace p} (h : ∀ m, coeff f m = coeff g m) : f = g := by
  show toLp f = toLp g
  refine lp.ext (funext fun m => ?_)
  rw [toLp_apply, toLp_apply, h]

theorem norm_eq_tsum_lp (f : XSpace p) : ‖f‖ = ∑' m, |toLp f m| := by
  rw [← norm_toLp, lp.norm_eq_tsum_rpow (by norm_num)]
  simp [Real.norm_eq_abs]

theorem summable_abs_toLp (f : XSpace p) : Summable fun m => |toLp f m| := by
  have h := (lp.memℓp (toLp f)).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs] using h

theorem abs_toLp_eq (f : XSpace p) (m : QIdx) : |toLp f m| = |coeff f m| * idxWeight p m := by
  rw [toLp_apply, abs_mul, abs_of_pos (idxWeight_pos p m)]

/-- Absolute summability of the weighted coefficients. -/
theorem summable_coeff (f : XSpace p) :
    Summable fun m => |coeff f m| * idxWeight p m := by
  simpa [abs_toLp_eq] using summable_abs_toLp f

/-- **Norm formula** `‖f‖ = ∑ |c_m| w_p(m)`. -/
theorem norm_eq_tsum (f : XSpace p) : ‖f‖ = ∑' m, |coeff f m| * idxWeight p m := by
  rw [norm_eq_tsum_lp]
  simp only [abs_toLp_eq]

theorem abs_coeff_mul_le (f : XSpace p) (m : QIdx) : |coeff f m| * idxWeight p m ≤ ‖f‖ := by
  rw [← abs_toLp_eq, ← norm_toLp]
  exact lp.norm_apply_le_norm (by norm_num) (toLp f) m

/-- Coefficient extraction as a continuous linear functional. -/
noncomputable def coeffL (p : ℕ) (m : QIdx) : XSpace p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff f m
      map_add' := fun f g => coeff_add f g m
      map_smul' := fun c f => by simp }
    (idxWeight p m)⁻¹ (fun f => by
      have h := abs_coeff_mul_le f m
      have hw := idxWeight_pos p m
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      rw [inv_mul_eq_div, le_div_iff₀ hw]
      exact h)

@[simp] theorem coeffL_apply (m : QIdx) (f : XSpace p) : coeffL p m f = coeff f m := rfl

/-! ### Monomials -/

/-- The monomial `c x^α s^j` as an element of `X_p`. -/
noncomputable def single (p : ℕ) (m : QIdx) (c : ℝ) : XSpace p :=
  ofLp p (lp.single 1 m (c * idxWeight p m))

theorem coeff_single (m : QIdx) (c : ℝ) (m' : QIdx) :
    coeff (single p m c) m' = if m' = m then c else 0 := by
  unfold coeff single
  rw [toLp_ofLp, lp.single_apply]
  split_ifs with h
  · subst h; simp [(idxWeight_pos p m').ne']
  · simp [h]

@[simp] theorem coeff_single_self (m : QIdx) (c : ℝ) : coeff (single p m c) m = c := by
  simp [coeff_single]

theorem norm_single (m : QIdx) (c : ℝ) : ‖single p m c‖ = |c| * idxWeight p m := by
  unfold single
  rw [← norm_toLp, toLp_ofLp, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_mul,
    abs_of_pos (idxWeight_pos p m)]

theorem single_add (m : QIdx) (c d : ℝ) : single p m (c + d) = single p m c + single p m d :=
  ext fun m' => by simp only [coeff_add, coeff_single]; split_ifs <;> simp

theorem single_smul (m : QIdx) (c d : ℝ) : single p m (c * d) = c • single p m d :=
  ext fun m' => by simp only [coeff_smul, coeff_single]; split_ifs <;> simp

theorem single_eq_smul (m : QIdx) (c : ℝ) : single p m c = c • single p m 1 := by
  rw [← single_smul, mul_one]

@[simp] theorem single_zero (m : QIdx) : single p m 0 = 0 :=
  ext fun m' => by simp [coeff_single]

/-- The finitely supported truncations converge to `f`. -/
theorem hasSum_single (f : XSpace p) : HasSum (fun m => single p m (coeff f m)) f := by
  have h := lp.hasSum_single (E := fun _ : QIdx => ℝ) (p := 1) ENNReal.one_ne_top (toLp f)
  have e : (fun m => single p m (coeff f m)) = fun m => lp.single 1 m (toLp f m) := by
    funext m
    rw [toLp_apply]
    rfl
  rw [e]
  exact h

/-- **Extensionality for continuous linear maps:** two continuous linear maps on `X_p` agreeing on
all unit monomials agree everywhere. -/
theorem clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T₁ T₂ : XSpace p →L[ℝ] E}
    (h : ∀ m, T₁ (single p m 1) = T₂ (single p m 1)) : T₁ = T₂ := by
  ext f
  have h₁ := (hasSum_single f).map T₁ T₁.continuous
  have h₂ := (hasSum_single f).map T₂ T₂.continuous
  have e : (⇑T₁ ∘ fun m => single p m (coeff f m)) = ⇑T₂ ∘ fun m => single p m (coeff f m) := by
    funext m
    simp only [Function.comp_apply]
    rw [single_eq_smul, map_smul, map_smul, h]
  rw [e] at h₁
  exact h₁.unique h₂

/-! ### Column operators -/

section ColOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem summable_coeff_smul (f : XSpace p) (col : QIdx → E) {C : ℝ}
    (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s) : Summable fun s => coeff f s • col s := by
  refine Summable.of_norm_bounded ((summable_coeff f).mul_left C) fun s => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |coeff f s| * ‖col s‖ ≤ |coeff f s| * (C * idxWeight p s) :=
        mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)
    _ = C * (|coeff f s| * idxWeight p s) := by ring

omit [CompleteSpace E] in
theorem norm_tsum_coeff_smul_le (f : XSpace p) (col : QIdx → E) {C : ℝ}
    (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s) : ‖∑' s, coeff f s • col s‖ ≤ C * ‖f‖ := by
  have hs : Summable fun s => C * (|coeff f s| * idxWeight p s) :=
    (summable_coeff f).mul_left C
  have hb : ∀ s, ‖coeff f s • col s‖ ≤ C * (|coeff f s| * idxWeight p s) := fun s => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |coeff f s| * ‖col s‖ ≤ |coeff f s| * (C * idxWeight p s) :=
          mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)
      _ = C * (|coeff f s| * idxWeight p s) := by ring
  calc ‖∑' s, coeff f s • col s‖ ≤ ∑' s, C * (|coeff f s| * idxWeight p s) :=
        tsum_of_norm_bounded hs.hasSum hb
    _ = C * ‖f‖ := by rw [tsum_mul_left, norm_eq_tsum]

/-- The bounded operator `f ↦ ∑ c_s(f) col_s` determined by the images `col s` of the unit
monomials, under a column bound `‖col s‖ ≤ C w_p(s)`. -/
noncomputable def colOp (p : ℕ) (col : QIdx → E) (C : ℝ)
    (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s) : XSpace p →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' s, coeff f s • col s
      map_add' := fun f g => by
        simp only [coeff_add, add_smul]
        exact (summable_coeff_smul f col hC).tsum_add (summable_coeff_smul g col hC)
      map_smul' := fun c f => by
        simp only [coeff_smul, RingHom.id_apply, ← smul_smul]
        exact (summable_coeff_smul f col hC).tsum_const_smul c }
    C (fun f => norm_tsum_coeff_smul_le f col hC)

theorem colOp_apply (col : QIdx → E) (C : ℝ) (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s)
    (f : XSpace p) : colOp p col C hC f = ∑' s, coeff f s • col s := rfl

theorem colOp_single (col : QIdx → E) (C : ℝ) (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s)
    (m : QIdx) (c : ℝ) : colOp p col C hC (single p m c) = c • col m := by
  rw [colOp_apply]
  rw [tsum_eq_single m (fun s hs => by simp [coeff_single, hs])]
  rw [coeff_single_self]

theorem norm_colOp_apply_le (col : QIdx → E) (C : ℝ) (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s)
    (f : XSpace p) : ‖colOp p col C hC f‖ ≤ C * ‖f‖ :=
  norm_tsum_coeff_smul_le f col hC

theorem hasSum_colOp (col : QIdx → E) (C : ℝ) (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s)
    (f : XSpace p) : HasSum (fun s => coeff f s • col s) (colOp p col C hC f) :=
  (summable_coeff_smul f col hC).hasSum

end ColOp

theorem coeff_colOp {q : ℕ} (col : QIdx → XSpace q) (C : ℝ)
    (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s) (f : XSpace p) (m : QIdx) :
    coeff (colOp p col C hC f) m = ∑' s, coeff f s * coeff (col s) m := by
  have h := (hasSum_colOp col C hC f).map (coeffL q m) (coeffL q m).continuous
  have e : (⇑(coeffL q m) ∘ fun s => coeff f s • col s) = fun s => coeff f s * coeff (col s) m := by
    funext s
    simp
  rw [e] at h
  exact h.tsum_eq.symm

/-! ### Multiplication -/

theorem norm_single_add_le (a t : QIdx) : ‖single p (a + t) 1‖ ≤ idxWeight p a * idxWeight p t := by
  rw [norm_single, abs_one, one_mul]
  exact idxWeight_add_le p a t

/-- Multiplication by the monomial `x^α s^j`, `a = (α, j)`. -/
noncomputable def shiftOp (p : ℕ) (a : QIdx) : XSpace p →L[ℝ] XSpace p :=
  colOp p (fun t => single p (a + t) 1) (idxWeight p a) (norm_single_add_le a)

theorem shiftOp_single (a b : QIdx) (c : ℝ) : shiftOp p a (single p b c) = single p (a + b) c := by
  rw [shiftOp, colOp_single, ← single_eq_smul]

theorem norm_shiftOp_le (a : QIdx) : ‖shiftOp p a‖ ≤ 1 * idxWeight p a := by
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (idxWeight_pos p a).le
    (norm_colOp_apply_le _ _ (norm_single_add_le a))

/-- The Cauchy product as a bounded bilinear map of norm at most one. -/
noncomputable def mulL (p : ℕ) : XSpace p →L[ℝ] XSpace p →L[ℝ] XSpace p :=
  colOp p (shiftOp p) 1 norm_shiftOp_le

theorem mulL_single (a : QIdx) (c : ℝ) : mulL p (single p a c) = c • shiftOp p a := by
  rw [mulL, colOp_single]

theorem mulL_single_single (a b : QIdx) (c d : ℝ) :
    mulL p (single p a c) (single p b d) = single p (a + b) (c * d) := by
  rw [mulL_single, smul_apply, shiftOp_single, ← single_smul]

theorem norm_mulL_apply_le (f g : XSpace p) : ‖mulL p f g‖ ≤ ‖f‖ * ‖g‖ := by
  calc ‖mulL p f g‖ ≤ ‖mulL p f‖ * ‖g‖ := (mulL p f).le_opNorm g
    _ ≤ (1 * ‖f‖) * ‖g‖ := mul_le_mul_of_nonneg_right
        (norm_colOp_apply_le _ _ norm_shiftOp_le f) (norm_nonneg _)
    _ = ‖f‖ * ‖g‖ := by ring

theorem mulL_comm (f g : XSpace p) : mulL p f g = mulL p g f := by
  have h : mulL p = (mulL p).flip := by
    refine clm_ext fun a => clm_ext fun b => ?_
    rw [ContinuousLinearMap.flip_apply, mulL_single_single, mulL_single_single, add_comm]
  conv_lhs => rw [h]
  rfl

theorem mulL_assoc (f g h : XSpace p) : mulL p (mulL p f g) h = mulL p f (mulL p g h) := by
  -- unit monomials in all three slots
  have h3 : ∀ a b c : QIdx, mulL p (mulL p (single p a 1) (single p b 1)) (single p c 1) =
      mulL p (single p a 1) (mulL p (single p b 1) (single p c 1)) := fun a b c => by
    simp only [mulL_single_single, add_assoc, mul_one]
  -- extend in the third slot
  have h2 : ∀ a b : QIdx, ∀ h, mulL p (mulL p (single p a 1) (single p b 1)) h =
      mulL p (single p a 1) (mulL p (single p b 1) h) := fun a b h => by
    have e : mulL p (mulL p (single p a 1) (single p b 1)) =
        (mulL p (single p a 1)).comp (mulL p (single p b 1)) :=
      clm_ext fun c => h3 a b c
    rw [e]; rfl
  -- extend in the second slot
  have h1 : ∀ a : QIdx, ∀ g h, mulL p (mulL p (single p a 1) g) h =
      mulL p (single p a 1) (mulL p g h) := fun a g h => by
    have e : ((mulL p).flip h).comp (mulL p (single p a 1)) =
        (mulL p (single p a 1)).comp ((mulL p).flip h) :=
      clm_ext fun b => h2 a b h
    exact congrArg (fun T : XSpace p →L[ℝ] XSpace p => T g) e
  -- extend in the first slot
  have e : ((mulL p).flip h).comp ((mulL p).flip g) = (mulL p).flip (mulL p g h) :=
    clm_ext fun a => h1 a g h
  exact congrArg (fun T : XSpace p →L[ℝ] XSpace p => T f) e

theorem mulL_one_left (f : XSpace p) : mulL p (single p 0 1) f = f := by
  have e : mulL p (single p 0 1) = ContinuousLinearMap.id ℝ (XSpace p) :=
    clm_ext fun b => by rw [mulL_single_single, zero_add, mul_one]; rfl
  rw [e]; rfl

noncomputable instance : One (XSpace p) := ⟨single p 0 1⟩

noncomputable instance : Mul (XSpace p) := ⟨fun f g => mulL p f g⟩

theorem mul_def (f g : XSpace p) : f * g = mulL p f g := rfl

theorem one_def : (1 : XSpace p) = single p 0 1 := rfl

theorem single_mul_single (a b : QIdx) (c d : ℝ) :
    single p a c * single p b d = single p (a + b) (c * d) :=
  mulL_single_single a b c d

noncomputable instance : CommRing (XSpace p) :=
  { (inferInstance : AddCommGroup (XSpace p)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mulL_assoc
    one_mul := mulL_one_left
    mul_one := fun f => by
      show mulL p f (single p 0 1) = f
      rw [mulL_comm]; exact mulL_one_left f
    left_distrib := fun f g h => map_add (mulL p f) g h
    right_distrib := fun f g h => by
      show mulL p (f + g) h = mulL p f h + mulL p g h
      rw [map_add, add_apply]
    zero_mul := fun f => by
      show mulL p 0 f = 0
      rw [map_zero, zero_apply]
    mul_zero := fun f => map_zero (mulL p f)
    mul_comm := mulL_comm }

noncomputable instance : Algebra ℝ (XSpace p) :=
  Algebra.ofModule
    (fun r f g => by
      show mulL p (r • f) g = r • mulL p f g
      rw [map_smul, smul_apply])
    (fun r f g => map_smul (mulL p f) r g)

/-- **Submultiplicativity with constant one.** -/
theorem norm_mul_le' (f g : XSpace p) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := norm_mulL_apply_le f g

noncomputable instance : NormedCommRing (XSpace p) :=
  { (inferInstance : NormedAddCommGroup (XSpace p)), (inferInstance : CommRing (XSpace p)) with
    norm_mul_le := norm_mul_le' }

noncomputable instance : NormedAlgebra ℝ (XSpace p) :=
  { (inferInstance : Algebra ℝ (XSpace p)) with
    norm_smul_le := fun r f => norm_smul_le r f }

theorem norm_one' : ‖(1 : XSpace p)‖ = 1 := by
  rw [one_def, norm_single, abs_one, one_mul, idxWeight_zero]

instance : NormOneClass (XSpace p) := ⟨norm_one'⟩

/-! ### Inclusions `X_q ⊆ X_p` -/

theorem norm_single_le_of_le {p q : ℕ} (hpq : p ≤ q) (s : QIdx) :
    ‖single p s 1‖ ≤ 1 * idxWeight q s := by
  rw [norm_single, abs_one, one_mul, one_mul]
  exact idxWeight_mono hpq s

/-- The continuous inclusion `X_q → X_p` for `p ≤ q`. -/
noncomputable def incl {p q : ℕ} (hpq : p ≤ q) : XSpace q →L[ℝ] XSpace p :=
  colOp q (fun s => single p s 1) 1 (norm_single_le_of_le hpq)

theorem coeff_incl {p q : ℕ} (hpq : p ≤ q) (f : XSpace q) (m : QIdx) :
    coeff (incl hpq f) m = coeff f m := by
  rw [incl, coeff_colOp, tsum_eq_single m (fun s hs => by simp [coeff_single, Ne.symm hs])]
  simp

theorem norm_incl_le {p q : ℕ} (hpq : p ≤ q) (f : XSpace q) : ‖incl hpq f‖ ≤ ‖f‖ := by
  have h := norm_colOp_apply_le (fun s => single p s 1) 1 (norm_single_le_of_le hpq) f
  rw [one_mul] at h
  exact h

/-! ### Multiplication by `s` and `s`-divisibility -/

/-- The element `s = |x|²`. -/
noncomputable def sElem (p : ℕ) : XSpace p := single p (0, 1) 1

/-- Multiplication by `s`: `(α, j) ↦ (α, j + 1)`. -/
noncomputable def mulS (p : ℕ) : XSpace p →L[ℝ] XSpace p := shiftOp p (0, 1)

theorem mulS_eq_mul (f : XSpace p) : mulS p f = sElem p * f := by
  rw [mul_def, sElem, mulL_single, one_smul]; rfl

theorem coeff_shiftOp (a : QIdx) (f : XSpace p) (m : QIdx) :
    coeff (shiftOp p a f) m = ∑' t, coeff f t * (if m = a + t then 1 else 0) := by
  rw [shiftOp, coeff_colOp]
  simp only [coeff_single]

theorem coeff_mulS_succ (f : XSpace p) (α : Fin 3 → ℕ) (j : ℕ) :
    coeff (mulS p f) (α, j + 1) = coeff f (α, j) := by
  rw [mulS, coeff_shiftOp, tsum_eq_single (α, j) (fun t ht => ?_)]
  · simp [add_comm]
  · have : ¬ ((α, j + 1) = ((0, 1) : QIdx) + t) := by
      intro h
      apply ht
      obtain ⟨t1, t2⟩ := t
      simp only [Prod.mk_add_mk, zero_add, Prod.mk.injEq] at h
      ext i
      · exact (congrFun h.1 i).symm
      · simp only; omega
    simp [this]

theorem coeff_mulS_zero (f : XSpace p) (α : Fin 3 → ℕ) : coeff (mulS p f) (α, 0) = 0 := by
  rw [mulS, coeff_shiftOp]
  refine (tsum_congr fun t => ?_).trans tsum_zero
  have : ¬ ((α, 0) = ((0, 1) : QIdx) + t) := by
    intro h
    have := congrArg Prod.snd h
    simp at this; omega
  simp [this]

theorem norm_mulS_le (f : XSpace p) : ‖mulS p f‖ ≤ idxWeight p (0, 1) * ‖f‖ :=
  norm_colOp_apply_le _ _ (norm_single_add_le (0, 1)) f

/-- `s`-divisibility: every monomial of the representation carries a factor `s`. -/
def IsSDivisible (f : XSpace p) : Prop := ∀ m : QIdx, m.2 = 0 → coeff f m = 0

/-- The closed subspace of `s`-divisible series. -/
noncomputable def sDivSubmodule (p : ℕ) : Submodule ℝ (XSpace p) where
  carrier := {f | IsSDivisible f}
  add_mem' := fun hf hg m hm => by simp [hf m hm, hg m hm]
  zero_mem' := fun m _ => coeff_zero m
  smul_mem' := fun c f hf m hm => by simp [hf m hm]

theorem isClosed_sDiv : IsClosed {f : XSpace p | IsSDivisible f} := by
  have : {f : XSpace p | IsSDivisible f} =
      ⋂ m : {m : QIdx // m.2 = 0}, (coeffL p m.1) ⁻¹' {0} := by
    ext f
    show IsSDivisible f ↔ _
    simp only [Set.mem_iInter, Set.mem_preimage, coeffL_apply, Set.mem_singleton_iff,
      IsSDivisible, Subtype.forall]
  rw [this]
  exact isClosed_iInter fun m => (isClosed_singleton.preimage (coeffL p m.1).continuous)

theorem isSDivisible_mulS (f : XSpace p) : IsSDivisible (mulS p f) := by
  intro m hm
  obtain ⟨α, j⟩ := m
  simp only at hm
  subst hm
  exact coeff_mulS_zero f α

/-- The `s`-divisible series form an ideal. -/
theorem isSDivisible_mul_left {f : XSpace p} (hf : IsSDivisible f) (g : XSpace p) :
    IsSDivisible (f * g) := by
  intro m hm
  rw [mul_def]
  have hsum := (hasSum_colOp (shiftOp p) 1 norm_shiftOp_le f)
  have hmap := hsum.map (coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g)
    (coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g).continuous
  have hz : (⇑(coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g) ∘
      fun s => coeff f s • shiftOp p s) = fun _ => (0 : ℝ) := by
    funext a
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply,
      map_smul, coeffL_apply, smul_eq_mul]
    by_cases ha : a.2 = 0
    · rw [hf a ha, zero_mul]
    · rw [coeff_shiftOp]
      refine mul_eq_zero_of_right _ ((tsum_congr fun t => ?_).trans tsum_zero)
      have : ¬ (m = a + t) := by
        intro e
        have := congrArg Prod.snd e
        simp only [Prod.snd_add] at this
        omega
      simp [this]
  rw [hz] at hmap
  have := hmap.unique hasSum_zero
  simpa [mulL] using this

theorem isSDivisible_mul_right (f : XSpace p) {g : XSpace p} (hg : IsSDivisible g) :
    IsSDivisible (f * g) := by
  rw [mul_comm]; exact isSDivisible_mul_left hg f

/-! ### Finite representations -/

/-- Finite formal representations `∑ c_m x^α s^j`. -/
abbrev FPoly := QIdx →₀ ℝ

/-- Embedding of finite representations into `X_p`. -/
noncomputable def toX (p : ℕ) : FPoly →ₗ[ℝ] XSpace p :=
  Finsupp.linearCombination ℝ (fun m => single p m 1)

theorem toX_single (m : QIdx) (c : ℝ) : toX p (Finsupp.single m c) = single p m c := by
  rw [toX, Finsupp.linearCombination_single, ← single_eq_smul]

theorem coeff_toX (g : FPoly) (m : QIdx) : coeff (toX p g) m = g m := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh => rw [map_add, coeff_add, hg, hh, Finsupp.add_apply]
  | single a c =>
    rw [toX_single, coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all

/-- Two linear maps out of `FPoly` agreeing on monomials agree. -/
theorem fpoly_lhom_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {φ ψ : FPoly →ₗ[ℝ] M}
    (h : ∀ m, φ (Finsupp.single m 1) = ψ (Finsupp.single m 1)) : φ = ψ :=
  Finsupp.lhom_ext fun m c => by
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h]

/-- A column operator applied to a finite representation. -/
theorem colOp_toX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (col : QIdx → E) (C : ℝ) (hC : ∀ s, ‖col s‖ ≤ C * idxWeight p s) (g : FPoly) :
    colOp p col C hC (toX p g) = Finsupp.linearCombination ℝ col g := by
  have h : (colOp p col C hC).toLinearMap ∘ₗ toX p = Finsupp.linearCombination ℝ col :=
    fpoly_lhom_ext fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        toX_single, colOp_single, one_smul, Finsupp.linearCombination_single]
  exact congrArg (fun φ : FPoly →ₗ[ℝ] E => φ g) h

/-! ### Index arithmetic -/

/-- The unit multi-index `e_a`. -/
def ue (a : Fin 3) : Fin 3 → ℕ := Pi.single a 1

/-- The degree `|α|` of `x^α`. -/
def xdeg (α : Fin 3 → ℕ) : ℕ := α 0 + α 1 + α 2

theorem qDeg_mk (α : Fin 3 → ℕ) (j : ℕ) : qDeg (α, j) = xdeg α + 2 * j := rfl

theorem le_xdeg (α : Fin 3 → ℕ) (a : Fin 3) : α a ≤ xdeg α := by
  fin_cases a <;> simp [xdeg] <;> omega

theorem sub_ue_apply_self (α : Fin 3 → ℕ) (a : Fin 3) : (α - ue a) a = α a - 1 := by
  simp [ue]

theorem add_ue_apply_self (α : Fin 3 → ℕ) (a : Fin 3) : (α + ue a) a = α a + 1 := by
  simp [ue]

theorem sub_ue_add_ue (α : Fin 3 → ℕ) (a : Fin 3) (h : 1 ≤ α a) : α - ue a + ue a = α := by
  funext b
  by_cases hb : b = a
  · subst hb; simp [ue]; omega
  · simp [ue, hb]

theorem add_ue_sub_ue (α : Fin 3 → ℕ) (a : Fin 3) : α + ue a - ue a = α := by
  funext b
  simp

theorem xdeg_sub_ue (α : Fin 3 → ℕ) (a : Fin 3) (h : 1 ≤ α a) :
    xdeg (α - ue a) + 1 = xdeg α := by
  fin_cases a <;> simp [xdeg, ue] at h ⊢ <;> omega

theorem xdeg_add_ue (α : Fin 3 → ℕ) (a : Fin 3) : xdeg (α + ue a) = xdeg α + 1 := by
  fin_cases a <;> simp [xdeg, ue] <;> omega

theorem sum_apply_eq_xdeg (α : Fin 3 → ℕ) : ∑ a : Fin 3, (α a : ℝ) = xdeg α := by
  simp [xdeg, Fin.sum_univ_three]

/-! ### Cartesian derivatives -/

/-- `∂_a (x^α s^j) = α_a x^(α - e_a) s^j + 2 j x^(α + e_a) s^(j - 1)`. -/
noncomputable def dcol (a : Fin 3) (m : QIdx) : FPoly :=
  Finsupp.single (m.1 - ue a, m.2) (m.1 a : ℝ) + Finsupp.single (m.1 + ue a, m.2 - 1) (2 * m.2 : ℝ)

theorem norm_dcol_le (a : Fin 3) (m : QIdx) :
    ‖toX p (dcol a m)‖ ≤ 3 * idxWeight (p + 1) m := by
  obtain ⟨α, j⟩ := m
  rw [dcol, map_add, toX_single, toX_single]
  refine (norm_add_le _ _).trans ?_
  rw [norm_single, norm_single, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  have h1 : (α a : ℝ) * idxWeight p (α - ue a, j) ≤ idxWeight (p + 1) (α, j) := by
    rcases Nat.eq_zero_or_pos (α a) with h | h
    · rw [h, Nat.cast_zero, zero_mul]; exact (idxWeight_pos _ _).le
    · have hd : qDeg (α - ue a, j) = qDeg (α, j) - 1 := by
        rw [qDeg_mk, qDeg_mk]; have := xdeg_sub_ue α a h; omega
      unfold idxWeight
      rw [hd]
      have := deriv_monomial_cost (p := p + 1) (n := qDeg (α, j)) (j := j) (α_a := α a)
        (by omega) (by rw [qDeg_mk]; have := le_xdeg α a; omega) (two_snd_le_qDeg (α, j))
        (by rw [qDeg_mk]; have := le_xdeg α a; omega)
      simpa using this
  have h2 : (2 * (j : ℝ)) * idxWeight p (α + ue a, j - 1) ≤ 2 * idxWeight (p + 1) (α, j) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (by norm_num) (idxWeight_pos _ _).le
    · have hd : qDeg (α + ue a, j - 1) = qDeg (α, j) - 1 := by
        rw [qDeg_mk, qDeg_mk, xdeg_add_ue]; omega
      unfold idxWeight
      rw [hd]
      have := deriv_radial_cost (p := p + 1) (n := qDeg (α, j)) (j := j) (by omega) h
        (two_snd_le_qDeg (α, j))
      simpa using this
  linarith

/-- The Cartesian derivative `∂_a : X_{p+1} → X_p`. -/
noncomputable def pderivX (p : ℕ) (a : Fin 3) : XSpace (p + 1) →L[ℝ] XSpace p :=
  colOp (p + 1) (fun m => toX p (dcol a m)) 3 (norm_dcol_le a)

/-- **Derivative bound** `‖∂_a f‖_{X_p} ≤ 3 ‖f‖_{X_{p+1}}`. -/
theorem norm_pderivX_apply_le (a : Fin 3) (f : XSpace (p + 1)) : ‖pderivX p a f‖ ≤ 3 * ‖f‖ :=
  norm_colOp_apply_le _ _ _ f

theorem norm_pderivX_le (a : Fin 3) : ‖pderivX p a‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_pderivX_apply_le a)

theorem pderivX_single (a : Fin 3) (m : QIdx) (c : ℝ) :
    pderivX p a (single (p + 1) m c) = c • toX p (dcol a m) := by
  rw [pderivX, colOp_single]

/-- The formal derivative on finite representations. -/
noncomputable def dF (a : Fin 3) : FPoly →ₗ[ℝ] FPoly := Finsupp.linearCombination ℝ (dcol a)

theorem dF_single (a : Fin 3) (m : QIdx) (c : ℝ) : dF a (Finsupp.single m c) = c • dcol a m := by
  rw [dF, Finsupp.linearCombination_single]

theorem pderivX_toX (a : Fin 3) (g : FPoly) : pderivX p a (toX (p + 1) g) = toX p (dF a g) := by
  rw [pderivX, colOp_toX]
  have h : Finsupp.linearCombination ℝ (fun m => toX p (dcol a m)) = toX p ∘ₗ dF a :=
    fpoly_lhom_ext fun m => by
      simp [Finsupp.linearCombination_single, dF_single]
  exact congrArg (fun φ : FPoly →ₗ[ℝ] XSpace p => φ g) h

/-- The flat Laplacian `Δ = ∑ₐ ∂ₐ∂ₐ : X₂ → X₀` on representations. -/
noncomputable def lapX : XSpace 2 →L[ℝ] XSpace 0 := ∑ a : Fin 3, (pderivX 0 a).comp (pderivX 1 a)

/-- The formal Laplacian on finite representations. -/
noncomputable def lapF : FPoly →ₗ[ℝ] FPoly := ∑ a : Fin 3, dF a ∘ₗ dF a

theorem lapX_apply (f : XSpace 2) : lapX f = ∑ a : Fin 3, pderivX 0 a (pderivX 1 a f) := by
  simp [lapX]

theorem lapF_apply (g : FPoly) : lapF g = ∑ a : Fin 3, dF a (dF a g) := by
  simp [lapF]

theorem lapX_toX (g : FPoly) : lapX (toX 2 g) = toX 0 (lapF g) := by
  rw [lapX_apply, lapF_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (toX 2 g : XSpace 2) = toX (1 + 1) g from rfl, pderivX_toX, pderivX_toX]

theorem norm_lapX_le : ‖lapX‖ ≤ 27 := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a : Fin 3, ‖(pderivX 0 a).comp (pderivX 1 a)‖ ≤ 9 := fun a =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [norm_pderivX_le (p := 0) a, norm_pderivX_le (p := 1) a,
        norm_nonneg (pderivX 0 a), norm_nonneg (pderivX 1 a)])
  calc ∑ a : Fin 3, ‖(pderivX 0 a).comp (pderivX 1 a)‖ ≤ ∑ _a : Fin 3, (9 : ℝ) :=
        Finset.sum_le_sum fun a _ => this a
    _ = 27 := by norm_num

/-! ### Radial Euler resolvents -/

theorem norm_eulerPlus_col_le (c : ℝ) (hc : 0 < c) (m : QIdx) :
    ‖single p m ((qDeg m + c)⁻¹)‖ ≤ 1 / c * idxWeight p m := by
  rw [norm_single, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (idxWeight_pos p m).le
  rw [one_div]
  exact inv_anti₀ hc (by linarith [(Nat.cast_nonneg (qDeg m) : (0 : ℝ) ≤ _)])

/-- The radial average `(E + c)⁻¹`, dividing degree `n` by `n + c`. -/
noncomputable def eulerPlusInv (p : ℕ) (c : ℝ) (hc : 0 < c) : XSpace p →L[ℝ] XSpace p :=
  colOp p (fun m => single p m ((qDeg m + c)⁻¹)) (1 / c) (norm_eulerPlus_col_le c hc)

theorem coeff_eulerPlusInv (c : ℝ) (hc : 0 < c) (f : XSpace p) (m : QIdx) :
    coeff (eulerPlusInv p c hc f) m = coeff f m / (qDeg m + c) := by
  rw [eulerPlusInv, coeff_colOp, tsum_eq_single m (fun s hs => by simp [coeff_single, Ne.symm hs])]
  simp [div_eq_mul_inv]

/-- `(E + c) u = f`, coefficientwise. -/
theorem eulerPlusInv_solves (c : ℝ) (hc : 0 < c) (f : XSpace p) (m : QIdx) :
    (qDeg m + c) * coeff (eulerPlusInv p c hc f) m = coeff f m := by
  rw [coeff_eulerPlusInv]
  have : (0 : ℝ) < qDeg m + c := by positivity
  field_simp

theorem norm_eulerPlusInv_apply_le (c : ℝ) (hc : 0 < c) (f : XSpace p) :
    ‖eulerPlusInv p c hc f‖ ≤ 1 / c * ‖f‖ :=
  norm_colOp_apply_le _ _ _ f

/-- On series vanishing in degree zero, `(E + c)⁻¹` has norm at most `1 / (1 + c) ≤ 1`. -/
theorem norm_eulerPlusInv_apply_le_of_deg (c : ℝ) (hc : 0 < c) (f : XSpace p)
    (hf : ∀ m, qDeg m = 0 → coeff f m = 0) :
    ‖eulerPlusInv p c hc f‖ ≤ 1 / (1 + c) * ‖f‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_) ?_ ((summable_coeff f).mul_left _)
  · rw [coeff_eulerPlusInv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < qDeg m + c)]
    rcases Nat.eq_zero_or_pos (qDeg m) with h | h
    · rw [hf m h]; simp
    · have h1 : (1 : ℝ) + c ≤ qDeg m + c := by
        have : (1 : ℝ) ≤ qDeg m := by exact_mod_cast h
        linarith
      have hw := idxWeight_pos p m
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc |coeff f m| * idxWeight p m = 1 / (1 + c) * (|coeff f m| * idxWeight p m) * (1 + c) := by
            field_simp
        _ ≤ 1 / (1 + c) * (|coeff f m| * idxWeight p m) * (qDeg m + c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (idxWeight_pos p m).le)
      (fun m => ?_) (summable_coeff f)
    rw [coeff_eulerPlusInv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < qDeg m + c)]
    have hw := idxWeight_pos p m
    have h1 : (1 : ℝ) ≤ qDeg m + c ∨ qDeg m = 0 := by
      rcases Nat.eq_zero_or_pos (qDeg m) with h | h
      · exact Or.inr h
      · left; have : (1 : ℝ) ≤ qDeg m := by exact_mod_cast h
        linarith
    rcases h1 with h1 | h1
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) h1
    · rw [hf m h1]; simp

theorem isSDivisible_eulerPlusInv (c : ℝ) (hc : 0 < c) {f : XSpace p} (hf : IsSDivisible f) :
    IsSDivisible (eulerPlusInv p c hc f) := fun m hm => by
  rw [coeff_eulerPlusInv, hf m hm, zero_div]

theorem norm_eulerMinus_col_le (m : QIdx) :
    ‖(if 2 ≤ qDeg m then single 1 m (((qDeg m : ℝ) - 1)⁻¹) else 0)‖ ≤ 3 * idxWeight 0 m := by
  split_ifs with h
  · have hn : (2 : ℝ) ≤ qDeg m := by exact_mod_cast h
    rw [norm_single, abs_of_pos (by rw [inv_pos]; linarith)]
    have := euler_minus_one_inv_bound h (snd_le_qDeg m)
    unfold idxWeight
    rw [inv_mul_eq_div]
    exact this
  · rw [norm_zero]; exact mul_nonneg (by norm_num) (idxWeight_pos 0 m).le

/-- The radial inverse `(E - 1)⁻¹ : X₀ → X₁` on degrees `≥ 2`, projecting away degrees `0, 1`. -/
noncomputable def eulerMinusOneInv : XSpace 0 →L[ℝ] XSpace 1 :=
  colOp 0 (fun m => if 2 ≤ qDeg m then single 1 m (((qDeg m : ℝ) - 1)⁻¹) else 0) 3
    norm_eulerMinus_col_le

theorem coeff_eulerMinusOneInv (f : XSpace 0) (m : QIdx) :
    coeff (eulerMinusOneInv f) m =
      if 2 ≤ qDeg m then coeff f m / ((qDeg m : ℝ) - 1) else 0 := by
  rw [eulerMinusOneInv, coeff_colOp,
    tsum_eq_single m (fun s hs => by split_ifs <;> simp [coeff_single, Ne.symm hs])]
  split_ifs <;> simp [div_eq_mul_inv]

/-- **`(E - 1)⁻¹` bound**: `‖(E - 1)⁻¹ f‖_{X₁} ≤ 3 ‖f‖_{X₀}`. -/
theorem norm_eulerMinusOneInv_apply_le (f : XSpace 0) : ‖eulerMinusOneInv f‖ ≤ 3 * ‖f‖ :=
  norm_colOp_apply_le _ _ _ f

/-- `(E - 1) u = f` whenever `f` vanishes in degrees `0` and `1`. -/
theorem eulerMinusOneInv_solves (f : XSpace 0) (hf : ∀ m, qDeg m < 2 → coeff f m = 0)
    (m : QIdx) : ((qDeg m : ℝ) - 1) * coeff (eulerMinusOneInv f) m = coeff f m := by
  rw [coeff_eulerMinusOneInv]
  split_ifs with h
  · have hn : (2 : ℝ) ≤ qDeg m := by exact_mod_cast h
    have : (qDeg m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · rw [hf m (by omega), mul_zero]

theorem isSDivisible_eulerMinusOneInv {f : XSpace 0} (hf : IsSDivisible f) :
    IsSDivisible (eulerMinusOneInv f) := fun m hm => by
  rw [coeff_eulerMinusOneInv, hf m hm]; simp

/-! ### Scalar cost lemmas -/

theorem liftRatio_le_three_quarters {ℓ j : ℕ} (hj : 1 ≤ j) : liftRatio ℓ j ≤ 3 / 4 := by
  by_cases hn : 4 ≤ ℓ + 2 * j
  · exact (liftRatio_ge4 hj hn).trans (by norm_num)
  · have : (ℓ = 0 ∧ j = 1) ∨ (ℓ = 1 ∧ j = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [liftRatio_n2]
    · rw [liftRatio_n3]; norm_num

/-- One monomial derivative step: `α_a w_p(α - e_a, j) ≤ w_{p+1}(α, j)`. -/
theorem monomial_cost (p : ℕ) (α : Fin 3 → ℕ) (a : Fin 3) (j : ℕ) (h : 1 ≤ α a) :
    (α a : ℝ) * idxWeight p (α - ue a, j) ≤ idxWeight (p + 1) (α, j) := by
  have hd : qDeg (α - ue a, j) = qDeg (α, j) - 1 := by
    rw [qDeg_mk, qDeg_mk]; have := xdeg_sub_ue α a h; omega
  unfold idxWeight
  rw [hd]
  have := deriv_monomial_cost (p := p + 1) (n := qDeg (α, j)) (j := j) (α_a := α a)
    (by omega) (by rw [qDeg_mk]; have := le_xdeg α a; omega) (two_snd_le_qDeg (α, j))
    (by rw [qDeg_mk]; have := le_xdeg α a; omega)
  simpa using this

theorem xdeg_sub_two (α : Fin 3 → ℕ) (a : Fin 3) (h : 2 ≤ α a) :
    xdeg (α - ue a - ue a) + 2 = xdeg α := by
  have h1 := xdeg_sub_ue α a (by omega)
  have h2 := xdeg_sub_ue (α - ue a) a (by rw [sub_ue_apply_self]; omega)
  omega

/-- Two monomial derivative steps: `α_a(α_a - 1) w₀(α - 2e_a, j) ≤ w₂(α, j)`. -/
theorem monomial_cost_two (α : Fin 3 → ℕ) (a : Fin 3) (j : ℕ) (h : 2 ≤ α a) :
    (α a : ℝ) * ((α a : ℝ) - 1) * idxWeight 0 (α - ue a - ue a, j) ≤ idxWeight 2 (α, j) := by
  have h1 := monomial_cost 0 (α - ue a) a j (by rw [sub_ue_apply_self]; omega)
  have h2 := monomial_cost 1 α a j (by omega)
  rw [sub_ue_apply_self] at h1
  have e : (((α a - 1 : ℕ)) : ℝ) = (α a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [e] at h1
  have ha : (0 : ℝ) ≤ α a := Nat.cast_nonneg _
  calc (α a : ℝ) * ((α a : ℝ) - 1) * idxWeight 0 (α - ue a - ue a, j)
      = (α a : ℝ) * (((α a : ℝ) - 1) * idxWeight 0 (α - ue a - ue a, j)) := by ring
    _ ≤ (α a : ℝ) * idxWeight 1 (α - ue a, j) := mul_le_mul_of_nonneg_left h1 ha
    _ ≤ idxWeight 2 (α, j) := h2

/-- The radial lift step costs at least `1/6`: `2j(2ℓ+2j+1) w₀(α, j-1) ≤ 6 w₂(α, j)`. -/
theorem radial_lift_cost (α : Fin 3 → ℕ) (j : ℕ) (hj : 1 ≤ j) :
    2 * (j : ℝ) * (2 * (xdeg α : ℝ) + 2 * (j : ℝ) + 1) * idxWeight 0 (α, j - 1) ≤
      6 * idxWeight 2 (α, j) := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  set ℓ := xdeg α with hℓ
  have hid := choose_two_step (N := ℓ + 2 * J) (J := J) (by omega)
  have hC0 : (0 : ℝ) < ((ℓ + 2 * J).choose J : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ ℓ + 2 * J)
  have hC2 : (0 : ℝ) < ((ℓ + 2 * J + 2).choose (J + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : J + 1 ≤ ℓ + 2 * J + 2)
  have e0 : idxWeight 0 (α, J + 1 - 1) = 1 / ((ℓ + 2 * J).choose J : ℝ) := by
    simp [idxWeight, qWeight, qDeg_mk, ← hℓ]
  have e2 : idxWeight 2 (α, J + 1) =
      ((ℓ + 2 * J + 2 : ℕ) + 1 : ℝ) ^ 2 / ((ℓ + 2 * J + 2).choose (J + 1) : ℝ) := by
    simp only [idxWeight, qWeight, qDeg_mk, ← hℓ]
    congr 2
  rw [e0, e2]
  push_cast at hid ⊢
  rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ hC0 hC2]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have ht : (0 : ℝ) < (ℓ : ℝ) + J + 1 := by positivity
  refine le_of_mul_le_mul_right ?_ ht
  have key : 2 * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) *
      (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1)) ≤
        6 * ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ : ℝ) + J + 1) := by
    nlinarith [mul_nonneg hl0 hJ0, mul_nonneg (mul_nonneg hl0 hJ0) hJ0,
      mul_nonneg (mul_nonneg hl0 hl0) hJ0, mul_nonneg (mul_nonneg hJ0 hJ0) hJ0,
      mul_nonneg (mul_nonneg hl0 hl0) hl0]
  calc 2 * ((J : ℝ) + 1) * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) *
        ((ℓ + 2 * J + 2).choose (J + 1) : ℝ) * ((ℓ : ℝ) + J + 1)
      = 2 * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) *
          (((ℓ + 2 * J + 2).choose (J + 1) : ℝ) * ((J : ℝ) + 1) * ((ℓ : ℝ) + 2 * J + 1 - J)) := by
        ring
    _ = 2 * (2 * (ℓ : ℝ) + 2 * ((J : ℝ) + 1) + 1) *
          (((ℓ : ℝ) + 2 * J + 2) * ((ℓ : ℝ) + 2 * J + 1) * ((ℓ + 2 * J).choose J : ℝ)) := by
        rw [hid]
    _ ≤ 6 * ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ : ℝ) + J + 1) * ((ℓ + 2 * J).choose J : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right key hC0.le]
    _ = 6 * ((ℓ : ℝ) + 2 * J + 2 + 1) ^ 2 * ((ℓ + 2 * J).choose J : ℝ) * ((ℓ : ℝ) + J + 1) := by
        ring

/-! ### The paper's radial Laplacian and the `s`-divisible right inverse -/

/-- The reduced Laplacian column of eq. (3.1):
`Δ(x^α s^j) = s^j Δx^α + 2j(2|α| + 2j + 1) x^α s^(j-1)`, valid modulo `s = |x|²`. -/
noncomputable def lapRedCol (m : QIdx) : FPoly :=
  (∑ a : Fin 3, Finsupp.single (m.1 - ue a - ue a, m.2) ((m.1 a : ℝ) * ((m.1 a : ℝ) - 1))) +
    Finsupp.single (m.1, m.2 - 1) (2 * (m.2 : ℝ) * (2 * (xdeg m.1 : ℝ) + 2 * (m.2 : ℝ) + 1))

/-- The reduced Laplacian on finite representations. -/
noncomputable def lapRedF : FPoly →ₗ[ℝ] FPoly := Finsupp.linearCombination ℝ lapRedCol

theorem lapRedF_single (m : QIdx) : lapRedF (Finsupp.single m 1) = lapRedCol m := by
  rw [lapRedF, Finsupp.linearCombination_single, one_smul]

theorem coeff_d_eq_zero (α : Fin 3 → ℕ) (a : Fin 3) (h : ¬ 2 ≤ α a) :
    (α a : ℝ) * ((α a : ℝ) - 1) = 0 := by
  have : α a = 0 ∨ α a = 1 := by omega
  rcases this with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

theorem coeff_d_nonneg (α : Fin 3 → ℕ) (a : Fin 3) : 0 ≤ (α a : ℝ) * ((α a : ℝ) - 1) := by
  by_cases h : 2 ≤ α a
  · have : (2 : ℝ) ≤ α a := by exact_mod_cast h
    nlinarith
  · rw [coeff_d_eq_zero α a h]

theorem norm_lapRedCol_le (m : QIdx) : ‖toX 0 (lapRedCol m)‖ ≤ 9 * idxWeight 2 m := by
  obtain ⟨α, j⟩ := m
  rw [lapRedCol, map_add, map_sum]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ a : Fin 3, toX 0 (Finsupp.single (α - ue a - ue a, j)
      ((α a : ℝ) * ((α a : ℝ) - 1)))‖ ≤ 3 * idxWeight 2 (α, j) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ a : Fin 3, ‖toX 0 (Finsupp.single (α - ue a - ue a, j)
        ((α a : ℝ) * ((α a : ℝ) - 1)))‖ ≤ idxWeight 2 (α, j) := fun a => by
      rw [toX_single, norm_single, abs_of_nonneg (coeff_d_nonneg α a)]
      by_cases h : 2 ≤ α a
      · exact monomial_cost_two α a j h
      · rw [coeff_d_eq_zero α a h, zero_mul]; exact (idxWeight_pos _ _).le
    calc ∑ a : Fin 3, ‖toX 0 (Finsupp.single (α - ue a - ue a, j)
          ((α a : ℝ) * ((α a : ℝ) - 1)))‖ ≤ ∑ _a : Fin 3, idxWeight 2 (α, j) :=
          Finset.sum_le_sum fun a _ => this a
      _ = 3 * idxWeight 2 (α, j) := by simp
  have h2 : ‖toX 0 (Finsupp.single (α, j - 1)
      (2 * (j : ℝ) * (2 * (xdeg α : ℝ) + 2 * (j : ℝ) + 1)))‖ ≤ 6 * idxWeight 2 (α, j) := by
    rw [toX_single, norm_single, abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (by norm_num) (idxWeight_pos _ _).le
    · exact radial_lift_cost α j h
  simp only at h1 h2 ⊢
  linarith

/-- The reduced (paper) Laplacian `X₂ → X₀`, agreeing with `lapX` after evaluation. -/
noncomputable def lapRed : XSpace 2 →L[ℝ] XSpace 0 :=
  colOp 2 (fun m => toX 0 (lapRedCol m)) 9 norm_lapRedCol_le

theorem lapRed_toX (g : FPoly) : lapRed (toX 2 g) = toX 0 (lapRedF g) := by
  rw [lapRed, colOp_toX]
  have h : Finsupp.linearCombination ℝ (fun m => toX 0 (lapRedCol m)) = toX 0 ∘ₗ lapRedF :=
    fpoly_lhom_ext fun m => by
      simp [Finsupp.linearCombination_single, lapRedF_single]
  exact congrArg (fun φ : FPoly →ₗ[ℝ] XSpace 0 => φ g) h

/-- Denominator `2j(2|α| + 2j + 1)` of the radial lift from `(α, k)` to `(α, k + 1)`. -/
noncomputable def liftDen (m : QIdx) : ℝ :=
  2 * ((m.2 : ℝ) + 1) * (2 * (xdeg m.1 : ℝ) + 2 * ((m.2 : ℝ) + 1) + 1)

theorem liftDen_pos (m : QIdx) : 0 < liftDen m := by unfold liftDen; positivity

/-- The terminating Neumann series of Lemma 5 (with fuel `N ≥ |α|`). -/
noncomputable def liftAux : ℕ → QIdx → FPoly
  | 0, m => (liftDen m)⁻¹ • Finsupp.single (m.1, m.2 + 1) 1
  | N + 1, m => (liftDen m)⁻¹ • (Finsupp.single (m.1, m.2 + 1) 1 -
      ∑ a : Fin 3, ((m.1 a : ℝ) * ((m.1 a : ℝ) - 1)) • liftAux N (m.1 - ue a - ue a, m.2 + 1))

/-- The lift of the monomial `x^α s^k`: an explicit finite combination of monomials
`x^β s^(k + 1 + i)`. -/
noncomputable def liftPoly (m : QIdx) : FPoly := liftAux (xdeg m.1) m

theorem lapRedCol_succ (α : Fin 3 → ℕ) (k : ℕ) :
    lapRedCol (α, k + 1) =
      (∑ a : Fin 3, Finsupp.single (α - ue a - ue a, k + 1) ((α a : ℝ) * ((α a : ℝ) - 1))) +
        Finsupp.single (α, k) (liftDen (α, k)) := by
  simp only [lapRedCol, liftDen, Nat.add_sub_cancel]
  push_cast
  ring_nf

theorem lapRedF_liftAux : ∀ (N : ℕ) (m : QIdx), xdeg m.1 ≤ N →
    lapRedF (liftAux N m) = Finsupp.single m 1
  | 0, ⟨α, k⟩, h => by
    have hα : ∀ a, (α a : ℝ) * ((α a : ℝ) - 1) = 0 := fun a =>
      coeff_d_eq_zero α a (by have := le_xdeg α a; simp only at h; omega)
    show lapRedF ((liftDen (α, k))⁻¹ • Finsupp.single (α, k + 1) 1) = _
    rw [map_smul, lapRedF_single, lapRedCol_succ]
    simp only [hα, Finsupp.single_zero, Finset.sum_const_zero, zero_add, Finsupp.smul_single,
      smul_eq_mul]
    rw [inv_mul_cancel₀ (liftDen_pos _).ne']
  | N + 1, ⟨α, k⟩, h => by
    simp only at h
    have hsum : ∑ a : Fin 3, ((α a : ℝ) * ((α a : ℝ) - 1)) •
        lapRedF (liftAux N (α - ue a - ue a, k + 1)) =
        ∑ a : Fin 3, Finsupp.single (α - ue a - ue a, k + 1) ((α a : ℝ) * ((α a : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 2 ≤ α a
      · rw [lapRedF_liftAux N _ (by have := xdeg_sub_two α a ha; simp only; omega),
          Finsupp.smul_single, smul_eq_mul, mul_one]
      · rw [coeff_d_eq_zero α a ha, zero_smul, Finsupp.single_zero]
    simp only [liftAux, map_smul, map_sub, map_sum, lapRedF_single]
    rw [hsum, lapRedCol_succ, add_sub_cancel_left, Finsupp.smul_single, smul_eq_mul,
      inv_mul_cancel₀ (liftDen_pos _).ne']

/-- The lift inverts the reduced Laplacian: `Δ (liftPoly m) = x^α s^k` by eq. (3.1). -/
theorem lapRedF_liftPoly (m : QIdx) : lapRedF (liftPoly m) = Finsupp.single m 1 :=
  lapRedF_liftAux _ m le_rfl

theorem liftAux_apply_of_snd_eq_zero : ∀ (N : ℕ) (m t : QIdx), t.2 = 0 → liftAux N m t = 0
  | 0, m, t, ht => by
    have hne : ¬ ((m.1, m.2 + 1) = t) := by intro e; rw [← e] at ht; simp at ht
    simp [liftAux, hne]
  | N + 1, m, t, ht => by
    have hne : ¬ ((m.1, m.2 + 1) = t) := by intro e; rw [← e] at ht; simp at ht
    simp [liftAux, hne, liftAux_apply_of_snd_eq_zero N _ t ht]

theorem lift_first_term (α : Fin 3 → ℕ) (k : ℕ) :
    (liftDen (α, k))⁻¹ * idxWeight 2 (α, k + 1) = liftRatio (xdeg α) (k + 1) * idxWeight 0 (α, k) := by
  have hw := idxWeight_pos 0 (α, k)
  have e1 : xdeg α + 2 * (k + 1) - 2 = qDeg (α, k) := by rw [qDeg_mk]; omega
  have e0 : qWeight 0 (qDeg (α, k)) k = idxWeight 0 (α, k) := rfl
  have e2 : idxWeight 2 (α, k + 1) = qWeight 2 (xdeg α + 2 * (k + 1)) (k + 1) := rfl
  rw [liftRatio, e1, Nat.add_sub_cancel, e0, e2, div_mul_cancel₀ _ hw.ne', liftDen]
  push_cast
  ring

theorem defect_cost (α : Fin 3 → ℕ) (k : ℕ) (hℓ : 2 ≤ xdeg α) :
    (liftDen (α, k))⁻¹ * ((xdeg α : ℝ) * ((xdeg α : ℝ) - 1)) * qWeight 0 (qDeg (α, k)) (k + 1) <
      1 / 4 * idxWeight 0 (α, k) := by
  have h := defect_ratio_lt_quarter (ℓ := xdeg α) (j := k + 1) hℓ (by omega)
  have e1 : xdeg α + 2 * (k + 1) - 2 = qDeg (α, k) := by rw [qDeg_mk]; omega
  rw [e1, Nat.add_sub_cancel] at h
  have hw : 0 < qWeight 0 (qDeg (α, k)) k := idxWeight_pos 0 (α, k)
  have key := mul_lt_mul_of_pos_right h hw
  rw [mul_assoc, div_mul_cancel₀ _ hw.ne'] at key
  have e : (liftDen (α, k))⁻¹ * ((xdeg α : ℝ) * ((xdeg α : ℝ) - 1)) =
      (xdeg α : ℝ) * ((xdeg α : ℝ) - 1) /
        (2 * ((k + 1 : ℕ) : ℝ) * (2 * (xdeg α : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 1)) := by
    rw [liftDen]; push_cast; ring
  rw [e]
  exact key

/-- **The Neumann lift costs at most `3/4`** of its input in `X₀ → X₂`. -/
theorem norm_toX_liftAux_le : ∀ (N : ℕ) (m : QIdx), xdeg m.1 ≤ N →
    ‖toX 2 (liftAux N m)‖ ≤ 3 / 4 * idxWeight 0 m
  | 0, ⟨α, k⟩, _ => by
    show ‖toX 2 ((liftDen (α, k))⁻¹ • Finsupp.single (α, k + 1) 1)‖ ≤ _
    rw [map_smul, toX_single, norm_smul, norm_single, abs_one, one_mul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (liftDen_pos _), lift_first_term]
    exact mul_le_mul_of_nonneg_right (liftRatio_le_three_quarters (by omega))
      (idxWeight_pos _ _).le
  | N + 1, ⟨α, k⟩, h => by
    simp only at h
    have hc := liftDen_pos (α, k)
    have hw := idxWeight_pos 0 (α, k)
    have hunfold : liftAux (N + 1) (α, k) = (liftDen (α, k))⁻¹ • (Finsupp.single (α, k + 1) 1 -
        ∑ a : Fin 3, ((α a : ℝ) * ((α a : ℝ) - 1)) • liftAux N (α - ue a - ue a, k + 1)) := rfl
    rw [hunfold]
    by_cases hl : 2 ≤ xdeg α
    · set ℓ := xdeg α with hℓ
      set qW := qWeight 0 (qDeg (α, k)) (k + 1) with hqW
      have hqW0 : 0 ≤ qW := (qWeight_pos (by rw [qDeg_mk]; omega)).le
      have hterm : ∀ a : Fin 3, ‖((α a : ℝ) * ((α a : ℝ) - 1)) •
          toX 2 (liftAux N (α - ue a - ue a, k + 1))‖ ≤
            (α a : ℝ) * ((α a : ℝ) - 1) * (3 / 4 * qW) := fun a => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (coeff_d_nonneg α a)]
        by_cases ha : 2 ≤ α a
        · refine mul_le_mul_of_nonneg_left ?_ (coeff_d_nonneg α a)
          have hx := xdeg_sub_two α a ha
          have hb := norm_toX_liftAux_le N (α - ue a - ue a, k + 1) (by simp only; omega)
          have hd : qDeg (α - ue a - ue a, k + 1) = qDeg (α, k) := by
            rw [qDeg_mk, qDeg_mk]; omega
          unfold idxWeight at hb
          rw [hd] at hb
          exact hb
        · rw [coeff_d_eq_zero α a ha, zero_mul, zero_mul]
      have hsumd : ∑ a : Fin 3, (α a : ℝ) * ((α a : ℝ) - 1) ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        rw [Fin.sum_univ_three]
        exact lap_monomial_coeff_le (by rw [hℓ, xdeg])
      have hbound : ‖toX 2 ((liftDen (α, k))⁻¹ • (Finsupp.single (α, k + 1) 1 -
          ∑ a : Fin 3, ((α a : ℝ) * ((α a : ℝ) - 1)) • liftAux N (α - ue a - ue a, k + 1)))‖ ≤
          (liftDen (α, k))⁻¹ *
            (idxWeight 2 (α, k + 1) + (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (3 / 4 * qW)) := by
        simp only [map_smul, map_sub, map_sum, toX_single]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_single, abs_one, one_mul]
        refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
        calc ∑ a : Fin 3, ‖((α a : ℝ) * ((α a : ℝ) - 1)) •
              toX 2 (liftAux N (α - ue a - ue a, k + 1))‖
            ≤ ∑ a : Fin 3, (α a : ℝ) * ((α a : ℝ) - 1) * (3 / 4 * qW) :=
              Finset.sum_le_sum fun a _ => hterm a
          _ = (∑ a : Fin 3, (α a : ℝ) * ((α a : ℝ) - 1)) * (3 / 4 * qW) := by
              rw [Finset.sum_mul]
          _ ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (3 / 4 * qW) :=
              mul_le_mul_of_nonneg_right hsumd (by positivity)
      refine hbound.trans ?_
      rw [mul_add, lift_first_term]
      have h1 : liftRatio ℓ (k + 1) ≤ 25 / 48 := liftRatio_ge4 (by omega) (by omega)
      have h2 := defect_cost α k hl
      rw [← hℓ, ← hqW] at h2
      have h3 : (liftDen (α, k))⁻¹ * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * (3 / 4 * qW)) ≤
          3 / 4 * (1 / 4 * idxWeight 0 (α, k)) := by
        have : (liftDen (α, k))⁻¹ * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * (3 / 4 * qW)) =
            3 / 4 * ((liftDen (α, k))⁻¹ * ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) * qW) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h2.le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h1 hw.le]
    · have hz : ∀ a : Fin 3, (α a : ℝ) * ((α a : ℝ) - 1) = 0 := fun a =>
        coeff_d_eq_zero α a (by have := le_xdeg α a; omega)
      simp only [hz, zero_smul, Finset.sum_const_zero, sub_zero, map_smul, toX_single]
      rw [norm_smul, norm_single, abs_one, one_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hc, lift_first_term]
      exact mul_le_mul_of_nonneg_right (liftRatio_le_three_quarters (by omega)) hw.le

theorem norm_toX_liftPoly_le (m : QIdx) : ‖toX 2 (liftPoly m)‖ ≤ 3 / 4 * idxWeight 0 m :=
  norm_toX_liftAux_le _ m le_rfl

/-- **The `s`-divisible flat Laplace right inverse `𝓛 : X₀ → X₂` of Lemma 5.** -/
noncomputable def lapInv : XSpace 0 →L[ℝ] XSpace 2 :=
  colOp 0 (fun m => toX 2 (liftPoly m)) (3 / 4) norm_toX_liftPoly_le

theorem lapInv_single (m : QIdx) (c : ℝ) : lapInv (single 0 m c) = c • toX 2 (liftPoly m) := by
  rw [lapInv, colOp_single]

/-- `‖𝓛 f‖_{X₂} ≤ (3/4) ‖f‖_{X₀}`. -/
theorem norm_lapInv_apply_le (f : XSpace 0) : ‖lapInv f‖ ≤ 3 / 4 * ‖f‖ :=
  norm_colOp_apply_le _ _ _ f

theorem liftPoly_zero : liftPoly 0 = (6 : ℝ)⁻¹ • Finsupp.single ((0 : Fin 3 → ℕ), 1) 1 := by
  show (liftDen 0)⁻¹ • Finsupp.single ((0 : QIdx).1, (0 : QIdx).2 + 1) 1 = _
  have : liftDen 0 = 6 := by simp [liftDen, xdeg]; norm_num
  rw [this]
  rfl

/-- **Operator norm `‖𝓛‖ = 3/4`**, attained on the constant `1` (lifted to `s/6`). -/
theorem norm_lapInv : ‖lapInv‖ = 3 / 4 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_lapInv_apply_le) ?_
  have h1 : ‖(single 0 0 1 : XSpace 0)‖ = 1 := by rw [norm_single, abs_one, one_mul, idxWeight_zero]
  have h2 : ‖lapInv (single 0 0 1)‖ = 3 / 4 := by
    rw [lapInv_single, one_smul, liftPoly_zero, map_smul, toX_single, norm_smul, norm_single]
    simp [idxWeight, qWeight, qDeg]
    norm_num
  calc (3 : ℝ) / 4 = ‖lapInv (single 0 0 1)‖ := h2.symm
    _ ≤ ‖lapInv‖ * ‖(single 0 0 1 : XSpace 0)‖ := lapInv.le_opNorm _
    _ = ‖lapInv‖ := by rw [h1, mul_one]

/-- Every monomial in the range of `𝓛` carries a factor `s`. -/
theorem isSDivisible_lapInv (f : XSpace 0) : IsSDivisible (lapInv f) := by
  intro m hm
  rw [lapInv, coeff_colOp]
  refine (tsum_congr fun s => ?_).trans tsum_zero
  rw [coeff_toX, liftPoly, liftAux_apply_of_snd_eq_zero _ _ _ hm, mul_zero]

/-- **`𝓛` is an exact right inverse of the paper's Laplacian (eq. (3.1)) on all of `X₀`.** -/
theorem lapRed_lapInv (f : XSpace 0) : lapRed (lapInv f) = f := by
  have h : lapRed.comp lapInv = ContinuousLinearMap.id ℝ (XSpace 0) :=
    clm_ext fun m => by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, lapInv_single, one_smul,
        lapRed_toX, lapRedF_liftPoly, toX_single, ContinuousLinearMap.id_apply]
  exact congrArg (fun T : XSpace 0 →L[ℝ] XSpace 0 => T f) h

/-! ### Evaluation on the cube `max |xᵢ| ≤ 1/4` -/

/-- The value of the monomial `x^α s^j` at `x ∈ ℝ³`. -/
noncomputable def mono (x : Fin 3 → ℝ) (m : QIdx) : ℝ := (∏ i, x i ^ m.1 i) * radS x ^ m.2

/-- The closed cube `max |xᵢ| ≤ 1/4`. -/
def InBox (x : Fin 3 → ℝ) : Prop := ∀ i, |x i| ≤ 1 / 4

theorem radS_eq_sum (x : Fin 3 → ℝ) : radS x = ∑ i, x i ^ 2 := by
  simp [radS, dotProduct, sq]

theorem radS_nonneg (x : Fin 3 → ℝ) : 0 ≤ radS x := by
  rw [radS_eq_sum]; positivity

theorem radS_le (x : Fin 3 → ℝ) (hx : InBox x) : radS x ≤ 3 / 16 := by
  rw [radS_eq_sum, Fin.sum_univ_three]
  have h : ∀ i, x i ^ 2 ≤ 1 / 16 := fun i => by
    have := abs_le.mp (hx i)
    nlinarith [this.1, this.2]
  linarith [h 0, h 1, h 2]

theorem abs_prod_pow_le (x : Fin 3 → ℝ) (hx : InBox x) (α : Fin 3 → ℕ) :
    |∏ i, x i ^ α i| ≤ (1 / 4) ^ xdeg α := by
  rw [Finset.abs_prod, xdeg, Fin.prod_univ_three, pow_add, pow_add, abs_pow, abs_pow, abs_pow]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx 0) _)
    (pow_le_pow_left₀ (abs_nonneg _) (hx 1) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (hx 2) _) (by positivity) (by positivity)

theorem abs_mono_le (x : Fin 3 → ℝ) (hx : InBox x) (m : QIdx) :
    |mono x m| ≤ (1 / 2) ^ qDeg m := by
  rw [mono, abs_mul, abs_pow, abs_of_nonneg (radS_nonneg x), qDeg_mk, pow_add, pow_mul]
  refine mul_le_mul ((abs_prod_pow_le x hx m.1).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) ?_ (pow_nonneg (radS_nonneg x) _)
    (by positivity)
  exact pow_le_pow_left₀ (radS_nonneg x) ((radS_le x hx).trans (by norm_num)) _

theorem inv_two_pow_le_idxWeight (p : ℕ) (m : QIdx) : (1 / 2 : ℝ) ^ qDeg m ≤ idxWeight p m := by
  unfold idxWeight qWeight
  have hc : (0 : ℝ) < ((qDeg m).choose m.2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (snd_le_qDeg m)
  have hc2 : ((qDeg m).choose m.2 : ℝ) ≤ 2 ^ qDeg m := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  rw [div_pow, one_pow, le_div_iff₀ hc]
  calc 1 / 2 ^ qDeg m * ((qDeg m).choose m.2 : ℝ) ≤ 1 / 2 ^ qDeg m * 2 ^ qDeg m :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ = 1 := by field_simp
    _ ≤ ((qDeg m : ℝ) + 1) ^ p := one_le_pow₀ (by linarith [(Nat.cast_nonneg (qDeg m) : (0 : ℝ) ≤ _)])

/-- On the closed cube every monomial is dominated by its weight. -/
theorem abs_mono_le_idxWeight (x : Fin 3 → ℝ) (hx : InBox x) (p : ℕ) (m : QIdx) :
    |mono x m| ≤ idxWeight p m :=
  (abs_mono_le x hx m).trans (inv_two_pow_le_idxWeight p m)

/-- The real function represented by `f`. -/
noncomputable def evalX (f : XSpace p) (x : Fin 3 → ℝ) : ℝ := ∑' m, coeff f m * mono x m

/-- **Absolute summability on the closed cube.** -/
theorem summable_evalX (f : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    Summable fun m => coeff f m * mono x m :=
  Summable.of_norm_bounded (summable_coeff f) fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mono_le_idxWeight x hx p m) (abs_nonneg _)

theorem abs_evalX_le (f : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) : |evalX f x| ≤ ‖f‖ := by
  rw [norm_eq_tsum, evalX]
  refine (norm_tsum_le_tsum_norm (summable_evalX f hx).norm).trans ?_
  refine Summable.tsum_le_tsum (fun m => ?_) (summable_evalX f hx).norm (summable_coeff f)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mono_le_idxWeight x hx p m) (abs_nonneg _)

/-- Evaluation at a point of the closed cube, as a continuous linear functional of norm `≤ 1`. -/
noncomputable def evalL (p : ℕ) (x : Fin 3 → ℝ) (hx : InBox x) : XSpace p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => evalX f x
      map_add' := fun f g => by
        simp only [evalX, coeff_add, add_mul]
        exact (summable_evalX f hx).tsum_add (summable_evalX g hx)
      map_smul' := fun c f => by
        simp only [evalX, coeff_smul, mul_assoc, RingHom.id_apply, smul_eq_mul]
        exact (summable_evalX f hx).tsum_mul_left c }
    1 (fun f => by rw [one_mul, Real.norm_eq_abs]; exact abs_evalX_le f hx)

@[simp] theorem evalL_apply {x : Fin 3 → ℝ} (hx : InBox x) (f : XSpace p) :
    evalL p x hx f = evalX f x := rfl

theorem evalX_add (f g : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (f + g) x = evalX f x + evalX g x := map_add (evalL p x hx) f g

theorem evalX_smul (c : ℝ) (f : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (c • f) x = c * evalX f x := map_smul (evalL p x hx) c f

theorem evalX_single (m : QIdx) (c : ℝ) (x : Fin 3 → ℝ) :
    evalX (single p m c) x = c * mono x m := by
  rw [evalX, tsum_eq_single m (fun s hs => by simp [coeff_single, hs]), coeff_single_self]

theorem mono_zero (x : Fin 3 → ℝ) : mono x 0 = 1 := by simp [mono]

theorem mono_add (x : Fin 3 → ℝ) (a b : QIdx) : mono x (a + b) = mono x a * mono x b := by
  simp only [mono, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem evalX_one (x : Fin 3 → ℝ) : evalX (1 : XSpace p) x = 1 := by
  rw [one_def, evalX_single, mono_zero, one_mul]

/-- **Multiplicativity of evaluation** on the closed cube. -/
theorem evalX_mul (f g : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (f * g) x = evalX f x * evalX g x := by
  have h1 : ∀ a : QIdx, ∀ g : XSpace p,
      evalX (single p a 1 * g) x = mono x a * evalX g x := fun a g => by
    have e : (evalL p x hx).comp (mulL p (single p a 1)) = mono x a • evalL p x hx :=
      clm_ext fun b => by
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, mulL_single_single,
          evalL_apply, evalX_single, smul_apply, smul_eq_mul, mono_add]
        ring
    exact congrArg (fun T : XSpace p →L[ℝ] ℝ => T g) e
  have e : (evalL p x hx).comp ((mulL p).flip g) = evalX g x • evalL p x hx :=
    clm_ext fun a => by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
        evalL_apply, smul_apply, smul_eq_mul, evalX_single]
      rw [← mul_def, h1]; ring
  exact (congrArg (fun T : XSpace p →L[ℝ] ℝ => T f) e).trans (by
    simp only [smul_apply, smul_eq_mul, evalL_apply]; ring)

/-- Evaluation of finite representations. -/
noncomputable def evalF (x : Fin 3 → ℝ) : FPoly →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (mono x)

theorem evalF_single (x : Fin 3 → ℝ) (m : QIdx) (c : ℝ) :
    evalF x (Finsupp.single m c) = c * mono x m := by
  rw [evalF, Finsupp.linearCombination_single, smul_eq_mul]

theorem evalX_toX (g : FPoly) {x : Fin 3 → ℝ} (hx : InBox x) : evalX (toX p g) x = evalF x g := by
  have h : (evalL p x hx).toLinearMap ∘ₗ toX p = evalF x :=
    fpoly_lhom_ext fun m => by
      simp [toX_single, evalX_single, evalF_single]
  exact congrArg (fun φ : FPoly →ₗ[ℝ] ℝ => φ g) h

/-! ### The formal Laplacian and the paper Laplacian agree after evaluation -/

theorem mono_add_ue (y : Fin 3 → ℝ) (β : Fin 3 → ℕ) (a : Fin 3) (i : ℕ) :
    mono y (β + ue a, i) = y a * mono y (β, i) := by
  have : mono y (β + ue a, i) = mono y ((β, i) + (ue a, 0)) := by simp
  rw [this, mono_add]
  have hu : mono y (ue a, 0) = y a := by
    simp only [mono, pow_zero, mul_one, ue]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hu, mul_comm]

theorem mono_sub_ue (y : Fin 3 → ℝ) (β : Fin 3 → ℕ) (a : Fin 3) (i : ℕ) (h : 1 ≤ β a) :
    y a * mono y (β - ue a, i) = mono y (β, i) := by
  rw [← mono_add_ue, sub_ue_add_ue β a h]

theorem sum_mono_add_two (y : Fin 3 → ℝ) (β : Fin 3 → ℕ) (i : ℕ) :
    ∑ a : Fin 3, mono y (β + ue a + ue a, i) = mono y (β, i + 1) := by
  simp only [mono_add_ue]
  have : mono y (β, i + 1) = radS y * mono y (β, i) := by
    simp only [mono, pow_succ]; ring
  rw [this, radS_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem evalF_dcol (y : Fin 3 → ℝ) (a : Fin 3) (β : Fin 3 → ℕ) (i : ℕ) :
    evalF y (dcol a (β, i)) =
      (β a : ℝ) * mono y (β - ue a, i) + 2 * (i : ℝ) * mono y (β + ue a, i - 1) := by
  rw [dcol, map_add, evalF_single, evalF_single]

theorem evalF_dF_dF (y : Fin 3 → ℝ) (a : Fin 3) (α : Fin 3 → ℕ) (j : ℕ) :
    evalF y (dF a (dF a (Finsupp.single (α, j) 1))) =
      (α a : ℝ) * ((α a : ℝ) - 1) * mono y (α - ue a - ue a, j) +
        2 * (j : ℝ) * (2 * (α a : ℝ) + 1) * mono y (α, j - 1) +
          4 * (j : ℝ) * ((j : ℝ) - 1) * mono y (α + ue a + ue a, j - 2) := by
  rw [dF_single, one_smul, dcol, map_add, dF_single, dF_single, map_add, map_smul, map_smul]
  simp only at *
  rw [evalF_dcol, evalF_dcol, sub_ue_apply_self, add_ue_apply_self, add_ue_sub_ue,
    Nat.sub_sub, smul_eq_mul, smul_eq_mul]
  have hα : (α a : ℝ) * (((α a - 1 : ℕ) : ℝ)) = (α a : ℝ) * ((α a : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos (α a) with h | h
    · rw [h]; simp
    · rw [Nat.cast_sub h]; simp
  have hj : (2 * (j : ℝ)) * (2 * (((j - 1 : ℕ)) : ℝ)) = 4 * (j : ℝ) * ((j : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simp
    · rw [Nat.cast_sub h]; push_cast; ring
  have hB : (α a : ℝ) * (2 * (j : ℝ) * mono y (α - ue a + ue a, j - 1)) =
      (α a : ℝ) * (2 * (j : ℝ) * mono y (α, j - 1)) := by
    rcases Nat.eq_zero_or_pos (α a) with h | h
    · rw [h]; simp
    · rw [sub_ue_add_ue α a h]
  push_cast
  linear_combination mono y (α - ue a - ue a, j) * hα + hB +
    mono y (α + ue a + ue a, j - 2) * hj

theorem evalF_lapF_single (y : Fin 3 → ℝ) (m : QIdx) :
    evalF y (lapF (Finsupp.single m 1)) = evalF y (lapRedCol m) := by
  obtain ⟨α, j⟩ := m
  rw [lapF_apply, map_sum]
  simp only [evalF_dF_dF]
  rw [lapRedCol, map_add, map_sum, evalF_single]
  simp only [evalF_single]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum2 : ∑ a : Fin 3, 2 * (j : ℝ) * (2 * (α a : ℝ) + 1) * mono y (α, j - 1) =
      2 * (j : ℝ) * (2 * (xdeg α : ℝ) + 3) * mono y (α, j - 1) := by
    rw [← sum_apply_eq_xdeg, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hsum3 : ∑ a : Fin 3, 4 * (j : ℝ) * ((j : ℝ) - 1) * mono y (α + ue a + ue a, j - 2) =
      4 * (j : ℝ) * ((j : ℝ) - 1) * mono y (α, j - 1) := by
    rw [← Finset.mul_sum]
    rcases Nat.lt_or_ge j 2 with h | h
    · have : (j : ℝ) * ((j : ℝ) - 1) = 0 := by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
      rw [show 4 * (j : ℝ) * ((j : ℝ) - 1) = 4 * ((j : ℝ) * ((j : ℝ) - 1)) by ring, this]
      simp
    · rw [sum_mono_add_two, show j - 2 + 1 = j - 1 by omega]
  rw [hsum2, hsum3]
  ring

/-- The representation-level Laplacian `lapX` and the paper's Laplacian `lapRed` define the same
function on the closed cube. -/
theorem evalX_lapX_eq (g : XSpace 2) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (lapX g) x = evalX (lapRed g) x := by
  have e : (evalL 0 x hx).comp lapX = (evalL 0 x hx).comp lapRed :=
    clm_ext fun m => by
      have h1 : (single 2 m 1 : XSpace 2) = toX 2 (Finsupp.single m 1) := (toX_single m 1).symm
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, evalL_apply]
      rw [h1, lapX_toX, lapRed_toX, evalX_toX _ hx, evalX_toX _ hx, lapRedF_single,
        evalF_lapF_single]
  exact congrArg (fun T : XSpace 2 →L[ℝ] ℝ => T g) e

/-- **`Δ 𝓛 f = f` as functions on the closed cube.** -/
theorem evalX_lapX_lapInv (f : XSpace 0) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (lapX (lapInv f)) x = evalX f x := by
  rw [evalX_lapX_eq _ hx, lapRed_lapInv]

/-! ### Termwise differentiation -/

theorem mono_update (x : Fin 3 → ℝ) (a : Fin 3) (t : ℝ) (β : Fin 3 → ℕ) (i : ℕ) :
    mono (Function.update x a t) (β, i) = t ^ β a * (∏ b ∈ Finset.univ.erase a, x b ^ β b) *
      (t ^ 2 + ∑ b ∈ Finset.univ.erase a, x b ^ 2) ^ i := by
  rw [mono, radS_eq_sum,
    ← Finset.mul_prod_erase Finset.univ (fun b => Function.update x a t b ^ β b)
      (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ (fun b => Function.update x a t b ^ 2) (Finset.mem_univ a)]
  simp only [Function.update_self]
  have h1 : ∏ b ∈ Finset.univ.erase a, Function.update x a t b ^ β b =
      ∏ b ∈ Finset.univ.erase a, x b ^ β b :=
    Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have h2 : ∑ b ∈ Finset.univ.erase a, Function.update x a t b ^ 2 =
      ∑ b ∈ Finset.univ.erase a, x b ^ 2 :=
    Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [h1, h2]

theorem hasDerivAt_mono_update (x : Fin 3 → ℝ) (a : Fin 3) (m : QIdx) (t : ℝ) :
    HasDerivAt (fun u => mono (Function.update x a u) m)
      (evalF (Function.update x a t) (dcol a m)) t := by
  obtain ⟨α, j⟩ := m
  set K := ∏ b ∈ Finset.univ.erase a, x b ^ α b with hK
  set R := ∑ b ∈ Finset.univ.erase a, x b ^ 2 with hR
  have hK1 : ∏ b ∈ Finset.univ.erase a, x b ^ (α - ue a) b = K :=
    Finset.prod_congr rfl fun b hb => by
      have : b ≠ a := Finset.ne_of_mem_erase hb
      simp [ue, this]
  have hK2 : ∏ b ∈ Finset.univ.erase a, x b ^ (α + ue a) b = K :=
    Finset.prod_congr rfl fun b hb => by
      have : b ≠ a := Finset.ne_of_mem_erase hb
      simp [ue, this]
  have hf : (fun u => mono (Function.update x a u) (α, j)) =
      fun u => u ^ α a * K * (u ^ 2 + R) ^ j := funext fun u => mono_update x a u α j
  rw [hf, evalF_dcol, mono_update, mono_update, hK1, hK2, sub_ue_apply_self, add_ue_apply_self,
    ← hR]
  clear_value K R
  have hd := ((hasDerivAt_pow (α a) t).mul_const K).mul
    (((hasDerivAt_pow 2 t).add_const R).pow j)
  convert hd using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- **Termwise differentiation**: along each axis, `evalX f` has derivative `evalX (∂ₐ f)`. -/
theorem hasDerivAt_evalX (f : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : InBox x) (a : Fin 3)
    (ha : |x a| < 1 / 4) :
    HasDerivAt (fun t => evalX f (Function.update x a t)) (evalX (pderivX p a f) x) (x a) := by
  have hbox : ∀ y ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4), InBox (Function.update x a y) :=
    fun y hy i => by
      by_cases hi : i = a
      · subst hi; rw [Function.update_self]; exact abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      · rw [Function.update_of_ne hi]; exact hx i
  have hxa : x a ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨(abs_lt.mp ha).1, (abs_lt.mp ha).2⟩
  have key := hasDerivAt_tsum_of_isPreconnected
    (u := fun m => 3 * (|coeff f m| * idxWeight (p + 1) m))
    (g := fun m y => coeff f m * mono (Function.update x a y) m)
    (g' := fun m y => coeff f m * evalF (Function.update x a y) (dcol a m))
    ((summable_coeff f).mul_left 3) isOpen_Ioo isPreconnected_Ioo
    (fun m y _ => (hasDerivAt_mono_update x a m y).const_mul (coeff f m))
    (fun m y hy => by
      rw [Real.norm_eq_abs, abs_mul, ← evalX_toX (p := p) _ (hbox y hy)]
      calc |coeff f m| * |evalX (toX p (dcol a m)) (Function.update x a y)|
          ≤ |coeff f m| * (3 * idxWeight (p + 1) m) :=
            mul_le_mul_of_nonneg_left ((abs_evalX_le _ (hbox y hy)).trans (norm_dcol_le a m))
              (abs_nonneg _)
        _ = 3 * (|coeff f m| * idxWeight (p + 1) m) := by ring)
    hxa (by simpa [Function.update_eq_self] using summable_evalX f hx) hxa
  have e2 : ∑' m, coeff f m * evalF (Function.update x a (x a)) (dcol a m) =
      evalX (pderivX p a f) x := by
    rw [Function.update_eq_self]
    have h := (hasSum_colOp (fun m => toX p (dcol a m)) 3 (norm_dcol_le a) f).map
      (evalL p x hx) (evalL p x hx).continuous
    have e : (⇑(evalL p x hx) ∘ fun s => coeff f s • toX p (dcol a s)) =
        fun s => coeff f s * evalF x (dcol a s) := by
      funext s
      simp only [Function.comp_apply, map_smul, evalL_apply, smul_eq_mul, evalX_toX _ hx]
    rw [e] at h
    exact h.tsum_eq
  rw [← e2]
  exact key

theorem deriv_evalX_eq (g : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : InBox x) (a : Fin 3) {t : ℝ}
    (ht : |t| < 1 / 4) :
    deriv (fun u => evalX g (Function.update x a u)) t =
      evalX (pderivX p a g) (Function.update x a t) := by
  have hy : InBox (Function.update x a t) := fun i => by
    by_cases hi : i = a
    · subst hi; rw [Function.update_self]; exact ht.le
    · rw [Function.update_of_ne hi]; exact hx i
  have h := hasDerivAt_evalX g hy a (by rw [Function.update_self]; exact ht)
  simp only [Function.update_idem, Function.update_self] at h
  exact h.deriv

theorem deriv_deriv_evalX (g : XSpace 2) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) (a : Fin 3) :
    deriv (fun t => deriv (fun u => evalX g (Function.update x a u)) t) (x a) =
      evalX (pderivX 0 a (pderivX 1 a g)) x := by
  have hxb : InBox x := fun i => (hx i).le
  have hev : (fun t => deriv (fun u => evalX g (Function.update x a u)) t) =ᶠ[nhds (x a)]
      fun t => evalX (pderivX 1 a g) (Function.update x a t) := by
    have : Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ nhds (x a) :=
      Ioo_mem_nhds (abs_lt.mp (hx a)).1 (abs_lt.mp (hx a)).2
    filter_upwards [this] with t ht
    exact deriv_evalX_eq (p := 1) g hxb a (abs_lt.mpr ⟨ht.1, ht.2⟩)
  rw [hev.deriv_eq]
  exact (hasDerivAt_evalX (p := 0) (pderivX 1 a g) hxb a (hx a)).deriv

/-- The sum of the three pure second derivatives of `evalX g` is `evalX (lapX g)`. -/
theorem laplacian_evalX (g : XSpace 2) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX g (Function.update x a u)) t) (x a) =
      evalX (lapX g) x := by
  have hxb : InBox x := fun i => (hx i).le
  simp only [deriv_deriv_evalX _ hx]
  rw [lapX_apply]
  exact (map_sum (evalL 0 x hxb) (fun a => pderivX 0 a (pderivX 1 a g)) Finset.univ).symm

/-- **`Δ (𝓛 f) = f` for genuine second derivatives on the open cube `max |xᵢ| < 1/4`.** -/
theorem laplacian_evalX_lapInv (f : XSpace 0) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3,
        deriv (fun t => deriv (fun u => evalX (lapInv f) (Function.update x a u)) t) (x a) =
      evalX f x := by
  rw [laplacian_evalX _ hx, evalX_lapX_lapInv f (fun i => (hx i).le)]

/-- The formal identity `lapX ∘ 𝓛 = id` fails on representations: `𝓛 s = s² / 20`, whose formal
Laplacian `(12 s + 8 Σₐ xₐ²) / 20` has coefficient `3/5` on `s`. The identity holds only after
evaluation (`evalX_lapX_lapInv`), or exactly for the paper Laplacian (`lapRed_lapInv`). -/
theorem coeff_lapX_lapInv_s :
    coeff (lapX (lapInv (single 0 ((0 : Fin 3 → ℕ), 1) 1))) ((0 : Fin 3 → ℕ), 1) = 3 / 5 := by
  have hl : liftPoly ((0 : Fin 3 → ℕ), 1) = (20 : ℝ)⁻¹ • Finsupp.single ((0 : Fin 3 → ℕ), 2) 1 := by
    show (liftDen ((0 : Fin 3 → ℕ), 1))⁻¹ • Finsupp.single ((0 : Fin 3 → ℕ), 1 + 1) 1 = _
    have : liftDen ((0 : Fin 3 → ℕ), 1) = 20 := by simp [liftDen, xdeg]; norm_num
    rw [this]
  rw [lapInv_single, one_smul, lapX_toX, coeff_toX, hl, map_smul, lapF_apply]
  simp only [dF_single, one_smul, dcol, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_add,
    Pi.add_apply, map_add, Fin.sum_univ_three]
  simp [ue, Pi.single_apply, Prod.ext_iff, funext_iff, Fin.forall_fin_succ]
  norm_num

theorem lapX_lapInv_ne : lapX (lapInv (single 0 ((0 : Fin 3 → ℕ), 1) 1)) ≠
    single 0 ((0 : Fin 3 → ℕ), 1) 1 := by
  intro h
  have := coeff_lapX_lapInv_s
  rw [h, coeff_single_self] at this
  norm_num at this

/-! ### Real analyticity -/

/-- The four-variable monomial `z₀^α₀ z₁^α₁ z₂^α₂ z₃^j`. -/
noncomputable def zmono (z : Fin 4 → ℝ) (m : QIdx) : ℝ :=
  z 0 ^ m.1 0 * z 1 ^ m.1 1 * z 2 ^ m.1 2 * z 3 ^ m.2

/-- Number of factors of `zmono`. -/
def gdeg (m : QIdx) : ℕ := m.1 0 + m.1 1 + m.1 2 + m.2

/-- The polynomial map `y ↦ (y, |y|²)`. -/
noncomputable def lift4 (y : Fin 3 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, y 2, radS y]

theorem mono_eq_zmono (y : Fin 3 → ℝ) (m : QIdx) : mono y m = zmono (lift4 y) m := by
  simp [mono, zmono, lift4, Fin.prod_univ_three]

/-- The letter in position `k` of the word `0^α₀ 1^α₁ 2^α₂ 3^j`. -/
def wordOf (m : QIdx) (n : ℕ) (k : Fin n) : Fin 4 :=
  if (k : ℕ) < m.1 0 then 0 else if (k : ℕ) < m.1 0 + m.1 1 then 1
  else if (k : ℕ) < m.1 0 + m.1 1 + m.1 2 then 2 else 3

theorem prod_wordOf (z : Fin 4 → ℝ) (m : QIdx) :
    ∏ k : Fin (gdeg m), z (wordOf m (gdeg m) k) = zmono z m := by
  set A := m.1 0
  set B := m.1 1
  set C := m.1 2
  set D := m.2
  have hg : gdeg m = A + B + C + D := rfl
  let w : ℕ → ℝ := fun k => z (if k < A then 0 else if k < A + B then 1
    else if k < A + B + C then 2 else 3)
  have e : ∏ k : Fin (gdeg m), z (wordOf m (gdeg m) k) = ∏ k ∈ Finset.range (gdeg m), w k :=
    Fin.prod_univ_eq_prod_range w (gdeg m)
  rw [e, hg, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
  have h0 : ∏ x ∈ Finset.range A, w x = ∏ _x ∈ Finset.range A, z 0 :=
    Finset.prod_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      simp [w, this]
  have h1 : ∏ x ∈ Finset.range B, w (A + x) = ∏ _x ∈ Finset.range B, z 1 :=
    Finset.prod_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      simp [w, show ¬ (A + x < A) by omega, show A + x < A + B by omega]
  have h2 : ∏ x ∈ Finset.range C, w (A + B + x) = ∏ _x ∈ Finset.range C, z 2 :=
    Finset.prod_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      simp [w, show ¬ (A + B + x < A) by omega, show ¬ (A + B + x < A + B) by omega,
        show A + B + x < A + B + C by omega]
  have h3 : ∏ x ∈ Finset.range D, w (A + B + C + x) = ∏ _x ∈ Finset.range D, z 3 :=
    Finset.prod_congr rfl fun x _ => by
      simp [w, show ¬ (A + B + C + x < A) by omega, show ¬ (A + B + C + x < A + B) by omega,
        show ¬ (A + B + C + x < A + B + C) by omega]
  simp only [Finset.prod_const, Finset.card_range] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  rfl

/-- The continuous multilinear map `(v₁, …, vₙ) ↦ ∏ₖ vₖ(wₖ)` of a word `w`. -/
noncomputable def wordML (m : QIdx) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin 4 → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (wordOf m n k))

theorem wordML_apply (m : QIdx) (n : ℕ) (z : Fin 4 → ℝ) :
    wordML m n (fun _ => z) = ∏ k : Fin n, z (wordOf m n k) := by
  simp [wordML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

theorem norm_proj_le_one (i : Fin 4) :
    ‖(ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact norm_le_pi_norm z i

theorem norm_wordML_le (m : QIdx) (n : ℕ) : ‖wordML m n‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ ≤ 1 := by
    simp
  have h2 : ∏ k : Fin n, ‖(ContinuousLinearMap.proj (wordOf m n k) : (Fin 4 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => norm_proj_le_one _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The (finite) set of multi-indices with `gdeg m = n`. -/
noncomputable def gradeSet (n : ℕ) : Finset QIdx :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun m => gdeg m = n)

theorem mem_gradeSet {n : ℕ} {m : QIdx} : m ∈ gradeSet n ↔ gdeg m = n := by
  simp only [gradeSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨fun i => ?_, ?_⟩, h⟩
    · have h1 := le_xdeg m.1 i
      unfold xdeg at h1
      unfold gdeg at h
      omega
    · unfold gdeg at h; omega

/-- The four-variable power series of `f`, graded by the number of factors. -/
noncomputable def powSeries (f : XSpace p) : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ :=
  fun n => ∑ m ∈ gradeSet n, coeff f m • wordML m n

/-- The four-variable function `z ↦ Σ c_m z₀^α₀ z₁^α₁ z₂^α₂ z₃^j`. -/
noncomputable def evalG (f : XSpace p) (z : Fin 4 → ℝ) : ℝ := ∑' m, coeff f m * zmono z m

theorem powSeries_apply (f : XSpace p) (n : ℕ) (z : Fin 4 → ℝ) :
    powSeries f n (fun _ => z) = ∑ m ∈ gradeSet n, coeff f m * zmono z m := by
  simp only [powSeries, sum_apply, smul_apply,
    smul_eq_mul, wordML_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mem_gradeSet] at hm
  subst hm
  rw [prod_wordOf]

theorem abs_zmono_le {z : Fin 4 → ℝ} (hz : ‖z‖ ≤ 1 / 4) (m : QIdx) :
    |zmono z m| ≤ (1 / 4) ^ gdeg m := by
  have h : ∀ i, |z i| ≤ 1 / 4 := fun i => (norm_le_pi_norm z i).trans hz
  simp only [zmono, gdeg, abs_mul, abs_pow, pow_add]
  refine mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h 0) _)
    (pow_le_pow_left₀ (abs_nonneg _) (h 1) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (h 2) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (h 3) _) (by positivity) (by positivity)

theorem quarter_pow_le_idxWeight (p : ℕ) (m : QIdx) : (1 / 4 : ℝ) ^ gdeg m ≤ idxWeight p m := by
  refine le_trans ?_ (inv_two_pow_le_idxWeight p m)
  have h : qDeg m ≤ 2 * gdeg m := by unfold qDeg gdeg; omega
  calc (1 / 4 : ℝ) ^ gdeg m = (1 / 2) ^ (2 * gdeg m) := by rw [pow_mul]; norm_num
    _ ≤ (1 / 2) ^ qDeg m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem summable_evalG (f : XSpace p) {z : Fin 4 → ℝ} (hz : ‖z‖ ≤ 1 / 4) :
    Summable fun m => coeff f m * zmono z m :=
  Summable.of_norm_bounded (summable_coeff f) fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_zmono_le hz m).trans (quarter_pow_le_idxWeight p m))
      (abs_nonneg _)

/-- The radius `1/4`. -/
noncomputable def quarter : NNReal := ⟨1 / 4, by norm_num⟩

theorem le_radius_powSeries (f : XSpace p) : (quarter : ℝ≥0∞) ≤ (powSeries f).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ ‖f‖ fun n => ?_
  have hq : ((quarter : NNReal) : ℝ) = 1 / 4 := rfl
  rw [hq]
  have h1 : ‖powSeries f n‖ ≤ ∑ m ∈ gradeSet n, |coeff f m| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_wordML_le m n) (abs_nonneg _)).trans (by rw [mul_one])
  calc ‖powSeries f n‖ * (1 / 4) ^ n ≤ (∑ m ∈ gradeSet n, |coeff f m|) * (1 / 4) ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ∑ m ∈ gradeSet n, |coeff f m| * (1 / 4) ^ gdeg m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm => by rw [mem_gradeSet.mp hm]
    _ ≤ ∑ m ∈ gradeSet n, |coeff f m| * idxWeight p m :=
        Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (quarter_pow_le_idxWeight p m) (abs_nonneg _)
    _ ≤ ∑' m, |coeff f m| * idxWeight p m :=
        (summable_coeff f).sum_le_tsum _ fun m _ => mul_nonneg (abs_nonneg _) (idxWeight_pos p m).le
    _ = ‖f‖ := (norm_eq_tsum f).symm

theorem hasSum_powSeries (f : XSpace p) {z : Fin 4 → ℝ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n => powSeries f n (fun _ => z)) (evalG f z) := by
  set F : QIdx → ℝ := fun m => coeff f m * zmono z m with hFdef
  have hF : Summable F := summable_evalG f hz.le
  have h1 : HasSum (F ∘ Equiv.sigmaFiberEquiv gdeg) (evalG f z) :=
    (Equiv.hasSum_iff _).mpr hF.hasSum
  refine h1.sigma (fun n => ?_)
  simp only [powSeries_apply]
  have hfin : HasSum ({m : QIdx | gdeg m = n}.indicator F) (∑ m ∈ gradeSet n, F m) := by
    have h : HasSum ({m : QIdx | gdeg m = n}.indicator F)
        (∑ m ∈ gradeSet n, {m : QIdx | gdeg m = n}.indicator F m) :=
      hasSum_sum_of_ne_finset_zero (fun m hm => by
        rw [mem_gradeSet] at hm
        exact Set.indicator_of_notMem hm F)
    rwa [Finset.sum_congr rfl fun m hm => Set.indicator_of_mem (mem_gradeSet.mp hm) F] at h
  exact (hasSum_subtype_iff_indicator.mpr hfin)

theorem mem_eball_quarter {z : Fin 4 → ℝ} :
    z ∈ Metric.eball (0 : Fin 4 → ℝ) (quarter : ℝ≥0∞) ↔ ‖z‖ < 1 / 4 := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe, coe_nnNorm]
  rfl

/-- The four-variable series has a power-series expansion on the ball of radius `1/4`. -/
theorem hasFPowerSeriesOnBall_evalG (f : XSpace p) :
    HasFPowerSeriesOnBall (evalG f) (powSeries f) 0 (quarter : ℝ≥0∞) where
  r_le := le_radius_powSeries f
  r_pos := by
    rw [ENNReal.coe_pos]
    show (0 : ℝ) < 1 / 4
    norm_num
  hasSum := fun hz => by
    rw [zero_add]
    exact hasSum_powSeries f (mem_eball_quarter.mp hz)

theorem analyticAt_lift4 (y : Fin 3 → ℝ) : AnalyticAt ℝ lift4 y := by
  rw [analyticAt_pi_iff]
  intro i
  have hc : ∀ k : Fin 3, AnalyticAt ℝ (fun y : Fin 3 → ℝ => y k) y := fun k =>
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt y
  fin_cases i
  · simpa [lift4] using hc 0
  · simpa [lift4] using hc 1
  · simpa [lift4] using hc 2
  · have e : (fun y : Fin 3 → ℝ => lift4 y 3) = fun y => ∑ k : Fin 3, y k ^ 2 := by
      funext y; simp [lift4, radS_eq_sum]
    show AnalyticAt ℝ (fun y : Fin 3 → ℝ => lift4 y 3) y
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hc k).pow 2

theorem evalX_eq_evalG (f : XSpace p) (y : Fin 3 → ℝ) : evalX f y = evalG f (lift4 y) := by
  simp only [evalX, evalG, mono_eq_zmono]

theorem norm_lift4_lt (y : Fin 3 → ℝ) (hy : ∀ i, |y i| < 1 / 4) : ‖lift4 y‖ < 1 / 4 := by
  rw [pi_norm_lt_iff (by norm_num)]
  intro i
  fin_cases i
  · simpa [lift4] using hy 0
  · simpa [lift4] using hy 1
  · simpa [lift4] using hy 2
  · simp only [lift4, Real.norm_eq_abs]
    show |radS y| < 1 / 4
    rw [abs_of_nonneg (radS_nonneg y)]
    exact (radS_le y fun i => (hy i).le).trans_lt (by norm_num)

/-- **Real analyticity**: every `f ∈ X_p` represents a real-analytic function on the open cube
`max |xᵢ| < 1/4`. -/
theorem analyticAt_evalX (f : XSpace p) {y : Fin 3 → ℝ} (hy : ∀ i, |y i| < 1 / 4) :
    AnalyticAt ℝ (evalX f) y := by
  have hG := (hasFPowerSeriesOnBall_evalG f).analyticAt_of_mem
    (mem_eball_quarter.mpr (norm_lift4_lt y hy))
  have e : evalX f = evalG f ∘ lift4 := funext fun y => evalX_eq_evalG f y
  rw [e]
  exact hG.comp (analyticAt_lift4 y)

theorem analyticOnNhd_evalX (f : XSpace p) :
    AnalyticOnNhd ℝ (evalX f) {y : Fin 3 → ℝ | ∀ i, |y i| < 1 / 4} :=
  fun _ hy => analyticAt_evalX f hy

/-! ### Non-degeneracy of the domains -/

theorem single_ne_zero (m : QIdx) {c : ℝ} (hc : c ≠ 0) : single p m c ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_single, norm_zero] at this
  exact mul_ne_zero (abs_ne_zero.mpr hc) (idxWeight_pos p m).ne' this

/-- Every `X_p` is a nonzero space. -/
theorem exists_ne_zero : ∃ f : XSpace p, f ≠ 0 :=
  ⟨1, by rw [one_def]; exact single_ne_zero 0 one_ne_zero⟩

theorem sElem_ne_zero : sElem p ≠ 0 := single_ne_zero _ one_ne_zero

theorem isSDivisible_sElem : IsSDivisible (sElem p) := by
  intro m hm
  rw [sElem, coeff_single]
  split_ifs with h
  · subst h; exact absurd hm one_ne_zero
  · rfl

/-- The `s`-divisible ideal is nonzero. -/
theorem exists_isSDivisible_ne_zero : ∃ f : XSpace p, IsSDivisible f ∧ f ≠ 0 :=
  ⟨sElem p, isSDivisible_sElem, sElem_ne_zero⟩

/-- The domain of `eulerMinusOneInv_solves` (no coefficients below total degree `2`) is nonzero. -/
theorem exists_vanishing_low_degree : ∃ f : XSpace p, (∀ m, qDeg m < 2 → coeff f m = 0) ∧ f ≠ 0 := by
  refine ⟨sElem p, fun m hm => ?_, sElem_ne_zero⟩
  rw [sElem, coeff_single]
  split_ifs with h
  · subst h; exact absurd hm (by decide)
  · rfl

/-- The open quarter-cube (domain of the derivative and analyticity statements) contains nonzero
points. -/
theorem exists_open_cube_ne_zero : ∃ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) ∧ InBox x ∧ x ≠ 0 :=
  ⟨fun _ => 1 / 8, fun _ => by rw [abs_of_pos (by norm_num)]; norm_num,
    fun _ => by rw [abs_of_pos (by norm_num)]; norm_num,
    fun h => by have := congrFun h 0; norm_num at this⟩

end XSpace

end StationaryEnds
