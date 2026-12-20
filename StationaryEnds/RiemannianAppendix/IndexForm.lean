module

public import StationaryEnds.RiemannianAppendix.NormalJacobi

/-!
# The index form and conjugate points before the cut time

A Jacobi field vanishing twice is extended by zero. Adding an arbitrary
multiple of this broken field to a continuous tent variation leaves only
a linear boundary term in the index form. Nonnegativity for both signs
forces the terminal derivative to vanish. Backward Grönwall then kills
the initial derivative.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped RealInnerProductSpace
namespace IndexForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def density (R : ℝ → E →L[ℝ] E) (V W : ℝ → E) (t : ℝ) :=
  ⟪W t,W t⟫ - ⟪R t (V t),V t⟫

def value (R : ℝ → E →L[ℝ] E) (a b : ℝ) (V W : ℝ → E) :=
  ∫ t in a..b, density R V W t

/-- Endpoint-fixed, continuous, piecewise C¹ test fields with a single
corner. Velocity components are in the parallel frame. -/
def Admissible (a b : ℝ) (V W : ℝ → E) : Prop :=
  (∀ t ∈ Icc a b, HasDerivAt V (W t) t) ∧ ContinuousOn W (Icc a b)

def Stable (R : ℝ → E →L[ℝ] E) (T : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ V W A B : ℝ → E, Admissible 0 s V W → Admissible s T A B →
    V 0 = 0 → V s = A s → A T = 0 → 0 ≤ value R 0 s V W + value R s T A B

variable {R : ℝ → E →L[ℝ] E} {T s : ℝ} {Y Z V W : ℝ → E}

theorem Admissible.integrable {a b : ℝ} (h : Admissible a b V W) (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) : IntervalIntegrable (density R V W) volume a b := by
  have hc : ContinuousOn V (Icc a b) := fun t ht =>
    (h.1 t ht).continuousAt.continuousWithinAt
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    ((h.2.inner h.2).sub ((hR.clm_apply hc).inner hc))

/-- Exact boundary variation about a Jacobi field with two zeroes. -/
theorem jump (hs : 0 < s) (hR : ContinuousOn R (Icc 0 s))
    (hsym : ∀ t ∈ Icc 0 s, ∀ u v, ⟪R t u,v⟫ = ⟪R t v,u⟫)
    (hY : ∀ t ∈ Icc 0 s, HasDerivAt Y (Z t) t)
    (hZ : ∀ t ∈ Icc 0 s, HasDerivAt Z (-(R t (Y t))) t)
    (h₀ : Y 0 = 0) (h₁ : Y s = 0) (hv : Admissible 0 s V W) (hv₀ : V 0 = 0) (c : ℝ) :
    Admissible 0 s (c • Y + V) (c • Z + W) ∧
    value R 0 s (c • Y + V) (c • Z + W) - value R 0 s V W = 2*c*⟪Z s,V s⟫ := by
  have hzc : ContinuousOn Z (Icc 0 s) := fun t ht =>
    (hZ t ht).continuousAt.continuousWithinAt
  have ha : Admissible 0 s (c • Y + V) (c • Z + W) :=
    ⟨fun t ht => ((hY t ht).const_smul c).add (hv.1 t ht),
      (continuousOn_const.smul hzc).add hv.2⟩
  refine ⟨ha,?_⟩
  let F t := c^2 * ⟪Z t,Y t⟫ + (2*c)*⟪Z t,V t⟫
  have hd : ∀ t ∈ uIcc (0:ℝ) s, HasDerivAt F
      (density R (c • Y + V) (c • Z + W) t - density R V W t) t := by
    rw [uIcc_of_le hs.le]
    intro t ht
    refine ((((hZ t ht).inner ℝ (hY t ht)).const_mul (c^2)).add
      (((hZ t ht).inner ℝ (hv.1 t ht)).const_mul (2*c))).congr_deriv ?_
    simp only [density,Pi.add_apply,Pi.smul_apply,map_add,map_smul,inner_add_left,
      inner_add_right,real_inner_smul_left,real_inner_smul_right,inner_neg_left,
      hsym t ht (V t) (Y t),real_inner_comm (W t) (Z t)]
    ring
  have hi := ha.integrable hs.le hR
  have hj := hv.integrable hs.le hR
  unfold value
  rw [← intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)]
  simp [F,h₀,h₁,hv₀]

theorem backward (hs : 0 < s) (hR : ContinuousOn R (Icc 0 s))
    (hY : ∀ t ∈ Icc 0 s, HasDerivAt Y (Z t) t)
    (hZ : ∀ t ∈ Icc 0 s, HasDerivAt Z (-(R t (Y t))) t)
    (hy : Y s = 0) (hz : Z s = 0) : Z 0 = 0 := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have hk := (norm_nonneg _).trans (hK 0 ⟨le_rfl,hs.le⟩)
  have hmem {t : ℝ} (ht : t ∈ Icc 0 s) : s-t ∈ Icc 0 s :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h := jacobi_energy_le (J := fun t => Y (s-t)) (J' := fun t => -Z (s-t))
    (𝓡 := fun t => R (s-t)) hk (T := s)
  have h1 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => Y (s-t)) (-Z (s-t)) t := by
    intro t ht
    have h' := (hY (s-t) (hmem ht)).scomp t ((hasDerivAt_id' t).const_sub s)
    simpa [Function.comp_def] using h'
  have h2 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => -Z (s-t)) (-(R (s-t) (Y (s-t)))) t := by
    intro t ht
    have h' := (hZ (s-t) (hmem ht)).scomp t ((hasDerivAt_id' t).const_sub s)
    simpa [Function.comp_def] using! h'.neg
  have hlast := h h1 h2 (fun t ht => hK _ (hmem ht)) s ⟨hs.le,le_rfl⟩
  simp only [sub_self,sub_zero,hy,hz,norm_neg,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add,zero_mul] at hlast
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Z 0),sq_nonneg ‖Y 0‖])

theorem Stable.initial_zero (h : Stable R T) (hs : s ∈ Ioo 0 T)
    (hR : ContinuousOn R (Icc 0 s))
    (hsym : ∀ t ∈ Icc 0 s, ∀ u v, ⟪R t u,v⟫ = ⟪R t v,u⟫)
    (hY : ∀ t ∈ Icc 0 s, HasDerivAt Y (Z t) t)
    (hZ : ∀ t ∈ Icc 0 s, HasDerivAt Z (-(R t (Y t))) t)
    (h₀ : Y 0 = 0) (h₁ : Y s = 0) : Z 0 = 0 := by
  let V (t : ℝ) := t • Z s
  let W (_ : ℝ) := Z s
  let u : E := (s/(T-s)) • Z s
  let A (t : ℝ) := (T-t) • u
  let B (_ : ℝ) := -u
  have hv : Admissible 0 s V W := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa [W] using (hasDerivAt_id' t).smul_const (Z s)
  have ha : Admissible s T A B := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa [B] using ((hasDerivAt_id' t).const_sub T).smul_const u
  have hm : V s = A s := by
    unfold V A u
    rw [smul_smul,mul_div_cancel₀ _ (sub_pos.mpr hs.2).ne']
  have hv₀ : V 0 = 0 := zero_smul _ _
  have hnn (c : ℝ) : 0 ≤ value R 0 s V W + value R s T A B + c*(2*s*‖Z s‖^2) := by
    obtain ⟨hv',hj⟩ := jump hs.1 hR hsym hY hZ h₀ h₁ hv hv₀ c
    have hpos := h s hs _ _ _ _ hv' ha (by simp [h₀,hv₀]) (by simp [h₁,hm]) (by simp [A])
    rw [show V s = s • Z s from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq] at hj
    linarith
  apply backward hs.1 hR hY hZ h₁
  by_contra hn
  have hp : 0 < 2*s*‖Z s‖^2 := mul_pos (mul_pos two_pos hs.1) (pow_pos (norm_pos_iff.mpr hn) 2)
  have hx := hnn ((-(value R 0 s V W + value R s T A B)-1)/(2*s*‖Z s‖^2))
  rw [div_mul_cancel₀ _ hp.ne'] at hx
  linarith

end IndexForm
end StationaryEnds.RiemannianAppendix
