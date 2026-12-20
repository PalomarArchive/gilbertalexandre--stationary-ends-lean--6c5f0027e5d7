module

public import StationaryEnds.EllipticRegularity.QuasilinearAnalyticity
public import StationaryEnds.EllipticRegularity.StationaryConverse

/-!
# Müller zum Hagen analyticity for the stationary Einstein–Ernst system

The stationary vacuum equations reduce on the orbit space to `Ric_γ = T`, `Δ_γ Y = 2λY` for the
conformal orbit metric `γ` and the Hansen potentials `Y = (Z_M, Z_J, χ)`, with
`T = 2(dZ·dZ - dχ ⊗ dχ)` and `λ = tr_γ T` (all three Hansen potentials obey the same equation,
since `(Z, χ)` is a harmonic map into the hyperboloid `χ² - |Z|² = 1/4`). In harmonic coordinates
`Δ_γ = γ^{ab} ∂_a ∂_b` and `Ric_ij = -½ γ^{ab} ∂_a ∂_b γ_ij + (lower order)`, the lower-order part
being a polynomial in `γ`, `γ⁻¹` and `∂γ`. With `ι = γ⁻¹` the reduced system reads

  `ι^{ab} ∂_a∂_b γ_ij = Q_ij(γ, ι, ∂γ) - 2 T_ij`,   `ι^{ab} ∂_a∂_b Y_c = 2 λ Y_c`,

where `Q` (twice the harmonic-gauge lower-order part of the Ricci tensor) is allowed to be *any*
polynomial (`EinsteinErnstHarmonic`). Differentiating `γ ι = ι γ = I` twice gives a quasilinear
equation for `ι` with polynomial forcing (`dd_inv_eq`, `opA_inv_eq`), so that `(γ, ι, Y)` solves a
diagonal quasilinear elliptic system with principal part `ι^{ab} ∂_a∂_b`, close to the Laplacian
near a point where `γ = I`.

* `muller_zum_hagen_einstein_ernst`: a smooth solution with `γ(0) = I` is real-analytic at `0`.
* `factorialClass_of_smooth_einstein_ernst`: its Hansen moments are of factorial class.
* `einstein_ernst_minkowski_witness`: the hypotheses are met (flat orbit metric).
* `schwarzschild_potential_witness`: the nonlinear Schwarzschild-type potential
  `u = M₀ / (1 - M₀² |x|²)`, solving `Δu = 8u³ - 2M₀u²`, is covered by the quasilinear theorem
  and has moments of factorial class with monopole `M₀`.

The identification of `Ric_γ` with `-½ γ^{ab}∂_a∂_b γ + Q(γ, γ⁻¹, ∂γ)` in harmonic coordinates is
not formalized here; the theorem holds for every polynomial `Q`.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric Finset MvPolynomial
open scoped ContDiff

/-! ### Derivatives of the inverse metric -/

theorem dd_neg' (f : R3 → ℝ) (i : Fin 3) (x : R3) : dd i (fun y => -f y) x = -dd i f x := by
  simp [dd]

theorem sum_kd_mul (p : Fin 3) (f : Fin 3 → ℝ) : ∑ b, kd p b * f b = f p := by
  simp [kd]

/-- **First derivatives of the inverse**: `∂ᵢ ι = -ι (∂ᵢ γ) ι` where `γ ι = ι γ = I`. -/
theorem dd_inv_eq {V : Set R3} (hV : IsOpen V) {G I : Fin 3 → Fin 3 → R3 → ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (G a b)) (hI : ∀ a b, ContDiff ℝ ∞ (I a b))
    (hr : ∀ x ∈ V, ∀ a c, ∑ b, G a b x * I b c x = kd a c)
    (hl : ∀ x ∈ V, ∀ a c, ∑ b, I a b x * G b c x = kd a c) {x : R3} (hx : x ∈ V)
    (i p c : Fin 3) :
    dd i (I p c) x = -∑ a, ∑ b, I p a x * dd i (G a b) x * I b c x := by
  have E1 : ∀ a, ∑ b, (G a b x * dd i (I b c) x + dd i (G a b) x * I b c x) = 0 := by
    intro a
    have hS : dd i (fun y => ∑ b, G a b y * I b c y) x = 0 := by
      have h := eqOn_dd hV (fun y hy => hr y hy a c :
        Set.EqOn (fun y => ∑ b, G a b y * I b c y) (fun _ => kd a c) V) i hx
      rw [h, dd_const]
    have hsum := congrFun (ddl_finset_sum Finset.univ (fun b y => G a b y * I b c y)
      (fun b => (hG a b).mul (hI b c)) [i]) x
    simp only [ddl_cons, ddl_nil] at hsum
    rw [hsum] at hS
    rw [← hS]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dd_mul (differentiable_of_smooth (hG a b) x) (differentiable_of_smooth (hI b c) x)]
  have hk : ∀ b, ∑ a, I p a x * G a b x = kd p b := fun b => hl x hx p b
  rw [← sum_kd_mul p (fun b => dd i (I b c) x)]
  simp only [← hk]
  have E := E1
  simp only [Fin.sum_univ_three] at E ⊢
  linear_combination I p 0 x * E 0 + I p 1 x * E 1 + I p 2 x * E 2

/-- **The inverse metric solves a quasilinear equation with the same principal part**:
`ι^{ij} ∂ᵢ∂ⱼ ι = -ι^{ij} (∂ᵢι ∂ⱼγ ι + ι ∂ⱼγ ∂ᵢι) - ι (ι^{ij} ∂ᵢ∂ⱼ γ) ι`. -/
theorem opA_inv_eq {V : Set R3} (hV : IsOpen V) {G I : Fin 3 → Fin 3 → R3 → ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (G a b)) (hI : ∀ a b, ContDiff ℝ ∞ (I a b))
    (hr : ∀ x ∈ V, ∀ a c, ∑ b, G a b x * I b c x = kd a c)
    (hl : ∀ x ∈ V, ∀ a c, ∑ b, I a b x * G b c x = kd a c) {x : R3} (hx : x ∈ V)
    (p c : Fin 3) :
    opA I (I p c) x = -(∑ a, ∑ b, ∑ i, ∑ j, I i j x *
        (dd i (I p a) x * dd j (G a b) x * I b c x + I p a x * dd j (G a b) x * dd i (I b c) x)) -
      ∑ a, ∑ b, I p a x * opA I (G a b) x * I b c x := by
  have hR : ∀ j, Set.EqOn (dd j (I p c))
      (fun y => -∑ a, ∑ b, I p a y * dd j (G a b) y * I b c y) V :=
    fun j y hy => dd_inv_eq hV hG hI hr hl hy j p c
  have h2 : ∀ i j, dd i (dd j (I p c)) x = -∑ a, ∑ b, (dd i (I p a) x * dd j (G a b) x * I b c x +
      I p a x * dd i (dd j (G a b)) x * I b c x + I p a x * dd j (G a b) x * dd i (I b c) x) := by
    intro i j
    rw [eqOn_dd hV (hR j) i hx, dd_neg']
    congr 1
    have hsm : ∀ a b, ContDiff ℝ ∞ (fun y => I p a y * dd j (G a b) y * I b c y) := fun a b =>
      ((hI p a).mul (contDiff_dd (hG a b) j)).mul (hI b c)
    have h1 := congrFun (ddl_finset_sum univ (fun a y => ∑ b, I p a y * dd j (G a b) y * I b c y)
      (fun a => ContDiff.sum fun b _ => hsm a b) [i]) x
    simp only [ddl_cons, ddl_nil] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := congrFun (ddl_finset_sum univ (fun b y => I p a y * dd j (G a b) y * I b c y)
      (fun b => hsm a b) [i]) x
    simp only [ddl_cons, ddl_nil] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun b _ => ?_
    have d1 := differentiable_of_smooth (hI p a) x
    have d2 := differentiable_of_smooth (contDiff_dd (hG a b) j) x
    have d3 := differentiable_of_smooth (hI b c) x
    rw [dd_mul (f := fun y => I p a y * dd j (G a b) y) (g := I b c) (d1.mul d2) d3, dd_mul d1 d2]
    ring
  unfold opA
  simp only [h2]
  simp only [Fin.sum_univ_three]
  ring

/-! ### The reduced Einstein–Ernst system in harmonic coordinates -/

/-- The unknowns: metric components `γ_ab`, inverse components `ι_ab` and Hansen potentials. -/
abbrev EEIdx := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Fin 3

/-- The atoms of the lower-order Ricci part: `γ_ab`, `ι_ab` and `∂_c γ_ab`. -/
abbrev QIdx := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3 × Fin 3)

/-- The Hansen stress `T_ij = 2(∂ᵢZ·∂ⱼZ - ∂ᵢχ ∂ⱼχ)` of `Y = (Z_M, Z_J, χ)`. -/
noncomputable def hansenT (Y : Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  2 * (dd i (Y 0) x * dd j (Y 0) x + dd i (Y 1) x * dd j (Y 1) x - dd i (Y 2) x * dd j (Y 2) x)

/-- `λ = tr_γ T = ι^{ij} T_ij`. -/
noncomputable def hansenLam (ι : Fin 3 → Fin 3 → R3 → ℝ) (Y : Fin 3 → R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, ∑ j, ι i j x * hansenT Y i j x

/-- The harmonic-gauge lower-order part `Q_ij(γ, ι, ∂γ)` of `2 Ric_ij + ι^{ab} ∂_a∂_b γ_ij`. -/
noncomputable def ricciLower (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ)
    (γ ι : Fin 3 → Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  eval (Sum.elim (fun p => γ p.1 p.2 x)
    (Sum.elim (fun p => ι p.1 p.2 x) fun t => dd t.2.2 (γ t.1 t.2.1) x)) (Q i j)

/-- **The stationary Einstein–Ernst system in harmonic coordinates** on `U`, for the orbit
metric `γ`, its inverse `ι` and the Hansen potentials `Y = (Z_M, Z_J, χ)`:
`Ric_γ = T` as `ι^{ab}∂_a∂_b γ_ij = Q_ij(γ, ι, ∂γ) - 2T_ij`, and `Δ_γ Y = 2λY`. -/
structure EinsteinErnstHarmonic (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (U : Set R3)
    (γ ι : Fin 3 → Fin 3 → R3 → ℝ) (Y : Fin 3 → R3 → ℝ) : Prop where
  smooth_γ : ∀ i j, ContDiffOn ℝ ∞ (γ i j) U
  smooth_ι : ∀ i j, ContDiffOn ℝ ∞ (ι i j) U
  smooth_Y : ∀ c, ContDiffOn ℝ ∞ (Y c) U
  inv_right : ∀ x ∈ U, ∀ a c, ∑ b, γ a b x * ι b c x = kd a c
  inv_left : ∀ x ∈ U, ∀ a c, ∑ b, ι a b x * γ b c x = kd a c
  ricci : ∀ x ∈ U, ∀ i j, opA ι (γ i j) x = ricciLower Q γ ι i j x - 2 * hansenT Y i j x
  hansen : ∀ x ∈ U, ∀ c, opA ι (Y c) x = 2 * hansenLam ι Y x * Y c x

/-- The unknowns as one family. -/
def eeFam (γ ι : Fin 3 → Fin 3 → R3 → ℝ) (Y : Fin 3 → R3 → ℝ) : EEIdx → R3 → ℝ :=
  Sum.elim (fun p => γ p.1 p.2) (Sum.elim (fun p => ι p.1 p.2) Y)

section Poly

/-- Polynomial variables for the jet `(γ, ι, Y, ∂γ, ∂ι, ∂Y)`. -/
noncomputable def vI (a b : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  X (Sum.inl (Sum.inr (Sum.inl (a, b))))
noncomputable def vY (c : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  X (Sum.inl (Sum.inr (Sum.inr c)))
noncomputable def vdG (a b i : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  X (Sum.inr (Sum.inl (a, b), i))
noncomputable def vdI (a b i : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  X (Sum.inr (Sum.inr (Sum.inl (a, b)), i))
noncomputable def vdY (c i : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  X (Sum.inr (Sum.inr (Sum.inr c), i))

/-- The embedding of the lower-order Ricci atoms into the jet atoms. -/
def qmap : QIdx → EEIdx ⊕ EEIdx × Fin 3 :=
  Sum.elim (fun p => Sum.inl (Sum.inl p))
    (Sum.elim (fun p => Sum.inl (Sum.inr (Sum.inl p))) fun t => Sum.inr (Sum.inl (t.1, t.2.1), t.2.2))

noncomputable def polT (i j : Fin 3) : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  2 * (vdY 0 i * vdY 0 j + vdY 1 i * vdY 1 j - vdY 2 i * vdY 2 j)

noncomputable def polLam : MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  ∑ i, ∑ j, vI i j * polT i j

noncomputable def polG (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (a b : Fin 3) :
    MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  rename qmap (Q a b) - 2 * polT a b

noncomputable def polI (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (p c : Fin 3) :
    MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  -(∑ a, ∑ b, ∑ i, ∑ j, vI i j *
      (vdI p a i * vdG a b j * vI b c + vI p a * vdG a b j * vdI b c i)) -
    ∑ a, ∑ b, vI p a * polG Q a b * vI b c

/-- The forcing of the Einstein–Ernst system as a quasilinear system in `(γ, ι, Y)`. -/
noncomputable def eeForce (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) :
    EEIdx → MvPolynomial (EEIdx ⊕ EEIdx × Fin 3) ℝ :=
  Sum.elim (fun p => polG Q p.1 p.2) (Sum.elim (fun p => polI Q p.1 p.2) fun c => 2 * polLam * vY c)

/-- The principal coefficients `ι^{ij}`. -/
noncomputable def eeCoef : Fin 3 → Fin 3 → MvPolynomial EEIdx ℝ :=
  fun i j => X (Sum.inr (Sum.inl (i, j)))

variable {γ ι : Fin 3 → Fin 3 → R3 → ℝ} {Y : Fin 3 → R3 → ℝ} (x : R3)

theorem eval_polT (i j : Fin 3) :
    eval (fun b => qatom (eeFam γ ι Y) b x) (polT i j) = hansenT Y i j x := by
  simp [polT, vdY, hansenT, qatom, eeFam]

theorem eval_polLam : eval (fun b => qatom (eeFam γ ι Y) b x) polLam = hansenLam ι Y x := by
  simp only [polLam, map_sum, map_mul, eval_polT, hansenLam]
  simp [vI, qatom, eeFam]

theorem eval_polG (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (a b : Fin 3) :
    eval (fun b => qatom (eeFam γ ι Y) b x) (polG Q a b) =
      ricciLower Q γ ι a b x - 2 * hansenT Y a b x := by
  simp only [polG, map_sub, map_mul, eval_polT, eval_rename, ricciLower]
  have e : ((fun b => qatom (eeFam γ ι Y) b x) ∘ qmap) = Sum.elim (fun p => γ p.1 p.2 x)
      (Sum.elim (fun p => ι p.1 p.2 x) fun t => dd t.2.2 (γ t.1 t.2.1) x) := by
    funext t
    rcases t with p | p | t <;> rfl
  rw [e]
  simp

theorem eval_polI (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (p c : Fin 3) :
    eval (fun b => qatom (eeFam γ ι Y) b x) (polI Q p c) =
      -(∑ a, ∑ b, ∑ i, ∑ j, ι i j x * (dd i (ι p a) x * dd j (γ a b) x * ι b c x +
        ι p a x * dd j (γ a b) x * dd i (ι b c) x)) -
      ∑ a, ∑ b, ι p a x * (ricciLower Q γ ι a b x - 2 * hansenT Y a b x) * ι b c x := by
  simp only [polI, map_sub, map_neg, map_sum, map_mul, map_add, eval_polG]
  simp [vI, vdI, vdG, qatom, eeFam]

theorem eval_eeY (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (c : Fin 3) :
    eval (fun b => qatom (eeFam γ ι Y) b x) (eeForce Q (Sum.inr (Sum.inr c))) =
      2 * hansenLam ι Y x * Y c x := by
  simp only [eeForce, Sum.elim_inr, map_mul, eval_polLam]
  simp [vY, qatom, eeFam]

omit x in
theorem qcoef_eeCoef : qcoef eeCoef (eeFam γ ι Y) = ι := by
  funext i j y
  simp [qcoef, eeCoef, eeFam]

end Poly

/-! ### Analyticity of stationary vacuum fields -/

/-- **Müller zum Hagen analyticity of stationary vacuum fields.** A smooth solution of the
stationary Einstein–Ernst system in harmonic coordinates near the origin with `γ(0) = I` is
real-analytic at the origin: the metric, its inverse and the Hansen potentials. -/
theorem muller_zum_hagen_einstein_ernst {Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ} {U : Set R3}
    (hU : IsOpen U) (h0 : (0 : R3) ∈ U) {γ ι : Fin 3 → Fin 3 → R3 → ℝ} {Y : Fin 3 → R3 → ℝ}
    (hEE : EinsteinErnstHarmonic Q U γ ι Y) (hγ0 : ∀ i j, γ i j 0 = kd i j) :
    (∀ i j, AnalyticAt ℝ (γ i j) 0) ∧ (∀ i j, AnalyticAt ℝ (ι i j) 0) ∧
      ∀ c, AnalyticAt ℝ (Y c) 0 := by
  set u := eeFam γ ι Y with hu
  have hus : ∀ β, ContDiffOn ℝ ∞ (u β) U := by
    rintro (p | p | c)
    · exact hEE.smooth_γ p.1 p.2
    · exact hEE.smooth_ι p.1 p.2
    · exact hEE.smooth_Y c
  obtain ⟨R₁, hR₁, v, hv, hEq, hsub⟩ := exists_smooth_extension_family hU hus h0
  set G : Fin 3 → Fin 3 → R3 → ℝ := fun a b => v (Sum.inl (a, b)) with hG
  set I : Fin 3 → Fin 3 → R3 → ℝ := fun a b => v (Sum.inr (Sum.inl (a, b))) with hI
  set W : Fin 3 → R3 → ℝ := fun c => v (Sum.inr (Sum.inr c)) with hW
  have hvG : v = eeFam G I W := by
    funext β
    rcases β with p | p | c <;> rfl
  set B₁ := ball (0 : R3) R₁ with hB₁
  have h0B : (0 : R3) ∈ B₁ := mem_ball_self hR₁
  -- agreement with the extension on `B₁`
  have eG : ∀ a b, Set.EqOn (G a b) (γ a b) B₁ := fun a b => hEq (Sum.inl (a, b))
  have eI : ∀ a b, Set.EqOn (I a b) (ι a b) B₁ := fun a b => hEq (Sum.inr (Sum.inl (a, b)))
  have eW : ∀ c, Set.EqOn (W c) (Y c) B₁ := fun c => hEq (Sum.inr (Sum.inr c))
  have dG : ∀ a b i, Set.EqOn (dd i (G a b)) (dd i (γ a b)) B₁ := fun a b i =>
    eqOn_dd isOpen_ball (eG a b) i
  have dW : ∀ c i, Set.EqOn (dd i (W c)) (dd i (Y c)) B₁ := fun c i =>
    eqOn_dd isOpen_ball (eW c) i
  have ddG : ∀ a b i j, Set.EqOn (dd i (dd j (G a b))) (dd i (dd j (γ a b))) B₁ :=
    fun a b i j => eqOn_dd isOpen_ball (dG a b j) i
  have ddW : ∀ c i j, Set.EqOn (dd i (dd j (W c))) (dd i (dd j (Y c))) B₁ :=
    fun c i j => eqOn_dd isOpen_ball (dW c j) i
  have hT : ∀ x ∈ B₁, ∀ i j, hansenT W i j x = hansenT Y i j x := by
    intro x hx i j
    simp only [hansenT, dW _ _ hx]
  have hLam : ∀ x ∈ B₁, hansenLam I W x = hansenLam ι Y x := by
    intro x hx
    simp only [hansenLam, hT x hx, eI _ _ hx]
  have hRic : ∀ x ∈ B₁, ∀ i j, ricciLower Q G I i j x = ricciLower Q γ ι i j x := by
    intro x hx i j
    unfold ricciLower
    have e : (Sum.elim (fun p => G p.1 p.2 x)
        (Sum.elim (fun p => I p.1 p.2 x) fun t => dd t.2.2 (G t.1 t.2.1) x) : QIdx → ℝ) =
        Sum.elim (fun p => γ p.1 p.2 x)
          (Sum.elim (fun p => ι p.1 p.2 x) fun t => dd t.2.2 (γ t.1 t.2.1) x) := by
      funext t
      rcases t with p | p | t
      · exact eG _ _ hx
      · exact eI _ _ hx
      · exact dG _ _ _ hx
    rw [e]
  have hopG : ∀ x ∈ B₁, ∀ a b, opA I (G a b) x = opA ι (γ a b) x := by
    intro x hx a b
    unfold opA
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eI i j hx, ddG a b i j hx]
  have hopW : ∀ x ∈ B₁, ∀ c, opA I (W c) x = opA ι (Y c) x := by
    intro x hx c
    unfold opA
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eI i j hx, ddW c i j hx]
  -- the system for the globally smooth extension on `B₁`
  have hsG : ∀ a b, ContDiff ℝ ∞ (G a b) := fun a b => hv _
  have hsI : ∀ a b, ContDiff ℝ ∞ (I a b) := fun a b => hv _
  have hr : ∀ x ∈ B₁, ∀ a c, ∑ b, G a b x * I b c x = kd a c := by
    intro x hx a c
    simp only [eG _ _ hx, eI _ _ hx]
    exact hEE.inv_right x (hsub hx) a c
  have hl : ∀ x ∈ B₁, ∀ a c, ∑ b, I a b x * G b c x = kd a c := by
    intro x hx a c
    simp only [eG _ _ hx, eI _ _ hx]
    exact hEE.inv_left x (hsub hx) a c
  have hricG : ∀ x ∈ B₁, ∀ i j, opA I (G i j) x =
      ricciLower Q G I i j x - 2 * hansenT W i j x := by
    intro x hx i j
    rw [hopG x hx, hEE.ricci x (hsub hx), hRic x hx, hT x hx]
  have hhanW : ∀ x ∈ B₁, ∀ c, opA I (W c) x = 2 * hansenLam I W x * W c x := by
    intro x hx c
    rw [hopW x hx, hEE.hansen x (hsub hx), hLam x hx, eW c hx]
  -- `ι(0) = I`, hence ellipticity near the origin
  have hG0 : ∀ a b, G a b 0 = kd a b := fun a b => (eG a b h0B).trans (hγ0 a b)
  have hI0 : ∀ a c, I a c 0 = kd a c := by
    intro a c
    have h := hr 0 h0B a c
    simpa [hG0, kd] using h
  set Φ : R3 → ℝ := fun x => ∑ i, ∑ j, (I i j x - kd i j) ^ 2 with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hsI i j).continuous.sub continuous_const).pow 2
  have hΦ0 : Φ 0 < (1 / 2) ^ 2 := by
    simp only [hΦ, hI0, sub_self]
    norm_num
  obtain ⟨r, hr0, hrΦ⟩ := Metric.eventually_nhds_iff_ball.mp
    (hΦc.continuousAt.eventually_lt continuousAt_const hΦ0)
  set r' := min r R₁ with hr'
  have hr'0 : 0 < r' := lt_min hr0 hR₁
  have hball : ∀ x ∈ ball (0 : R3) r', x ∈ B₁ ∧ x ∈ ball (0 : R3) r := fun x hx =>
    ⟨ball_subset_ball (min_le_right _ _) hx, ball_subset_ball (min_le_left _ _) hx⟩
  -- the quasilinear system
  have heq : ∀ x ∈ ball (0 : R3) r', ∀ β,
      opA (qcoef eeCoef v) (v β) x = qforce (eeForce Q) v β x := by
    intro x hx β
    have hx1 := (hball x hx).1
    rw [hvG, qcoef_eeCoef]
    rcases β with ⟨a, b⟩ | ⟨p, c⟩ | c
    · show opA I (G a b) x = eval (fun b => qatom (eeFam G I W) b x) (polG Q a b)
      rw [eval_polG, hricG x hx1]
    · show opA I (I p c) x = eval (fun b => qatom (eeFam G I W) b x) (polI Q p c)
      rw [eval_polI, opA_inv_eq isOpen_ball hsG hsI hr hl hx1 p c]
      simp only [hricG x hx1]
    · rw [show qforce (eeForce Q) (eeFam G I W) (Sum.inr (Sum.inr c)) x =
        eval (fun b => qatom (eeFam G I W) b x) (eeForce Q (Sum.inr (Sum.inr c))) from rfl,
        eval_eeY]
      exact hhanW x hx1 c
  have hcl : ∀ x ∈ ball (0 : R3) r', CloseToId (qcoef eeCoef v) (1 / 2) x := by
    intro x hx
    rw [hvG, qcoef_eeCoef]
    exact (hrΦ x (hball x hx).2).le
  have han := analyticOnNhd_of_quasilinear_elliptic_family (by norm_num) (by norm_num) eeCoef
    (eeForce Q) isOpen_ball (fun β => (hv β).contDiffOn) heq hcl
  have hA : ∀ β, AnalyticAt ℝ (u β) 0 := fun β =>
    (han β 0 (mem_ball_self hr'0)).congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0B) (hEq β))
  exact ⟨fun i j => hA (Sum.inl (i, j)), fun i j => hA (Sum.inr (Sum.inl (i, j))),
    fun c => hA (Sum.inr (Sum.inr c))⟩

/-- **Smooth stationary vacuum ends have moments of factorial class.** The rescaled STF Taylor
tensors of the Hansen mass and current potentials of a smooth solution of the Einstein–Ernst
system in harmonic coordinates with `γ(0) = I` (read in the coordinate chart) satisfy `(1.6)`. -/
theorem factorialClass_of_smooth_einstein_ernst {Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ}
    {U : Set R3} (hU : IsOpen U) (h0 : (0 : R3) ∈ U) {γ ι : Fin 3 → Fin 3 → R3 → ℝ}
    {Y : Fin 3 → R3 → ℝ} (hEE : EinsteinErnstHarmonic Q U γ ι Y)
    (hγ0 : ∀ i j, γ i j 0 = kd i j) {ρ : ℝ} (hρ : 0 < ρ) {M J : (n : ℕ) → Tensor n}
    (hM : ∀ n, stfProj n (taylorTensor n (Y 0 ∘ eqv.symm)) = ρ ^ (n + 1) • M n)
    (hJ : ∀ n, stfProj n (taylorTensor n (Y 1 ∘ eqv.symm)) = ρ ^ (n + 1) • J n) :
    FactorialClass M ∧ FactorialClass J := by
  obtain ⟨-, -, hY⟩ := muller_zum_hagen_einstein_ernst hU h0 hEE hγ0
  have hc : ∀ c, AnalyticAt ℝ (Y c ∘ eqv.symm) 0 := fun c =>
    (hY c).comp_of_eq ((eqv.symm : (Fin 3 → ℝ) →L[ℝ] R3).analyticAt 0) (by simp)
  exact ⟨factorialClass_of_analyticAt (hc 0) hρ hM, factorialClass_of_analyticAt (hc 1) hρ hJ⟩

/-! ### Non-vacuity -/

/-- **The Einstein–Ernst hypotheses are satisfiable**: the flat orbit metric with constant Hansen
potentials `(Z_M, Z_J, χ) = (0, 0, 1/2)` (Minkowski space). -/
theorem einstein_ernst_minkowski_witness :
    ∃ (Q : Fin 3 → Fin 3 → MvPolynomial QIdx ℝ) (γ ι : Fin 3 → Fin 3 → R3 → ℝ)
      (Y : Fin 3 → R3 → ℝ), EinsteinErnstHarmonic Q Set.univ γ ι Y ∧
      (∀ i j, γ i j 0 = kd i j) ∧ Y 2 0 = 1 / 2 := by
  refine ⟨fun _ _ => 0, fun i j _ => kd i j, fun i j _ => kd i j,
    fun c _ => if c = 2 then 1 / 2 else 0, ⟨fun i j => contDiffOn_const,
      fun i j => contDiffOn_const, fun c => contDiffOn_const,
      fun x _ a c => sum_kd_mul a (fun b => kd b c), fun x _ a c => sum_kd_mul a (fun b => kd b c),
      fun x _ i j => ?_, fun x _ c => ?_⟩, fun i j => rfl, by simp⟩
  · simp [opA, ricciLower, hansenT, dd_const]
  · simp [opA, hansenLam, hansenT, dd_const]

/-- The Schwarzschild mass potential in the radial gauge, `u = m / (1 - m²|x|²)`. -/
noncomputable def schwPot (m : ℝ) (x : R3) : ℝ := m / (1 - m ^ 2 * ‖x‖ ^ 2)

/-- The radius `1 / (|m| + 1)` of a ball on which `1 - m²|x|² > 0`. -/
noncomputable def schwRad (m : ℝ) : ℝ := 1 / (|m| + 1)

theorem schwRad_pos (m : ℝ) : 0 < schwRad m := by unfold schwRad; positivity

theorem schw_denom_pos (m : ℝ) {x : R3} (hx : x ∈ ball (0 : R3) (schwRad m)) :
    0 < 1 - m ^ 2 * ‖x‖ ^ 2 := by
  rw [mem_ball_zero_iff, schwRad] at hx
  have h1 : 0 < |m| + 1 := by positivity
  have hn : ‖x‖ * (|m| + 1) < 1 := by rwa [lt_div_iff₀ h1] at hx
  have hm : |m| * ‖x‖ < 1 := by nlinarith [norm_nonneg x, abs_nonneg m]
  have e : m ^ 2 * ‖x‖ ^ 2 = (|m| * ‖x‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [e]
  nlinarith [mul_nonneg (abs_nonneg m) (norm_nonneg x)]

theorem hasFDerivAt_schwDenom (m : ℝ) (x : R3) :
    HasFDerivAt (fun y : R3 => 1 - m ^ 2 * ‖y‖ ^ 2) (-(m ^ 2 • (2 • innerSL ℝ x))) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m ^ 2)).const_sub 1

theorem dd_linear_coord (c : ℝ) (i k : Fin 3) (x : R3) :
    dd i (fun z : R3 => c * z k) x = c * kd i k := by
  have h := dd_coord 0 c i k x
  simpa using h

theorem contDiffOn_schwPot (m : ℝ) : ContDiffOn ℝ ∞ (schwPot m) (ball (0 : R3) (schwRad m)) :=
  contDiffOn_const.div ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffOn)
    fun _ hx => (schw_denom_pos m hx).ne'

theorem dd_schwPot (m : ℝ) (i : Fin 3) {y : R3} (hy : y ∈ ball (0 : R3) (schwRad m)) :
    dd i (schwPot m) y = 2 * m * y i * schwPot m y ^ 2 := by
  have hg := schw_denom_pos m hy
  have hd := ((hasDerivAt_inv hg.ne').comp_hasFDerivAt y (hasFDerivAt_schwDenom m y)).const_mul m
  have e : schwPot m = fun z => m * ((fun t : ℝ => t⁻¹) ∘ fun y : R3 => 1 - m ^ 2 * ‖y‖ ^ 2) z := by
    funext z
    simp [schwPot, div_eq_mul_inv]
  rw [dd, e, hd.fderiv]
  simp [ev, EuclideanSpace.inner_single_right]
  field_simp

/-- **The Schwarzschild potential solves `Δu = 8u³ - 2mu²`** on its ball. -/
theorem lapl_schwPot (m : ℝ) {x : R3} (hx : x ∈ ball (0 : R3) (schwRad m)) :
    lapl (schwPot m) x = 8 * schwPot m x ^ 3 - 2 * m * schwPot m x ^ 2 := by
  have hg := schw_denom_pos m hx
  have hsm := contDiffOn_schwPot m
  have hdu : DifferentiableAt ℝ (schwPot m) x :=
    (hsm.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have h2 : ∀ i, dd i (dd i (schwPot m)) x =
      8 * m ^ 2 * x i ^ 2 * schwPot m x ^ 3 + 2 * m * schwPot m x ^ 2 := by
    intro i
    rw [eqOn_dd isOpen_ball (fun y hy => dd_schwPot m i hy) i hx]
    have hl : DifferentiableAt ℝ (fun z : R3 => 2 * m * z i) x :=
      (contDiff_const.mul (contDiff_coord i)).differentiable (by simp) x
    have hsq : (fun y => schwPot m y ^ 2) = fun y => schwPot m y * schwPot m y := by
      funext y; ring
    rw [dd_mul (f := fun z : R3 => 2 * m * z i) (g := fun y => schwPot m y ^ 2) hl
      (by rw [hsq]; exact hdu.mul hdu), hsq, dd_mul hdu hdu, dd_schwPot m i hx,
      dd_linear_coord]
    simp only [kd, ↓reduceIte]
    ring
  have hug : schwPot m x * (1 - m ^ 2 * ‖x‖ ^ 2) = m := div_mul_cancel₀ m hg.ne'
  have hn := EuclideanSpace.real_norm_sq_eq x
  unfold lapl
  simp only [h2, Fin.sum_univ_three] at hn ⊢
  linear_combination (-8 * schwPot m x ^ 2) * hug + (-8 * m ^ 2 * schwPot m x ^ 3) * hn

/-- **Schwarzschild witness for the quasilinear converse.** The radial-gauge Schwarzschild mass
potential `u = m / (1 - m²|x|²)` is smooth on its ball and solves the nonlinear equation
`Δu = 8u³ - 2mu²`; the quasilinear analyticity theorem makes it real-analytic there, and its
moments in the coordinate chart (with `ρ = 1`) are of factorial class with monopole `m`. -/
theorem schwarzschild_potential_witness (m : ℝ) :
    ContDiffOn ℝ ∞ (schwPot m) (ball (0 : R3) (schwRad m)) ∧
      (∀ x ∈ ball (0 : R3) (schwRad m),
        lapl (schwPot m) x = 8 * schwPot m x ^ 3 - 2 * m * schwPot m x ^ 2) ∧
      AnalyticOnNhd ℝ (schwPot m) (ball (0 : R3) (schwRad m)) ∧
      ∃ M : (n : ℕ) → Tensor n,
        (∀ n, stfProj n (taylorTensor n (schwPot m ∘ eqv.symm)) = (1 : ℝ) ^ (n + 1) • M n) ∧
        M 0 Fin.elim0 = m ∧ FactorialClass M := by
  have hsm := contDiffOn_schwPot m
  have hlap : ∀ x ∈ ball (0 : R3) (schwRad m),
      lapl (schwPot m) x = 8 * schwPot m x ^ 3 - 2 * m * schwPot m x ^ 2 :=
    fun x hx => lapl_schwPot m hx
  -- the quasilinear theorem with `a = I` and forcing `8u³ - 2mu²`
  set A : Fin 3 → Fin 3 → MvPolynomial Unit ℝ := fun i j => C (kd i j) with hA
  set F : Unit → MvPolynomial (Unit ⊕ Unit × Fin 3) ℝ :=
    fun _ => 8 * X (Sum.inl ()) ^ 3 - 2 * C m * X (Sum.inl ()) ^ 2 with hF
  have hqc : qcoef A (fun _ => schwPot m) = kdA := by
    funext i j y
    simp [qcoef, hA, kdA]
  have han := analyticOnNhd_of_quasilinear_elliptic_family (ε := 1 / 2) (by norm_num)
    (by norm_num) A F isOpen_ball (u := fun _ => schwPot m) (fun _ => hsm)
    (fun x hx _ => by
      rw [hqc, opA_kdA, hlap x hx]
      simp [qforce, qatom, hF])
    (fun x _ => by
      rw [hqc]
      simp [CloseToId, kdA]) ()
  have hA0 : AnalyticAt ℝ (schwPot m ∘ eqv.symm) 0 :=
    (han 0 (mem_ball_self (schwRad_pos m))).comp_of_eq
      ((eqv.symm : (Fin 3 → ℝ) →L[ℝ] R3).analyticAt 0) (by simp)
  refine ⟨hsm, hlap, han, fun n => stfProj n (taylorTensor n (schwPot m ∘ eqv.symm)),
    fun n => by simp, ?_, factorialClass_of_analyticAt hA0 one_pos fun n => by simp⟩
  have hst : stfProj 0 (taylorTensor 0 (schwPot m ∘ eqv.symm)) =
      taylorTensor 0 (schwPot m ∘ eqv.symm) :=
    stfProj_of_mem ⟨fun _ _ => congrArg _ (Subsingleton.elim _ _), fun _ p => Fin.elim0 p⟩
  show stfProj 0 (taylorTensor 0 (schwPot m ∘ eqv.symm)) Fin.elim0 = m
  rw [hst]
  simp [taylorTensor, schwPot]

end StationaryEnds.Elliptic
