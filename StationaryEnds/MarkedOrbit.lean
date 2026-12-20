module

public import StationaryEnds.SectionChange
public import StationaryEnds.Theorem1Classification

/-!
# The marked radial chart and the stationary spacetime germ

The compact solution determines the actual physical lapse, twist potential,
orbit metric and twist two-form by Kelvin inversion. Its shift is any smooth
primitive of that two-form on an exterior. The origin and orthonormal frame
are fixed by the radial coordinates. An arbitrary choice of time section is
allowed. The forward implication uses moment uniqueness and a global shift
primitive on the common exterior.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix CoordinateHansen SectionChange XSpace
open scoped ContDiff

noncomputable section

abbrev Moments := (n : ℕ) → Tensor n
abbrev Twist := E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ

/-- Compact analytic radial data for the orbit germ in a chosen frame. -/
structure Orbit where
  r : ℝ
  hr : 0 < r
  g : Metric
  M : Space → ℝ
  J : Space → ℝ
  sol : IsRadialEESolution r g M J

namespace Orbit

def mass (P : Orbit) : Moments := ghMoment P.g (fun x => (P.g x)⁻¹) P.M
def current (P : Orbit) : Moments := ghMoment P.g (fun x => (P.g x)⁻¹) P.J

def V (P : Orbit) := ernstVf (kelvinErnstY P.M P.J)
def W (P : Orbit) := ernstOmegaf (kelvinErnstY P.M P.J)
def γ (P : Orbit) := kelvinMetric P.g
def γi (P : Orbit) := kelvinInv fun x => (P.g x)⁻¹

def twist (P : Orbit) : Twist := paperTwist P.γ P.γi P.V P.W

def metric (P : Orbit) (α : Shift) : Spacetime := stat4 P.V (shiftComp α) P.γ

theorem V_pos (P : Orbit) (x) : 0 < P.V x := ernstV_pos _ _

theorem V_eq (P : Orbit) (x) : P.V x = ernstV (kelvinPot P.M x) (kelvinPot P.J x) := by
  simp only [V, ernstVf, kelvinErnstY, ernstY, Matrix.cons_val_zero, Matrix.cons_val_one,
    sqrt_sqR_kelvin, kelvinPot]

theorem W_eq (P : Orbit) (x) : P.W x = ernstOmega (kelvinPot P.M x) (kelvinPot P.J x) := by
  simp only [W, ernstOmegaf, kelvinErnstY, ernstY, Matrix.cons_val_zero, Matrix.cons_val_one,
    sqrt_sqR_kelvin, kelvinPot]

theorem analytic_mass (P : Orbit) : AnalyticAt ℝ P.M 0 := P.sol.analyticAt_uM P.hr
theorem analytic_current (P : Orbit) : AnalyticAt ℝ P.J 0 := P.sol.analyticAt_uJ P.hr

theorem jets (P : Orbit) (n : ℕ) :
    P.mass n = stfProj n (taylorTensor n P.M) ∧
    P.current n = stfProj n (taylorTensor n P.J) := by
  have h := Theorem1.theorem1_marked_classification.2.1 _ _ _ _ P.hr P.sol
  exact ⟨(h.1 n).1, (h.1 n).2.1⟩

theorem bounds (P : Orbit) : (∀ n, P.mass n ∈ stf n) ∧ (∀ n, P.current n ∈ stf n) ∧
    FactorialClass P.mass ∧ FactorialClass P.current := by
  have h := Theorem1.theorem1_marked_classification.2.1 _ _ _ _ P.hr P.sol
  exact ⟨fun n => (h.1 n).2.2.1, fun n => (h.1 n).2.2.2, h.2⟩

theorem moments_of_germs {P Q : Orbit} (hM : P.M =ᶠ[𝓝 0] Q.M)
    (hJ : P.J =ᶠ[𝓝 0] Q.J) : P.mass = Q.mass ∧ P.current = Q.current := by
  have h {u v : Space → ℝ} (he : u =ᶠ[𝓝 0] v) (n) : taylorTensor n u = taylorTensor n v := by
    unfold taylorTensor
    have he' : u =ᶠ[𝓝[univ] 0] v := by simpa using he
    rw [← iteratedFDerivWithin_univ, he'.iteratedFDerivWithin_eq he.eq_of_nhds n,
      iteratedFDerivWithin_univ]
  constructor <;> funext n
  · rw [(P.jets n).1, (Q.jets n).1, h hM n]
  · rw [(P.jets n).2, (Q.jets n).2, h hJ n]

theorem germs_of_moments {P Q : Orbit} (hM : P.mass = Q.mass)
    (hJ : P.current = Q.current) :
    ∀ᶠ x in 𝓝 (0 : Space), P.g x = Q.g x ∧ P.M x = Q.M x ∧ P.J x = Q.J x := by
  let s := min P.r Q.r
  have hs : 0 < s := lt_min P.hr Q.hr
  have h₁ := Theorem1.isRadialEESolution_mono (min_le_left P.r Q.r) P.sol
  have h₂ := Theorem1.isRadialEESolution_mono (min_le_right P.r Q.r) Q.sol
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hs)
    (Theorem1.theorem1_marked_classification.2.2.1 _ _ _ _ _ _ _ h₁ h₂
      (congrFun hM) (congrFun hJ))

/-- The physical fields, including the sign-correct twist form, agree on a full tail. -/
theorem physical_of_moments {P Q : Orbit} (hM : P.mass = Q.mass) (hJ : P.current = Q.current) :
    ∃ R > 0, ∀ y, R < eucR y → P.γ y = Q.γ y ∧ P.V y = Q.V y ∧ P.W y = Q.W y ∧
      P.twist (WithLp.toLp 2 y) = Q.twist (WithLp.toLp 2 y) := by
  have ht := tendsto_kelvin.eventually (germs_of_moments hM hJ)
  rw [eventually_comap] at ht
  obtain ⟨r, hr⟩ := eventually_atTop.1 ht
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have htail (y) (hy : R < eucR y) := hr _ ((le_max_left r 1).trans hy.le) y rfl
  have hW (y) (hy : R < eucR y) : P.W y = Q.W y := by
    simp only [W_eq, kelvinPot, (htail y hy).2.1, (htail y hy).2.2]
  refine ⟨R, hR, fun y hy => ?_⟩
  have hγ : P.γ y = Q.γ y := by simp only [γ, kelvinMetric, (htail y hy).1]
  have hi : P.γi y = Q.γi y := by simp only [γi, kelvinInv, (htail y hy).1]
  have hv : P.V y = Q.V y := by
    simp only [V_eq, kelvinPot, (htail y hy).2.1, (htail y hy).2.2]
  have hw : P.W =ᶠ[𝓝 y] Q.W := (continuous_eucR.continuousAt.eventually (lt_mem_nhds hy)).mono hW
  refine ⟨hγ, hv, hW y hy, ?_⟩
  simp only [twist, paperTwist, paperTwistMat, hγ, hi, hv, pd_congr hw]

end Orbit

/-- A radial-gauge representative on a product tail. Neither an asymptotic
condition nor a radial normalization is imposed on the time section. -/
structure Representative where
  orbit : Orbit
  α : Shift
  R : ℝ
  pos : 0 < R
  smooth : ContDiffOn ℝ ∞ α (exterior R)
  primitive : ∀ y ∈ exterior R, ∀ u v,
    fderiv ℝ α y u v - fderiv ℝ α y v u = orbit.twist y u v

namespace Representative

def metric (A : Representative) : Spacetime := A.orbit.metric A.α

def moments (A : Representative) : Moments × Moments := (A.orbit.mass, A.orbit.current)

/-- Isometric on a common tail via a change of time section, with identity spatial action. -/
def Equivalent (A B : Representative) : Prop :=
  ∃ R > 0, ∃ f : E3 → ℝ, ContDiffOn ℝ ∞ f (exterior R) ∧
    Isometry R A.metric B.metric (change f) (change (-f))

theorem smooth_mono (A : Representative) {R : ℝ} (hr : A.R ≤ R) :
    ContDiffOn ℝ ∞ A.α (exterior R) :=
  A.smooth.mono fun _ hx => hr.trans_lt hx

theorem of_moments {A B : Representative} (h : A.moments = B.moments) : Equivalent A B := by
  obtain ⟨s, hs, he⟩ := Orbit.physical_of_moments (P := A.orbit) (Q := B.orbit)
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  let R := max s (max A.R B.R)
  have h₁ : A.R ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : B.R ≤ R := le_max_of_le_right (le_max_right _ _)
  have hr : 0 < R := hs.trans_le (le_max_left _ _)
  have ht (x) (hx : R < eucR x) := he x ((le_max_left _ _).trans_lt hx)
  refine ⟨R, hr, isometry hr.le (A.smooth_mono h₁) (B.smooth_mono h₂) ?_
    (fun x hx => (ht x hx).2.1) (fun x hx => (ht x hx).1)⟩
  intro y hy u v
  rw [A.primitive y (h₁.trans_lt hy), B.primitive y (h₂.trans_lt hy)]
  have hh : R < eucR (WithLp.ofLp y) := by
    rw [← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
    exact hy
  rw [← WithLp.toLp_ofLp 2 y, (ht _ hh).2.2.2]

end Representative

end

end StationaryEnds.Marked
