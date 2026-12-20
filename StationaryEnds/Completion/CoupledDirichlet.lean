module

public import StationaryEnds.Completion.FormulaEstimates

/-!
# Coupled contraction with actual boundary values

A polynomially bounded system with potential outputs of order zero and
auxiliary outputs of order one has an analytic solution for small traces.
The solution is unique even among finite-regularity competitors. The only
linear solver used is the Green operator proved on the three-ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


/-- Size and difference bounds of the linear Dirichlet map on a scale. -/
structure LinearEstimate (s : Scale) (P : ℝ) : Prop where
  one : 1 ≤ P
  maps : ∀ f b : Scalar, ∀ A H : ℝ, Bound s 0 A f → 0 ≤ H →
    traceNorm s.exponent b ≤ ENNReal.ofReal H →
    Bound s 2 (P * (H+A)) ((greenSolver s.pos s.lt).sol f b)

variable {s : Scale} {P : ℝ} {f g b : Scalar} {μ : ℝ}

theorem LinearEstimate.mono {Q : ℝ} (hp : LinearEstimate s P) (h : P ≤ Q) :
    LinearEstimate s Q :=
  ⟨hp.one.trans h, fun f b A H hf hH hb => (hp.maps f b A H hf hH hb).mono
    (mul_le_mul_of_nonneg_right h (add_nonneg hH hf.nonneg))⟩

theorem LinearEstimate.sub (hp : LinearEstimate s P) {A C H : ℝ}
    (hf : Bound s 0 A f) (hg : Bound s 0 A g) (hfg : Bound s 0 C (f-g))
    (hb : traceNorm s.exponent b ≤ ENNReal.ofReal H) :
    Bound s 2 (P*C) ((greenSolver s.pos s.lt).sol f b - (greenSolver s.pos s.lt).sol g b) := by
  have hz : traceNorm s.exponent (fun _ => 0) ≤ ENNReal.ofReal 0 := by
    rw [traceNorm_zero, ENNReal.ofReal_zero]
  have h := hp.maps _ _ _ 0 hfg le_rfl hz
  rw [zero_add] at h
  exact h.congr (((greenSolver s.pos s.lt).sol_sub
    (hf.finite.trans_lt ENNReal.ofReal_lt_top).ne (hg.finite.trans_lt ENNReal.ofReal_lt_top).ne
    (hb.trans_lt ENNReal.ofReal_lt_top).ne).mono ball_subset_closedBall)

theorem finite_linear (lo : 0 < μ) (hi : μ < 1) :
    LinearEstimate (.finite lo hi) (greenSolver lo hi).C₀ := by
  let S := greenSolver lo hi
  refine ⟨S.one_le_C₀, ?_⟩
  intro f b A H hf hH hb
  have hf' := (hf.finite.trans_lt ENNReal.ofReal_lt_top).ne
  have hb' := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have h0 := zero_le_one.trans S.one_le_C₀
  have ha := hf.nonneg
  refine ⟨mul_nonneg h0 (add_nonneg hH ha), ?_, ?_⟩
  · change ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) (S.sol f b) B
    rw [Nat.cast_ofNat]
    exact (S.solves _ _ hf' hb').regular
  exact (S.schauder _ _ hf' hb').trans ((mul_le_mul' le_rfl (add_le_add hb hf.size)).trans_eq
    (by rw [← ENNReal.ofReal_add hH ha, ← ENNReal.ofReal_mul h0]))

theorem linear_estimates (lo : 0 < μ) (hi : μ < 1) :
    ∃ P D₀ : ℝ, 1 ≤ D₀ ∧ LinearEstimate (.finite lo hi) P ∧
      ∀ D : ℝ, D₀ ≤ D → ∀ hD : 1 ≤ D, LinearEstimate (.nested lo hi hD) P := by
  let S := greenSolver lo hi
  obtain ⟨D₀, C, hD₀, hC, h⟩ := xNorm_apriori lo hi S
  refine ⟨max S.C₀ C, D₀, hD₀, (finite_linear lo hi).mono (le_max_left _ _),
    fun D hd hD => ⟨S.one_le_C₀.trans (le_max_left _ _), ?_⟩⟩
  intro f b A H hf hH hb
  have hf' := (hf.finite.trans_lt ENNReal.ofReal_lt_top).ne
  have hb' := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have ha := hf.nonneg
  have h0 : 0 ≤ max S.C₀ C := hC.le.trans (le_max_right _ _)
  refine ⟨mul_nonneg h0 (add_nonneg hH ha), S.smooth _ _ hf' hb' hf.regular, ?_⟩
  refine (h D hd f b hf.regular hf' hb').trans ?_
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_add hH ha]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (add_le_add hb hf.size)

variable {α β : Type}

/-- Potential components are solved by the Dirichlet map. Auxiliary
metric variables and reciprocal corrections have one derivative. -/
def level : α ⊕ β → ℕ
  | .inl _ => 2
  | .inr _ => 1

def output : α ⊕ β → ℕ
  | .inl _ => 0
  | .inr _ => 1

abbrev System (α β : Type) := α ⊕ β → Formula (α ⊕ β)

def Equations (F : System α β) (b : Fields α) (U : Fields (α ⊕ β)) : Prop :=
  (∀ i, SolvesDirichlet (U (.inl i)) (F (.inl i) U) (b i)) ∧
    ∀ i, EqOn (F (.inr i) U) (U (.inr i)) B

noncomputable def iterateMap (s : Scale) (F : System α β) (b : Fields α)
    (U : Fields (α ⊕ β)) : Fields (α ⊕ β)
  | .inl i => (greenSolver s.pos s.lt).sol (F (.inl i) U) (b i)
  | .inr i => F (.inr i) U

variable {δ K H : ℝ} {F : System α β} {bc : Fields α} {U V : Fields (α ⊕ β)}

/-- The common small-ball arithmetic for the coupled system. -/
structure Radius (P K δ H : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  trace : 0 < H
  maps : P * (H + K * δ^2) ≤ δ
  contracts : P * (K * δ) ≤ 1 / 2

theorem choose_radius (hP : 1 ≤ P) (hK : 0 ≤ K) :
    ∃ δ H, Radius P K δ H := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  let d := 1 / (2 * P * K + 1)
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ 1 := by
    unfold d
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hc : P * (K * d) ≤ 1 / 2 := by
    unfold d
    rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨d, d/(2*P), hd, he, by positivity, ?_, hc⟩
  rw [show P * (d / (2*P) + K*d^2) = d/2 + P*(K*d)*d by field_simp]
  linarith [mul_le_mul_of_nonneg_right hc hd.le]

structure Data (s : Scale) (F : System α β) (b : Fields α) (P K δ H : ℝ) : Prop where
  linear : LinearEstimate s P
  radius : Radius P K δ H
  est : ∀ i, EstimateWith level (output i) 2 (F i) K
  trace : ∀ i, traceNorm s.exponent (b i) ≤ ENNReal.ofReal H

namespace Data

theorem map (h : Data s F bc P K δ H) (hu : InBall s level δ U) :
    InBall s level δ (iterateMap s F bc U) := by
  intro i
  have hu' := (h.est i).size s δ h.radius.pos h.radius.le U hu
  cases i with
  | inl i =>
    exact (h.linear.maps _ _ _ H hu' h.radius.trace.le (h.trace i)).mono h.radius.maps
  | inr i =>
    refine hu'.mono (le_trans ?_ h.radius.maps)
    have h0 := h.radius.trace
    have hk := (h.est (.inr i)).nn
    exact (le_add_of_nonneg_left h0.le).trans (le_mul_of_one_le_left (by positivity) h.linear.one)

theorem contraction (h : Data s F bc P K δ H) : Contracts s level δ (iterateMap s F bc) := by
  intro U V hu hv r hr hd i
  have h1 := (h.est i).diff s δ h.radius.pos h.radius.le U V hu hv r hr hd
  simp only [show (2:ℕ)-1 = 1 by rfl, pow_one] at h1
  have hc : P * (K * δ * r) ≤ r / 2 := by
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right h.radius.contracts hr]
  cases i with
  | inl i =>
    exact (h.linear.sub ((h.est (.inl i)).size s δ h.radius.pos h.radius.le U hu)
      ((h.est (.inl i)).size s δ h.radius.pos h.radius.le V hv) h1 (h.trace i)).mono hc
  | inr i => exact h1.mono ((le_mul_of_one_le_left h1.nonneg h.linear.one).trans hc)

theorem component (h : Data s F bc P K δ H) (hu : InBall s level δ U) (i : α) :
    SolvesDirichlet (iterateMap s F bc U (.inl i)) (F (.inl i) U) (bc i) :=
  (greenSolver s.pos s.lt).solves _ _
    (((h.est (.inl i)).size s δ h.radius.pos h.radius.le _ hu).finite.trans_lt
      ENNReal.ofReal_lt_top).ne ((h.trace i).trans_lt ENNReal.ofReal_lt_top).ne

theorem fixed_of_equations (h : Data s F bc P K δ H) (hu : InBall s level δ U)
    (he : Equations F bc U) : Agree (iterateMap s F bc U) U := by
  rintro (i|i)
  · exact ((h.component hu i).unique (he.1 i)).mono ball_subset_closedBall
  · exact he.2 i

theorem unique (h : Data s F bc P K δ H) (hu : InBall s level δ U)
    (hv : InBall s level δ V) (he : Equations F bc U) (he' : Equations F bc V) :
    Agree U V :=
  h.contraction.unique h.radius.pos hu hv (h.fixed_of_equations hu he)
    (h.fixed_of_equations hv he')

theorem congr (h : Data s F bc P K δ H) (hu : InBall s level δ U)
    (hv : InBall s level δ V) (he : Agree U V) (i : α ⊕ β) :
    EqOn (F i U) (F i V) B := by
  have h0 : InBall s level 0 (U-V) :=
    (InBall.zero _ _ le_rfl).congr fun j x hx => sub_eq_zero.mpr (he j hx)
  have hd := (h.est i).diff s δ h.radius.pos h.radius.le _ _ hu hv _ le_rfl h0
  rw [mul_zero] at hd
  exact Scale.eq_of_zero (s := s) (j := output i)
    (le_antisymm (by simpa only [ENNReal.ofReal_zero] using hd.size) zero_le)

/-- Taking the actual Dirichlet iterate as the representative supplies
continuity and the prescribed trace in addition to the interior equation. -/
theorem solve (h : Data s F bc P K δ H) :
    ∃ U, InBall s level δ U ∧ Equations F bc U := by
  obtain ⟨V, hv, he, -⟩ := fixed_point h.radius.pos (fun _ => h.map) h.contraction
  let U := iterateMap s F bc V
  have hu : InBall s level δ U := h.map hv
  have hF := h.congr hv hu he.symm
  refine ⟨U, hu, (fun i => ?_), fun i => ?_⟩
  · have h1 := h.component hv i
    exact ⟨h1.regular, h1.continuous, h1.lapl_eq.trans (hF (.inl i)), h1.trace⟩
  · exact (hF (.inr i)).symm

end Data

def AnalyticFields {ι : Type} (U : Fields ι) : Prop :=
  ∀ i, AnalyticOnNhd ℝ (U i) (ball 0 (1/2))

theorem Agree.analytic {ι : Type} {U V : Fields ι} (he : Agree U V)
    (hv : AnalyticFields V) : AnalyticFields U :=
  fun i => (hv i).congr isOpen_ball ((he i).symm.mono (ball_subset_ball (by norm_num)))

/-- Coupled Dirichlet theory. Every component of the nested solution is analytic,
and even a finite-regularity solution with the same trace coincides with it. -/
theorem coupled_dirichlet [Fintype α] [Fintype β] (lo : 0 < μ) (hi : μ < 1)
    (hF : ∀ i, Estimate level (output i) 2 (F i)) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ b : Fields α,
      (∀ i, traceNorm μ (b i) ≤ ENNReal.ofReal H) →
      ∃ U, InBall (.finite lo hi) level δ U ∧ Equations F b U ∧ AnalyticFields U ∧
        ∀ V, InBall (.finite lo hi) level δ V → Equations F b V →
          Agree V U ∧ AnalyticFields V := by
  obtain ⟨P,D,hD,hL,hX⟩ := linear_estimates lo hi
  obtain ⟨K,hK,hE⟩ := common_estimate hF
  obtain ⟨δ,H,h⟩ := choose_radius hL.one hK
  refine ⟨δ,H,h.pos,h.trace, fun b hb => ?_⟩
  have hx : Data (.nested lo hi hD) F b P K δ H := ⟨hX _ le_rfl hD,h,hE,hb⟩
  have hc : Data (.finite lo hi) F b P K δ H := ⟨hL,h,hE,hb⟩
  obtain ⟨U,hu,he⟩ := hx.solve
  have hf : InBall (.finite lo hi) level δ U := hu.finite
  have ha : AnalyticFields U := fun i =>
    analyticOnNhd_of_xNorm (μ := μ) (j := level i) (zero_lt_one.trans_le hD)
      h.pos.le (hu i).regular (hu i).size
  refine ⟨U,hf,he,ha,fun V hv hev => ?_⟩
  have h' := hc.unique hv hf hev he
  exact ⟨h', h'.analytic ha⟩

/-- A physical field is an admissible extension of its own trace. Thus
smallness of the finite norms alone suffices for analytic completion. -/
theorem analytic_of_small [Fintype α] [Fintype β] (lo : 0 < μ) (hi : μ < 1)
    (hF : ∀ i, Estimate level (output i) 2 (F i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U, InBall (.finite lo hi) level δ U →
      ∀ b, Equations F b U → AnalyticFields U := by
  obtain ⟨δ,H,hδ,hH,h⟩ := coupled_dirichlet lo hi hF
  refine ⟨min δ H, lt_min hδ hH, fun U hu b he => ?_⟩
  have hb : ∀ i, traceNorm μ (b i) ≤ ENNReal.ofReal H := by
    intro i
    have e := he.1 i
    exact (traceNorm_le e.regular e.continuous e.trace).trans
      (((hu (.inl i)).mono (min_le_right _ _)).size)
  obtain ⟨V, -, -, -, hv⟩ := h b hb
  exact (hv U (hu.mono (min_le_left _ _)) he).2

end StationaryEnds.Completion.Coupled
