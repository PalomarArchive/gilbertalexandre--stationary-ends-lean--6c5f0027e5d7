module

public import StationaryEnds.RiemannianAppendix.AccelerationBounds
public import StationaryEnds.RiemannianAppendix.NormalChartControl

/-!
# Inverse transitions from small metric perturbations

A two-point geodesic in the lift is constructed by the contracted
Dirichlet problem. On the ball used here its acceleration is the actual
Levi-Civita acceleration. The initial velocity consequently gives the
logarithm needed in the change of variables, uniformly over all sheets.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection BoundaryEvolution
open Cut.Kernel
open scoped ContDiff

variable {g H : E3 → Bil3} {C : MetricConnection g} {ε a R δ D : ℝ} {ψ : E3 → E3}

theorem Near.mono (h : Near H ε) {ε' : ℝ} (he : ε ≤ ε') : Near H ε' :=
  fun x hx => (h x hx).mono le_rfl he

theorem Near.lower (h : Near H ε) (he : ε ≤ 1/2) {x : E3}
    (hx : x ∈ closedBall (0:E3) 10) (v : E3) : 1/2 * ‖v‖^2 ≤ H x v v := by
  have hu := quad_estimate ((h x hx).value.trans he) v
  linarith [(abs_le.mp hu).1]

theorem Near.positive (h : Near H ε) (he : ε ≤ 1/2) {x : E3}
    (hx : x ∈ closedBall (0:E3) 10) (v : E3) (hv : v ≠ 0) : 0 < H x v v :=
  lt_of_lt_of_le (by positivity) (h.lower he hx v)

theorem centers_inside : centers ⊆ closedBall (0:E3) 10 :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

theorem scaled_relation (ha : 0 < a) (g : E3 → Bil3) (R : ℝ) (ψ : E3 → E3) :
    scaledPullback g R ψ = a^2 • scaledPullback g (a*R) ψ := by
  ext x v w
  simp only [Pi.smul_apply,smul_apply,smul_eq_mul,scaledPullback_apply,mul_pow,mul_inv_rev]
  field_simp

theorem near_full (he : Threshold ε) (h : Near (scaledPullback g (a*R) ψ) ε)
    (x : E3) (hx : x ∈ centers) : Function.Injective (fderiv ℝ ψ x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra h₀
  have ht := h.positive he.2.1 (centers_inside hx) v h₀
  simp [scaledPullback_apply,hv] at ht

theorem lifted_log_eq (P : Endpoint C) (hR : 0 < R) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h))
    (x : E3) (hx : x ∈ centers) (z : E3) (hz : z ∈ region) :
    P.point (ψ x,fderiv ℝ ψ x (F.log (x,z))) = ψ z := by
  let p := (x,z)
  have hp : ‖p‖ ≤ 3 := by
    rw [Prod.norm_def]
    exact max_le (by simpa [mem_ball] using
      (mem_ball.mp hx).le.trans (by norm_num : (5:ℝ)/2 ≤ 3))
      (by simpa [mem_closedBall] using hz)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(F.curve p t,F.velocity p t)‖ ≤ 9 := by
    linarith [F.phase_bound p t ht]
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (F.velocity p)
        (-(MetricConnection.christoffel (scaledPullback g (a*R) ψ)
          (F.curve p t) (F.velocity p t) (F.velocity p t))) t :=
    (F.motion p t ht).congr_deriv (force_true (p := (F.curve p t,F.velocity p t))
      (H := scaledPullback g (a*R) ψ) (hb t ht))
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∀ v, v ≠ 0 → 0 < scaledPullback g (a*R) ψ (F.curve p t) v v :=
    h.positive he.2.1 (x := F.curve p t)
      (phase_point (p := (F.curve p t,F.velocity p t)) ((hb t ht).trans (by norm_num)))
  have hh := P.lifted_point (q := F.curve p) (v := F.velocity p) (mul_pos ha hR)
    hs (F.tangent p) hv hc
  rw [F.initial,F.initial_velocity,F.terminal] at hh
  exact hh

theorem short_lift (he : Threshold ε) (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ a/8)
    (h : Near (scaledPullback g (a*R) ψ) ε) {x : E3} (hx : x ∈ centers)
    {v : E3} (hv : scaledPullback g R ψ x v v < δ^2) : ‖v‖ ≤ 1/4 := by
  rw [scaled_relation ha, Pi.smul_apply,smul_apply,smul_apply,smul_eq_mul] at hv
  have hh := mul_le_mul_of_nonneg_left (h.lower he.2.1 (centers_inside hx) v) (sq_nonneg a)
  have hh' := pow_le_pow_left₀ hd.le hd' 2
  by_contra! hu
  have hu' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hu.le 2) (sq_nonneg a)
  nlinarith [sq_pos_of_pos ha]

def inverse (P : Endpoint C) (hR : 0 < R) (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ a/8)
    (hs : ContDiff ℝ ∞ ψ) (he : Threshold ε)
    (h : Near (scaledPullback g (a*R) ψ) ε) (F : Family (imposed he h)) :
    Transition P R δ ψ where
  τ := F.log
  smooth := F.smooth_log.contDiffOn
  full := near_full he h
  lift := lifted_log_eq P hR ha hs he h F
  inj := fun x _ => (F.injective x).injOn
  covers := by
    intro x hx v hv
    exact F.covers (by simpa [mem_ball] using (mem_ball.mp hx).le)
      (short_lift he ha hd hd' h hx hv)
  orient := fun x _ z _ => (F.orientation x z).le

def Tolerance (ε : ℝ) : Prop := Threshold ε ∧
  ∀ G : Bil3, ‖G - flatMetric‖ ≤ ε → 9/10 ≤ (gram G).det

theorem tolerance : ∃ ε, Tolerance ε := by
  obtain ⟨s,hs⟩ := threshold
  obtain ⟨d,hd,h⟩ := scalar_near gram_smooth.continuous (x := flatMetric) (by simp [gram_flat])
  let ε := min s (d/2)
  have he : 0 < ε := lt_min hs.1 (by positivity)
  have he' : ε ≤ s := min_le_left _ _
  exact ⟨ε, ⟨he,he'.trans hs.2.1,fun H hH => hs.2.2 H (hH.mono he')⟩,
    fun G hG => h G (hG.trans_lt ((min_le_right _ _).trans_lt (by linarith)))⟩

theorem determinant (he : Tolerance ε) (ha : 0 < a)
    (h : Near (scaledPullback g (a*R) ψ) ε)
    (x : E3) (hx : x ∈ centers) :
    (a^2)^3 * (9/10) ≤ (gram (scaledPullback g R ψ x)).det := by
  have hh := he.2 _ (h x (centers_inside hx)).value
  have hG (G : Bil3) : gram (a^2 • G) = a^2 • gram G := by
    ext i j
    simp [gram]
  rw [scaled_relation ha, Pi.smul_apply,hG,Matrix.det_smul,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- The lifted logarithm and all required transition estimates now follow
from two small metric derivatives and a finite higher-order bound. -/
theorem uniform_inverse (he : Tolerance ε) (k : ℕ) (D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {g : E3 → Bil3} {C : MetricConnection g} (P : Endpoint C)
      {R a δ : ℝ}, 0 < R → 0 < a → a ≤ 1 → 0 < δ → δ ≤ a/8 →
      ∀ ψ : E3 → E3, ContDiff ℝ ∞ ψ → Near (scaledPullback g (a*R) ψ) ε →
      (∀ x ∈ closedBall (0:E3) 10, JetAt (k+2) D (scaledPullback g (a*R) ψ) x) →
      ∃ L : Transition P R δ ψ, L.Control k ((a^2)^3 * (9/10)) M := by
  obtain ⟨B,hB,hb⟩ := uniform_log he.1 (k+1) D
  refine ⟨max D B, hB.trans (le_max_right _ _), ?_⟩
  intro g C P R a δ hR ha ha' hd hd' ψ hs h hj
  obtain ⟨F⟩ := exists_family he.1 h
  refine ⟨inverse P hR ha hd hd' hs he.1 h F, ?_, determinant he ha h, ?_⟩
  · intro x hx
    have h₁ := hj x (centers_inside hx)
    have hD := (norm_nonneg (scaledPullback g (a*R) ψ x)).trans h₁.value
    have h₂ := h₁.smul (a^2)
    rw [abs_of_nonneg (sq_nonneg _), ← scaled_relation ha] at h₂
    exact h₂.mono (by omega) ((mul_le_of_le_one_left hD
      (pow_le_one₀ ha.le ha')).trans (le_max_left _ _))
  · intro p hp
    have hu : p ∈ closedBall (0:Phase) 4 := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      have hx : ‖p.1‖ < 5/2 := by simpa [mem_ball] using hp.1
      have hz : ‖p.2‖ < 4 := by simpa [mem_ball] using hp.2
      exact max_le (by linarith) hz.le
    exact (hb _ h hj F p hu).mono le_rfl (le_max_right _ _)

end StationaryEnds.RiemannianAppendix.Lift
