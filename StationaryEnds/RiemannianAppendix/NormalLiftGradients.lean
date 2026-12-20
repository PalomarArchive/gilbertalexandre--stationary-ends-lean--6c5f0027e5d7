module

public import StationaryEnds.NutObstruction
public import StationaryEnds.RiemannianAppendix.LevelParity
public import StationaryEnds.RiemannianAppendix.BoundaryRestriction

/-!
# Metric gradients and the regular band in a piece

Measure the gradient by the optimal first-order Lipschitz bound at
a point, using the relative topology on each boundary torus. Pulling
back through a bounded normal lift gives the corresponding bound on
the differential. Boundary lifts need only map a neighborhood of the
point into the boundary. The same estimates apply to a collar chart
with a squared normal variable.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Module


namespace Cut

variable {P : Type*} [MetricSpace P]
variable {b n N r : ℕ} {δ D : ℝ}
variable {T : Fin b → TorusParameter P} {U : NetPartition P n δ}

/-- The pointwise slope in the indicated subset, computed from the
circle metric. On a smooth level this is the gradient norm. -/
structure SlopeAt (f : P → Circle) (s : Set P) (p : P) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[s] p, dist (f y) (f p) ≤ (q+ε) * dist y p
  least : ∀ A : ℝ, 0 ≤ A → (∀ᶠ y in 𝓝[s] p, dist (f y) (f p) ≤ A * dist y p) → q ≤ A

theorem SlopeAt.unique {f : P → Circle} {s : Set P} {p : P} {q q' : ℝ}
    (h : SlopeAt f s p q) (h' : SlopeAt f s p q') : q = q' := by
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε he => h.least _ (add_nonneg h'.nonneg he.le) (h'.upper ε he))
    (le_of_forall_pos_le_add fun ε he => h'.least _ (add_nonneg h.nonneg he.le) (h.upper ε he))

theorem SlopeAt.pullback {f : P → Circle} {s : Set P} {q : ℝ} {φ : E3 → P} {x : E3}
    {g : E3 → ℝ} (h : SlopeAt f s (φ x) q) (hd : DifferentiableAt ℝ g x)
    (he : ∀ᶠ y in 𝓝 x, (g y : Circle) = f (φ y))
    (ht : Tendsto φ (𝓝 x) (𝓝[s] (φ x))) (hD : 0 < D)
    (hl : ∀ᶠ y in 𝓝 x, dist (φ y) (φ x) ≤ D * dist y x) :
    ‖fderiv ℝ g x‖ ≤ q * D := by
  refine le_of_forall_pos_le_add (fun ε hε => hd.hasFDerivAt.le_of_lip'
    (add_nonneg (mul_nonneg h.nonneg hD.le) hε.le) ?_)
  have hh := ht.eventually (h.upper (ε/D) (by positivity))
  have hc : ∀ᶠ y in 𝓝 x, |g y - g x| < |(1:ℝ)|/2 := by
    exact (hd.continuousAt.sub continuousAt_const).abs (gt_mem_nhds (by simp))
  filter_upwards [hh,he,hc,hl] with y hy hy' hy'' hl'
  have hh' : dist (f (φ y)) (f (φ x)) = ‖g y - g x‖ := by
    rw [← hy',← he.self_of_nhds,dist_eq_norm,← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hy''.le,Real.norm_eq_abs]
  rw [← hh',← dist_eq_norm]
  calc
    _ ≤ (q + ε / D) * dist (φ y) (φ x) := hy
    _ ≤ (q + ε / D) * (D * dist y x) :=
      mul_le_mul_of_nonneg_left hl' (add_nonneg h.nonneg (by positivity))
    _ = _ := by field_simp

def liftBudget (N : ℕ) (D : ℝ) := (N:ℝ) * (coefficientBound N * D)

def liftOrder := Sard.order (finrank ℝ E3) + 1

def bandWidth (N r : ℕ) (D : ℝ) := (Sard.uniform_band E3 (Fin r) (liftBudget N D)).choose

theorem bandWidth_pos (N r : ℕ) (D : ℝ) : 0 < bandWidth N r D :=
  (Sard.uniform_band E3 (Fin r) (liftBudget N D)).choose_spec.1

/-- A finite collection of bounded normal lifts. Interior and boundary
coverage are separate. The bound is imposed only on partition functions,
independently of the choice of integral labels. -/
structure NormalLifts (U : NetPartition P n δ) (T : Fin b → TorusParameter P)
    (r : ℕ) (D : ℝ) where
  φ : Fin r → E3 → P
  idx : Fin r → Fin n
  lip : ∀ j p q, dist (U.ψ j p) (U.ψ j q) ≤ D * dist p q
  distortion : ∀ i x y, dist (φ i x) (φ i y) ≤ D * dist x y
  region : ∀ i, ∀ x ∈ closedBall (0:E3) 1, 0 < U.ψ (idx i) (φ i x)
  smooth : ∀ i j, ∀ x ∈ closedBall (0:E3) 2, ContDiffAt ℝ liftOrder (U.ψ j ∘ φ i) x
  control : ∀ i j, ∀ k ≤ liftOrder, ∀ x ∈ closedBall (0:E3) 2,
    ‖iteratedFDeriv ℝ k (U.ψ j ∘ φ i) x‖ ≤ D
  cover : ∀ p, ∃ i, ∃ x ∈ closedBall (0:E3) 1, φ i x = p
  boundary : ∀ m z, ∃ i, ∃ x ∈ closedBall (0:E3) 1, φ i x = (T m).φ z ∧
    ∀ᶠ y in 𝓝 x, φ i y ∈ range (T m).φ

namespace NormalLifts

variable (L : NormalLifts U T r D) {c : Cochain n} {Q : P → ℝ} {B : Fin b → Plane → ℝ}

def lift (c : Cochain n) (i : Fin r) := U.localValue c (L.idx i) ∘ L.φ i

theorem cont (hD : 0 < D) (i : Fin r) : Continuous (L.φ i) := by
  apply LipschitzWith.continuous (K := D.toNNReal)
  rw [lipschitzWith_iff_dist_le_mul]
  simpa only [Real.coe_toNNReal _ hD.le] using L.distortion i

theorem lift_bound (hD : 0 < D) (hn : n ≤ N)
    (hc : ∀ i j, (c i j).natAbs ≤ coefficientBound N) (i : Fin r) :
    Sard.Bound liftOrder (liftBudget N D) (L.lift c i) := by
  have h (k : ℕ) (hk : k ≤ liftOrder) (x : E3) (hx : x ∈ closedBall (0:E3) 2) :=
    U.derivative_bound (L.φ i) x k (fun j => (L.smooth i j _ hx).of_le (by exact_mod_cast hk))
      (fun j => L.control i j _ hk _ hx) hc (L.idx i)
  refine ⟨fun x hx => (h _ le_rfl x hx).1,fun k hk x hx => (h k hk x hx).2.trans ?_⟩
  unfold liftBudget
  gcongr

include L in
theorem local_lip (hD : 0 < D) (hn : n ≤ N)
    (hc : ∀ i j, (c i j).natAbs ≤ coefficientBound N) (i : Fin n) (p q : P) :
    dist (U.localValue c i p) (U.localValue c i q) ≤ liftBudget N D * dist p q := by
  rw [Real.dist_eq,NetPartition.localValue,NetPartition.localValue,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, D * dist p q * coefficientBound N := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [← sub_mul,abs_mul,← Real.dist_eq]
      exact mul_le_mul (L.lip j p q) (NetPartition.bound_cast hc i j) (abs_nonneg _) (by positivity)
    _ = (n:ℝ) * (coefficientBound N * D) * dist p q := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by unfold liftBudget; gcongr

include L in
theorem slope_upper (hD : 0 < D) (hn : n ≤ N) (hc : Cocycle U.graph c)
    (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound N) {p : P} {s : Set P} {q : ℝ}
    (hq : SlopeAt (U.map hc) s p q) : q ≤ liftBudget N D := by
  apply hq.least _ (by unfold liftBudget; positivity)
  have he : ∀ᶠ y in 𝓝 p, 0 < U.ψ (U.near p) y :=
    (U.cont _).continuousAt (lt_mem_nhds (U.positive_near p))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  change dist (U.circle c y) (U.circle c p) ≤ _
  rw [← U.value_of_positive hc hy,← U.value_of_positive hc (U.positive_near p)]
  exact (Sard.circle_dist _ _).trans (L.local_lip hD hn hb (U.near p) y p)

theorem slope_lower (hD : 0 < D) (hn : n ≤ N) (hc : Cocycle U.graph c)
    (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound N)
    {s : Set P} {t w a q : ℝ} (ht : t ∈ Icc a (a+w)) (i : Fin r)
    (hi : Sard.StrongOn (L.lift c i) a w) {x : E3} (hx : x ∈ closedBall (0:E3) 1)
    (hs : ∀ᶠ y in 𝓝 x, L.φ i y ∈ s)
    (he : U.map hc (L.φ i x) = (t:Circle)) (hq : SlopeAt (U.map hc) s (L.φ i x) q) :
    w/D ≤ q := by
  have hd := (L.lift_bound hD hn hb i).diff (ball_subset_closedBall (Sard.small_ball hx))
  have ht' : Tendsto (L.φ i) (𝓝 x) (𝓝[s] (L.φ i x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(L.cont hD i).continuousAt,hs⟩
  have he' : ∀ᶠ y in 𝓝 x, (L.lift c i y : Circle) = U.map hc (L.φ i y) := by
    filter_upwards [((U.cont (L.idx i)).comp (L.cont hD i)).continuousAt
      (lt_mem_nhds (L.region i _ hx))] with y hy
    exact U.value_of_positive hc hy
  exact (div_le_iff₀ hD).mpr ((hi x hx t ht (he'.self_of_nhds.trans he)).trans
    (hq.pullback hd he' ht' hD (Eventually.of_forall fun _ => L.distortion i _ _)))

include L in
theorem regular_band (hD : 0 < D) (hn : n ≤ N) (hc : Cocycle U.graph c)
    (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound N)
    (hQ : ∀ p, SlopeAt (U.map hc) univ p (Q p))
    (hB : ∀ i z, SlopeAt (U.map hc) (range (T i).φ) ((T i).φ z) (B i z)) :
    ∃ a : ℝ, 0 ≤ a ∧ a + bandWidth N r D ≤ 1 ∧ ∀ t ∈ Icc a (a + bandWidth N r D),
      RegularAt T (U.map hc) t (bandWidth N r D / D) Q B := by
  obtain ⟨a,ha,ha',hi⟩ := (Sard.uniform_band E3 (Fin r) (liftBudget N D)).choose_spec.2
    (L.lift c) (L.lift_bound hD hn hb)
  refine ⟨a,ha,ha',fun t ht => ⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,x,hx,rfl⟩ := L.cover p
    exact L.slope_lower hD hn hc hb ht i (hi i) hx
      (Eventually.of_forall fun y => mem_univ _) hp (hQ _)
  · intro m z hz
    obtain ⟨i,x,hx,he,hs⟩ := L.boundary m z
    have h' := hB m z
    rw [← he] at hz h'
    exact L.slope_lower hD hn hc hb ht i (hi i) hx hs hz h'


end NormalLifts

end Cut

end StationaryEnds.RiemannianAppendix
