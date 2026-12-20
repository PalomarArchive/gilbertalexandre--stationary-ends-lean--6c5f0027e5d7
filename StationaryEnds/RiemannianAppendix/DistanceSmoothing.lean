module

public import StationaryEnds.RiemannianAppendix.NormalLiftGradients
public import StationaryEnds.RiemannianAppendix.ExteriorVolume

/-!
# Regular cuts from smoothing the distance

A smoothing kernel may live on an exponential lift that folds over
itself. Its pushforward is still a probability measure supported at
small distance from the center. This suffices for locating the cuts.
Uniform smooth bounds on each normal lift and the annular packing
estimate then give the positive width of the regular band.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D r₀ : ℝ} {μ : Measure X}

/-- A family of localized probability kernels at one scale. -/
structure Average (X : Type*) [MetricSpace X] [MeasurableSpace X] (R : ℝ) where
  σ : X → Measure X
  prob : ∀ x, IsProbabilityMeasure (σ x)
  support : ∀ x, ∀ᵐ y ∂σ x, dist y x ≤ R / 100

namespace Average

variable (A : Average X R)

def f (o x : X) := ∫ y, dist y o / R ∂A.σ x

def g (o x : X) := 10 * A.f o x - 11

def K (o : X) (t : ℝ) := connectedComponentIn {x | A.f o x ≤ t} o

theorem integrable [BorelSpace X] (hR : 0 < R) (o x : X) :
    Integrable (fun y => dist y o / R) (A.σ x) := by
  have := A.prob x
  refine Integrable.of_bound (by fun_prop) ((R / 100 + dist x o) / R) ?_
  filter_upwards [A.support x] with y hy
  rw [norm_of_nonneg (by positivity : 0 ≤ dist y o / R)]
  exact div_le_div_of_nonneg_right (by linarith [dist_triangle y x o]) hR.le

theorem close [BorelSpace X] (hR : 0 < R) (o x : X) :
    |A.f o x - dist x o / R| ≤ 1/100 := by
  have := A.prob x
  have h : ∀ᵐ y ∂A.σ x, ‖dist y o / R - dist x o / R‖ ≤ (1:ℝ)/100 := by
    filter_upwards [A.support x] with y hy
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hR,div_le_iff₀ hR]
    linarith [abs_dist_sub_le y x o]
  simpa [f,integral_sub (A.integrable hR o x) (integrable_const _),integral_const,
    Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h

end Average

/-- A normal chart is needed about each center of the shell. The
estimate only concerns the lifted smoothing. The chart may identify
points at arbitrarily small scales. -/
structure Smoothing (o : X) (R a D : ℝ) extends Average X R where
  cont : Continuous (toAverage.f o)
  q : X → ℝ
  gradient : ∀ x, R ≤ dist x o → dist x o < 2*R →
    SlopeAt (fun y => (toAverage.g o y : Circle)) univ x (10 * q x / R)
  φ : X → E3 → X
  cover : ∀ p, R ≤ dist p o → dist p o < 2*R →
    ball p (a*R) ⊆ φ p '' closedBall 0 1
  lip : ∀ p, R ≤ dist p o → dist p o < 2*R → ∀ x ∈ closedBall (0:E3) 1,
    ∀ᶠ y in 𝓝 x, dist (φ p y) (φ p x) ≤ D * R * dist y x
  smooth : ∀ p, R ≤ dist p o → dist p o < 2*R →
    Sard.Bound liftOrder D (toAverage.g o ∘ φ p)

/-- One regular level, with a quantitative bound throughout a band. -/
structure RegularCut (o : X) (R a D w : ℝ) extends Smoothing o R a D where
  t : ℝ
  level : t ∈ Ioo (11/10) (12/10)
  band : ∀ x, |toAverage.f o x - t| ≤ w / 20 → w ≤ 10 * q x * D

namespace Smoothing

variable (A : Smoothing o R a D)

theorem pullback (hR : 0 < R) (hD : 0 < D)
    {p : X} (hp : R ≤ dist p o) (hp' : dist p o < 2*R)
    {x : E3} (hx : x ∈ closedBall (0:E3) 1)
    (hx₁ : R ≤ dist (A.φ p x) o) (hx₂ : dist (A.φ p x) o < 2*R) :
    ‖fderiv ℝ (A.g o ∘ A.φ p) x‖ ≤ 10 * A.q (A.φ p x) * D := by
  have hl := A.lip p hp hp' x hx
  have hc : ContinuousAt (A.φ p) x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hl
    refine ⟨min δ (ε/(D*R)),by positivity,fun y hy => ?_⟩
    have hy' := lt_min_iff.mp hy
    exact (h (mem_ball.mpr hy'.1)).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < D * R)).mp hy'.2)
  have hd := ((A.smooth p hp hp').smooth x (ball_subset_closedBall (Sard.small_ball hx))).differentiableAt
    (by simp [liftOrder])
  have h := (A.gradient _ hx₁ hx₂).pullback hd (Eventually.of_forall (fun _ => rfl))
    (φ := A.φ p) (by simpa using hc.tendsto) (by positivity : 0 < D * R) hl
  exact h.trans_eq (by field_simp)

variable [BorelSpace X]

theorem choose_cut (hR : 0 < R) (hD : 0 < D)
    {N : ℕ} (center : Fin N → X)
    (hc : ∀ i, R ≤ dist (center i) o ∧ dist (center i) o < 2 * R)
    (hcov : ball o (2 * R) \ ball o R ⊆ ⋃ i, ball (center i) (a * R))
    {w : ℝ} (hw : 0 < w)
    (hb : ∀ f : Fin N → E3 → ℝ, (∀ i, Sard.Bound liftOrder D (f i)) → Sard.Band f w) :
    ∃ C : RegularCut o R a D w, C.toSmoothing = A := by
  let F := fun i => A.g o ∘ A.φ (center i)
  obtain ⟨b,hb₁,hb₂,hs⟩ := hb F (fun i => A.smooth _ (hc i).1 (hc i).2)
  let t := (11 + b + w / 2) / 10
  refine ⟨⟨A,t,⟨by unfold t; linarith,by unfold t; linarith⟩,?_⟩,rfl⟩
  intro y hy
  have ht : A.g o y ∈ Icc b (b+w) := by
    unfold t at hy
    unfold Average.g
    constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hd : dist y o / R ∈ Ioc 1 (13/10) := by
    change 10 * A.f o y - 11 ∈ Icc b (b+w) at ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp (A.close hR o y)
    constructor <;> linarith [ht.1,ht.2]
  have hd₁ : R ≤ dist y o := by linarith [(lt_div_iff₀ hR).mp hd.1]
  have hd₂ : dist y o < 2*R := by linarith [(div_le_iff₀ hR).mp hd.2]
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov ⟨mem_ball.mpr hd₂,fun h => hd₁.not_gt (mem_ball.mp h)⟩)
  obtain ⟨x,hx,rfl⟩ := A.cover _ (hc i).1 (hc i).2 hi
  exact (hs i x hx _ ht rfl).trans (A.pullback hR hD (hc i).1 (hc i).2 hx hd₁ hd₂)

variable [ProperSpace X] [NoncompactSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Step 1 of Theorem 16. The packing number and the regularity
threshold are consequences of the local geometry, independent of scale. -/
theorem regular_cuts (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (ha : 0 < a) (hD : 0 < D) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ R : ℝ in atTop, ∀ A : Smoothing o R a D,
      ∃ C : RegularCut o R a D w, C.toSmoothing = A := by
  obtain ⟨N,_,hn⟩ := G.shell_cover_at hr ha
  obtain ⟨w,hw,hb⟩ := Sard.uniform_band E3 (Fin N) D
  refine ⟨w,hw,?_⟩
  filter_upwards [hn,eventually_gt_atTop (0:ℝ)] with R h hR
  obtain ⟨B,hB,hcard,hcov,hmem⟩ := h
  have : Nonempty B := hB.to_subtype
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin N) by simpa)
  let c : Fin N → X := fun i => (Function.invFun f i).val
  intro A
  refine A.choose_cut hR hD c (fun i => hmem _ (Function.invFun f i).property) ?_ hw hb
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨f ⟨p,hp⟩,by simpa [c,Function.leftInverse_invFun f.injective _]⟩

end Smoothing
namespace RegularCut

variable [BorelSpace X] {w : ℝ} (C : RegularCut o R a D w)

def core := C.K o C.t

theorem inner (hR : 0 < R) {x : X} (hx : x ∈ closedBall o R) : C.f o x < C.t := by
  have h : dist x o / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using mem_closedBall.mp hx)
  linarith [C.level.1,(abs_le.mp (C.close hR o x)).2]

theorem connected (hR : 0 < R) : IsConnected C.core :=
  isConnected_connectedComponentIn_iff.mpr (C.inner hR (mem_closedBall_self hR.le)).le

theorem origin (hR : 0 < R) : o ∈ C.core :=
  mem_connectedComponentIn (C.inner hR (mem_closedBall_self hR.le)).le

omit [BorelSpace X] in
theorem sublevel {x : X} (hx : x ∈ C.core) : C.f o x ≤ C.t :=
  connectedComponentIn_subset _ _ hx

theorem closed (hR : 0 < R) : IsClosed C.core := by
  have h : closure C.core ⊆ C.core :=
    (C.connected hR).isPreconnected.closure.subset_connectedComponentIn
      (subset_closure (C.origin hR))
      (closure_minimal (connectedComponentIn_subset _ _) (isClosed_le C.cont continuous_const))
  exact (h.antisymm subset_closure) ▸ isClosed_closure

theorem outer (hR : 0 < R) : C.core ⊆ ball o (13/10 * R) := by
  intro x hx
  apply mem_ball.mpr
  apply (div_lt_iff₀ hR).mp
  linarith [C.level.2,C.sublevel hx,(abs_le.mp (C.close hR o x)).1]

theorem compact [ProperSpace X] (hR : 0 < R) : IsCompact C.core :=
  (isCompact_closedBall o (13/10 * R)).of_isClosed_subset (C.closed hR)
    ((C.outer hR).trans ball_subset_closedBall)

variable [LocallyConnectedSpace X]

omit [BorelSpace X] in
theorem inside {x : X} (hx : x ∈ C.core) (hf : C.f o x < C.t) :
    x ∈ interior C.core := by
  rw [mem_interior_iff_mem_nhds]
  unfold core Average.K
  rw [connectedComponentIn_eq hx]
  exact connectedComponentIn_mem_nhds (C.cont.continuousAt (ge_mem_nhds hf))

theorem boundary (hR : 0 < R) {x : X} (hx : x ∈ frontier C.core) : C.f o x = C.t := by
  have hm : x ∈ C.core := (C.closed hR).closure_subset hx.1
  exact le_antisymm (C.sublevel hm) (le_of_not_gt fun h => hx.2 (C.inside hm h))

theorem regular (hR : 0 < R) (hw : 0 < w) {x : X} (hx : x ∈ frontier C.core) :
    w ≤ 10 * C.q x * D :=
  C.band x (by rw [C.boundary hR hx,sub_self,abs_zero]; positivity)

variable [ProperSpace X]

/-- A nearest point outside the interior cannot lie in the inner
ball. A short step toward the origin would remain outside the core. -/
theorem contains (G : ExteriorNormals μ o r₀) (hR : 0 < R) :
    closedBall o R ⊆ interior C.core := by
  intro x hx
  by_contra hn
  have hc := (isCompact_closedBall o R).inter_right
    (isOpen_interior.isClosed_compl (s := interior C.core))
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := hc.exists_isMinOn ⟨x,hx,hn⟩
    (f := fun y => dist y o) (by fun_prop)
  have hout : p ∈ C.coreᶜ := fun h => hp' (C.inside h (C.inner hR hp))
  have hpos : 0 < dist p o := dist_pos.mpr (fun e => hout (e.symm ▸ C.origin hR))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (C.closed hR).isOpen_compl p hout
  let u := min (dist p o / 2) (ε / 2)
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ dist p o / 2 := min_le_left _ _
  have hu₂ : u ≤ ε / 2 := min_le_right _ _
  obtain ⟨q,hq,hpq⟩ := G.point p (dist p o - u) ⟨by linarith,by linarith⟩
  have hq' : q ∈ C.coreᶜ := hball (mem_ball.mpr (by linarith [dist_comm q p]))
  have hqm : q ∈ closedBall o R := mem_closedBall.mpr (by linarith [mem_closedBall.mp hp])
  have hmin : dist p o ≤ dist q o := hm ⟨hqm,fun h => hq' (interior_subset h)⟩
  linarith

theorem nested (G : ExteriorNormals μ o r₀) (hR : 0 < R)
    {S : ℝ} (hS : 10 * R ≤ S) (C' : RegularCut o S a D w) :
    C.core ⊆ interior C'.core :=
  (C.outer hR).trans <| (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith : 13/10 * R ≤ S))).trans
      (C'.contains G (by linarith))

end RegularCut

end Cut

end StationaryEnds.RiemannianAppendix
