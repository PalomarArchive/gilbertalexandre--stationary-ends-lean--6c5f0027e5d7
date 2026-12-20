module

public import StationaryEnds.RiemannianAppendix.BlowdownInversion

/-!
# From a pointed smooth limit to the finite-order shell tests

A pointed limit is parametrized by its unit link, with no assumption
on its genus, metric, cut times, holonomy or the size of its curvature.
The transfer maps identify a compact cylinder in that limit with part of
the rescaled original end. We derive the existence, smooth invertibility
and quantitative Euclidean estimates of annular embeddings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {p : ℕ → E3}
  {M : ErnstBand Y} {L : PolarLink Y M.K}

/-- Compose a pointed convergence map with the radial and angular
exponential development. No inverse is used in this formula. -/
def forward (L : PolarLink Y M.K) (U : ℝ × Y → E3) (x : E3) :=
  U (‖x‖,L.point x)

/-- Pointed convergence of the smooth fields and the distance. The
limiting metric is not prescribed. `U` need only be one-to-one on the
cylinder of rays and include the chosen points. -/
structure Transfer (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ) (p : ℕ → E3)
    (M : ErnstBand Y) (L : PolarLink Y M.K) where
  U : ℕ → ℝ × Y → E3
  G : E3 → Bil3
  inj : ∀ᶠ n in atTop, InjOn (U n) (radii ×ˢ (univ : Set Y))
  pointed : ∀ᶠ n in atTop, p n ∈ U n '' (radii ×ˢ (univ : Set Y))
  radial : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ radii, ∀ y,
    |t - dist (Φ (U n (t,y))) o / S n| ≤ ε
  maps : ∀ᶠ n in atTop, ∀ u ∈ shell, ContDiffAt ℝ ∞ (forward L (U n)) u
  convergence : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ shell,
    ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (forward L (U n)) - G) u‖ ≤ ε
  developed : Developed M L G

/-- The normal equations and polar geometry of the limiting cylinder.
The link is kept as an arbitrary metric space. -/
structure Pointed (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ) (p : ℕ → E3) where
  link : Type
  [metric : MetricSpace link]
  [meas : MeasurableSpace link]
  M : ErnstBand link
  L : PolarLink link M.K
  equations : M.Equations
  minimizing : L.Minimizing
  transfer : Transfer Φ o g S p M L

attribute [instance] Pointed.metric Pointed.meas

namespace Transfer

theorem coordinates (T : Transfer Φ o g S p M L) (hm : L.Minimizing)
    (hK : ∀ y, M.K y = 1) :
    ∀ᶠ n in atTop, InjOn (forward L (T.U n)) shell ∧
      p n ∈ forward L (T.U n) '' shell := by
  have h := hm.coordinates hK radii (fun _ ht => band_pos (radii_subset ht))
  filter_upwards [T.inj,T.pointed] with n hi hp
  refine ⟨hi.comp h.injOn h.mapsTo,?_⟩
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨x,hx,hxa⟩ := h.surjOn ha
  exact ⟨x,hx,(congrArg (T.U n) hxa).trans he⟩

omit [MetricSpace Y] in
theorem radii_close (T : Transfer Φ o g S p M L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ shell, |‖x‖ - dist (Φ (forward L (T.U n) x)) o / S n| ≤ ε := by
  filter_upwards [T.radial _ hε] with n hn
  exact fun x hx => hn ‖x‖ hx (L.point x)

/-- The genuine all-orders Euclidean convergence, including a collar
beyond the closed annulus. -/
theorem flat_convergence (T : Transfer Φ o g S p M L) (he : M.Equations)
    (hq : ∀ y, (M.D y).Quadratic) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j ≤ k, ∀ u ∈ shell,
      ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (forward L (T.U n)) -
        fun _ => flatMetric) u‖ ≤ ε := by
  have hf := (T.developed.rigidity he hq).1
  have hconv : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k+1), ∀ u ∈ shell,
      ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (forward L (T.U n)) - T.G) u‖ ≤ ε :=
    (eventually_all_finset _).mpr fun j _ => T.convergence _ _ hε
  filter_upwards [hconv] with n hn
  intro j hj u hu
  let A := scaledPullback g (S n) (forward L (T.U n))
  have heq : A - T.G =ᶠ[𝓝 u] A - fun _ => flatMetric := by
    filter_upwards [model_open.mem_nhds (shell_subset hu)] with v hv
    exact congrArg (A v - ·) (hf hv)
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) u hu

theorem density_lower (T : Transfer Φ o g S p M L) (he : M.Equations)
    (hq : ∀ y, (M.D y).Quadratic) :
    ∀ᶠ n in atTop, ∀ u ∈ shell, 9/10 ≤ density (scaledPullback g (S n) (forward L (T.U n)) u) := by
  obtain ⟨δ,hδ,h⟩ := density_near
  filter_upwards [T.flat_convergence he hq 0 (half_pos hδ)] with n hn
  intro u hu
  have h₀ := hn 0 le_rfl u hu
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at h₀
  exact h _ (h₀.trans_lt (half_lt_self hδ))

theorem shells [MeasurableSpace X] {μ : Measure X} (T : Transfer Φ o g S p M L)
    (hm : L.Minimizing) (he : M.Equations) (hq : ∀ y, (M.D y).Quadratic)
    (h : Physical μ Φ g) (hS : Tendsto S atTop atTop) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ e : ShellChart, p n ∈ e.F.target ∧
      RescaledShell μ Φ o (S n) (chartError k) e ∧ Jets g k (S n) e ∧ e.F.source = shell := by
  have hk : 0 < chartError k := by unfold chartError; positivity
  filter_upwards [hS.eventually (eventually_gt_atTop 0),T.coordinates hm (he.curvature hq),
    T.maps,T.radii_close hk,T.density_lower he hq,T.flat_convergence he hq (max 1 k) hk]
    with n hn hinj hreg hr hd hb
  exact h.chart hn hinj.1 hinj.2 hreg hr hd hb

end Transfer

end StationaryEnds.RiemannianAppendix.Blowdown
