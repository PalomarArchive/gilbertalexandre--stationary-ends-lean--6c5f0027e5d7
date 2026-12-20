module

public import StationaryEnds.RiemannianAppendix.BlowdownSmooth

/-!
# Extracting shells from local disk estimates

The compact core in the developed model controls all directions at once.
The radius errors and every derivative of the pullback metric tend to
zero uniformly on the shell.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def core : Set E3 := {x | ‖x‖ ∈ Icc (1/9 : ℝ) 17}

lemma core_compact : IsCompact core :=
  (isCompact_closedBall (0:E3) 17).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx => mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hx.2)

lemma core_subset : core ⊆ model :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩

lemma shell_core : shell ⊆ core := fun _ hx => ⟨hx.1.le,hx.2.le⟩

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {p : ℕ → E3}

namespace SmoothLimit

variable (P : SmoothLimit Φ o g S p)

lemma radial (hK : ∀ y, P.M.K y = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ radii, ∀ y, |t - dist (Φ (P.U n (t,y))) o / S n| ≤ ε := by
  have hc := P.minimizing.coordinates hK radii (fun _ ht => band_pos (radii_subset ht))
  have h' := on_compact (P := fun n x => |‖x‖ - dist (Φ (P.F n x)) o / S n| ≤ ε)
    core_compact (fun _ hx => P.local_radius (core_subset hx) hK he)
  filter_upwards [h'] with n hn
  intro t ht y
  obtain ⟨x,hx,hxy⟩ := hc.surjOn (show (t,y) ∈ radii ×ˢ (univ : Set P.link)
    from ⟨ht,mem_univ _⟩)
  have h : (‖x‖,P.L.point x) = (t,y) := hxy
  have ht' : ‖x‖ = t := congrArg Prod.fst h
  have h₁ := hn _ (shell_core hx)
  unfold F forward at h₁
  rwa [h,ht'] at h₁

lemma maps (hK : ∀ y, P.M.K y = 1) (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ n in atTop, ∀ x ∈ shell, ContDiffAt ℝ ∞ (P.F n) x := by
  have h := on_compact (P := fun n x => ContDiffAt ℝ ∞ (P.F n) x)
    core_compact (fun _ hx => (P.bounds (core_subset hx) hK hg).1)
  exact h.mono fun _ hn _ hx => hn _ (shell_core hx)

variable [MeasurableSpace X] {μ : Measure X}

theorem convergence (h : Physical μ Φ g)
    (hK : ∀ y, P.M.K y = 1) (hq : ∀ y, (P.M.D y).Quadratic)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ shell,
      ‖iteratedFDeriv ℝ j (scaledPullback g (S n) (P.F n) - fun _ => flatMetric) x‖ ≤ ε := by
  let f := fun n => scaledPullback g (S n) (P.F n) - fun _ => flatMetric
  have hb : ∀ x ∈ model, BoundedJets f x := fun _ hx =>
    (P.bounds hx hK h.smooth).2.sub (BoundedJets.constant flatMetric)
  have hs : ∀ x ∈ model, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ‖f n x‖ ≤ δ :=
    fun _ hx => small_by_density (F := Bil3) (regular_dense hx) (hb _ hx)
      (fun _ hy => norm_difference (P.regular h hK hq hy))
  have hc := BoundedJets.compact (F := Bil3) model_open hb hs core_compact core_subset j he
  exact hc.mono fun _ hn _ hx => hn _ (shell_core hx)

def transfer (h : Physical μ Φ g)
    (hK : ∀ y, P.M.K y = 1) (hq : ∀ y, (P.M.D y).Quadratic) :
    Transfer Φ o g S p P.M P.L where
  U := P.U
  G := fun _ => flatMetric
  inj := P.inj
  pointed := P.pointed
  radial _ := P.radial hK
  maps := P.maps hK h.smooth
  convergence j _ := P.convergence h hK hq j
  developed := Developed.flat hK hq

def toPointed (h : Physical μ Φ g) (hq : ∀ y, (P.M.D y).Quadratic) :
    Pointed Φ o g S p where
  link := P.link
  M := P.M
  L := P.L
  equations := P.equations
  minimizing := P.minimizing
  transfer := P.transfer h (P.equations.curvature hq) hq

theorem normal (h : Physical μ Φ g) (hq : ∀ y, (P.M.D y).Quadratic) :
    (P.toPointed h hq).NormalCoordinates :=
  fun t ht y => ⟨(P.rays y).patch t ht⟩

end SmoothLimit

variable [MeasurableSpace X] {μ : Measure X} {r₀ : ℝ}

/-- Noncollapsed sequences admit a subsequence with normal disks and
a limiting Jacobi and Ernst system on an unspecified link. -/
def SmoothCompactness (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) : Prop :=
  ∀ a > (0:ℝ), ∀ (S : ℕ → ℝ) (p : ℕ → E3), Tendsto S atTop atTop →
    (∀ n, Pass μ Φ o a (S n) (p n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (SmoothLimit Φ o g (S ∘ σ) (p ∘ σ))

namespace SmoothCompactness

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

theorem measured (hc : SmoothCompactness μ Φ o g) (h : Physical μ Φ g)
    (hg : UnitSegments Φ g) (hal : AlignedNormals μ o r₀) : Measured μ Φ o g := by
  intro a ha S p hS hp
  obtain ⟨σ,hσ,⟨P⟩⟩ := hc a ha S p hS hp
  have hscale := hS.comp hσ.tendsto_atTop
  have hq (y) := (P.rays y).quadratic h hg hscale hal
  exact ⟨σ,hσ,P.toPointed h hq,(P.normal h hq).measured h hg hscale⟩

theorem measured_of_variations (hc : SmoothCompactness μ Φ o g) (h : Physical μ Φ g)
    (hr : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    Measured μ Φ o g :=
  hc.measured h (unitSegments_of_variations hvar) (aligned_of_variations h hr hvar).2

/-- Proposition 17(a) with all derivative estimates, from local disk
compactness and the ambient physical and geodesic data. -/
theorem annuli (hc : SmoothCompactness μ Φ o g) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    LocalAnnuli μ Φ o (ExtendedJets g) :=
  (hc.measured_of_variations h hr hvar).annuli h (aligned_of_variations h hr hvar).2

theorem jets (hc : SmoothCompactness μ Φ o g) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    LocalAnnuli μ Φ o (Jets g) :=
  (hc.measured_of_variations h hr hvar).jets h (aligned_of_variations h hr hvar).2

theorem metricAnnuli (hc : SmoothCompactness μ Φ o g) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    MetricAnnuli μ Φ o g :=
  metricAnnuli_of_jets (hc.jets h hr hvar)

end SmoothCompactness

end StationaryEnds.RiemannianAppendix.Blowdown
