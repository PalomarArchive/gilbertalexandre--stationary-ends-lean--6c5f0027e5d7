module

public import StationaryEnds.RiemannianAppendix.BlowdownObservation

/-!
# Proposition 17(a) from controlled pointed compactness

The input is subsequential pointed convergence with the normal,
first-variation and Einstein–Ernst equations on the smooth limit. The
volume-saturation, link-rigidity, inverse-function and uniform-selection
steps are proved here. This is not a proof that arbitrary complete ends
admit such controlled smooth blowdowns.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {r₀ v : ℝ}

/-- The volume test of Proposition 17(a), at an arbitrary point and scale. -/
def Pass (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (a S : ℝ) (p : E3) :=
  0 < S ∧ dist (Φ p) o = S ∧ a * S ^ 3 ≤ μ.real (ball (Φ p) (S/20))

/-- Subsequence compactness, before identifying the limiting metric.
No dyadic data, flatness, volume ratio or annular charts enter here. -/
def Controlled (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (r₀ : ℝ) (g : E3 → Bil3) : Prop :=
  ∀ a > (0:ℝ), ∀ (S : ℕ → ℝ) (p : ℕ → E3), Tendsto S atTop atTop →
    (∀ n, Pass μ Φ o a (S n) (p n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ P : Pointed Φ o g (S ∘ σ) (p ∘ σ), P.Coherent ∧ P.NormalLimit μ r₀

/-- Keep the slightly larger chart domain when passing to diagonal estimates. -/
def ExtendedJets (g : E3 → Bil3) (k : ℕ) (S : ℝ) (e : ShellChart) :=
  Jets g k S e ∧ e.F.source = shell

/-- Uniform finite-order shell estimates at every sufficiently large scale,
deduced from subsequential convergence by ruling out a bad sequence. -/
theorem localAnnuli_of_subsequence
    (hsub : ∀ a > (0:ℝ), ∀ (S : ℕ → ℝ) (p : ℕ → E3), Tendsto S atTop atTop →
      (∀ n, Pass μ Φ o a (S n) (p n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ∀ᶠ n in atTop, ∃ e : ShellChart,
        p (σ n) ∈ e.F.target ∧ RescaledShell μ Φ o (S (σ n)) (chartError k) e ∧
          ExtendedJets g k (S (σ n)) e) :
    LocalAnnuli μ Φ o (ExtendedJets g) := by
  intro a ha k
  let Q := fun S p => ∃ e : ShellChart, p ∈ e.F.target ∧
    RescaledShell μ Φ o S (chartError k) e ∧ ExtendedJets g k S e
  by_contra he
  have hbad (n : ℕ) : ∃ S ≥ (n:ℝ) + 1, ∃ p, Pass μ Φ o a S p ∧ ¬ Q S p := by
    obtain ⟨S,hS,h⟩ := frequently_atTop.mp (not_eventually.mp he) ((n:ℝ) + 1)
    push Not at h
    obtain ⟨p,hp,hv,hbad⟩ := h
    refine ⟨S,hS,p,⟨by linarith,hp,hv⟩,?_⟩
    rintro ⟨e,he,hr,hj⟩
    exact hbad e he hr hj
  choose S hS p hp hbad using hbad
  have ht : Tendsto S atTop atTop := tendsto_atTop_mono
    (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hS n)) tendsto_natCast_atTop_atTop
  obtain ⟨σ,_,hq⟩ := hsub a ha S p ht hp
  obtain ⟨n,hh⟩ := (hq k).exists
  exact hbad (σ n) hh

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

namespace Controlled

theorem subsequence (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v))
    {a : ℝ} (ha : 0 < a) {S : ℕ → ℝ} {p : ℕ → E3} (hS : Tendsto S atTop atTop)
    (hp : ∀ n, Pass μ Φ o a (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ∀ᶠ n in atTop, ∃ e : ShellChart,
      p (σ n) ∈ e.F.target ∧ RescaledShell μ Φ o (S (σ n)) (chartError k) e ∧
        ExtendedJets g k (S (σ n)) e := by
  obtain ⟨σ,hσ,P,hco,hj⟩ := hc a ha S p hS hp
  have hscale := hS.comp hσ.tendsto_atTop
  have hmass : Massive μ (S ∘ σ) (Φ ∘ (p ∘ σ)) :=
    ⟨a,ha,Eventually.of_forall fun n => (hp (σ n)).2.2⟩
  have hq (y) := (hj.visible hco hn hr hscale hmass y).quadratic hvol
  exact ⟨σ,hσ,fun k => P.transfer.shells P.minimizing P.equations hq h hscale k⟩

/-- Uniform finite-order shell estimates at every sufficiently large scale,
deduced from subsequential convergence by ruling out a bad sequence. -/
theorem annuli (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) :
    LocalAnnuli μ Φ o (ExtendedJets g) :=
  localAnnuli_of_subsequence (fun _ ha _ _ hS hp => hc.subsequence h hn hr hvol ha hS hp)

theorem jets (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) :
    LocalAnnuli μ Φ o (Jets g) := by
  intro a ha k
  filter_upwards [hc.annuli h hn hr hvol a ha k] with S hs
  intro p hp hv
  obtain ⟨e,he,hres,hj⟩ := hs p hp hv
  exact ⟨e,he,hres,hj.1⟩

theorem metricAnnuli (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) :
    MetricAnnuli μ Φ o g :=
  metricAnnuli_of_jets (hc.jets h hn hr hvol)

/-- When radial contractions exist from the outer edge of the core,
the volume-ratio limit needed here follows from the comparison itself. -/
theorem metricAnnuli_of_endNormals (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) (hend : EndNormals μ o r₀) :
    MetricAnnuli μ Φ o g := by
  obtain ⟨_,_,hv,_⟩ := hend.limit
  exact hc.metricAnnuli h hn hr hv

/-- Proposition 17(a) supplies the inputs for the coverage, differential
gluing and global inversion arguments without any separate atlas. -/
theorem coordinates [NoncompactSpace X] [μ.IsOpenPosMeasure]
    (hc : Controlled μ Φ o r₀ g) (h : Physical μ Φ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) (hv : 0 < v)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) :
    Nonempty (AsymptoticCoordinates g (fun x => dist (Φ x) o)) :=
  (hc.metricAnnuli h hn hr hvol).coordinates hn hr hv hvol

end Controlled

end StationaryEnds.RiemannianAppendix.Blowdown
