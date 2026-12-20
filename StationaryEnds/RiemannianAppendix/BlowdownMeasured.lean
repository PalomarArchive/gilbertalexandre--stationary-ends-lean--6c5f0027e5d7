module

public import StationaryEnds.RiemannianAppendix.BlowdownAssembly
public import StationaryEnds.RiemannianAppendix.BlowdownDensity

/-!
# Proposition 17(a) using measured pointed convergence

This argument dispenses with the normal Jacobian convergence condition
and the separate transfer of noncollapse on the limiting cylinder.
The only radial control on a prelimit normal contraction is the distance
identity of a minimizing segment. The limit uses distance convergence
and polar volume densities on compact patches.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {r₀ v : ℝ}
    {S : ℕ → ℝ} {p : ℕ → E3}

namespace Pointed

def family (P : Pointed Φ o g S p) (n : ℕ) (z : ℝ × P.link) := P.location z n

structure MeasuredLimit (P : Pointed Φ o g S p) (μ : Measure X) : Prop where
  neighborhoods : ∀ t ∈ band, ∀ y, Nonempty (Germ o S P.family (t,y))
  volumes : ∀ t ∈ band, ∀ y, Growth μ S (box P.family t y) (polarDensity (P.M.D y) t)

theorem MeasuredLimit.quadratic [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    {P : Pointed Φ o g S p} (h : P.MeasuredLimit μ) (hS : Tendsto S atTop atTop)
    (hal : AlignedNormals μ o r₀)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) (y : P.link) :
    (P.M.D y).Quadratic :=
  quadratic_of_measured hS hal hvol (fun t ht => h.neighborhoods t ht y)
    (fun t ht => h.volumes t ht y)

end Pointed

/-- Smooth pointed limits with local zeroth-order distance and volume
convergence. There are no conditions on physical normal derivatives. -/
def Measured (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) : Prop :=
  ∀ a > (0:ℝ), ∀ (S : ℕ → ℝ) (p : ℕ → E3), Tendsto S atTop atTop →
    (∀ n, Pass μ Φ o a (S n) (p n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ P : Pointed Φ o g (S ∘ σ) (p ∘ σ), P.MeasuredLimit μ

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

namespace Measured

theorem subsequence (hc : Measured μ Φ o g) (h : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀)
    {a : ℝ} (ha : 0 < a) (hS : Tendsto S atTop atTop)
    (hp : ∀ n, Pass μ Φ o a (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ∀ᶠ n in atTop, ∃ e : ShellChart,
      p (σ n) ∈ e.F.target ∧ RescaledShell μ Φ o (S (σ n)) (chartError k) e ∧
        ExtendedJets g k (S (σ n)) e := by
  obtain ⟨σ,hσ,P,hP⟩ := hc a ha S p hS hp
  obtain ⟨v,_,hvol,_⟩ := hal.endNormals.limit
  have hscale := hS.comp hσ.tendsto_atTop
  have hq := hP.quadratic hscale hal hvol
  exact ⟨σ,hσ,fun k => P.transfer.shells P.minimizing P.equations hq h hscale k⟩

/-- Proposition 17(a). No assumption on existence or positivity of
the limiting volume ratio is needed in this part. -/
theorem annuli (hc : Measured μ Φ o g) (h : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) :
    LocalAnnuli μ Φ o (ExtendedJets g) :=
  localAnnuli_of_subsequence (fun _ ha _ _ hS hp => hc.subsequence h hal ha hS hp)

theorem jets (hc : Measured μ Φ o g) (h : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) :
    LocalAnnuli μ Φ o (Jets g) := by
  intro a ha k
  filter_upwards [hc.annuli h hal a ha k] with S hs
  intro p hp hv
  obtain ⟨e,he,hres,hj⟩ := hs p hp hv
  exact ⟨e,he,hres,hj.1⟩

theorem metricAnnuli (hc : Measured μ Φ o g) (h : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) :
    MetricAnnuli μ Φ o g :=
  metricAnnuli_of_jets (hc.jets h hal)

theorem coordinates [NoncompactSpace X] [μ.IsOpenPosMeasure]
    (hc : Measured μ Φ o g) (h : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hv : 0 < v)
    (hvol : Tendsto (fun R : ℝ => μ.real (ball o R) / R ^ 3) atTop (𝓝 v)) :
    Nonempty (AsymptoticCoordinates g (fun x => dist (Φ x) o)) :=
  (hc.metricAnnuli h hal).coordinates hn hr hv hvol

end Measured

end StationaryEnds.RiemannianAppendix.Blowdown
