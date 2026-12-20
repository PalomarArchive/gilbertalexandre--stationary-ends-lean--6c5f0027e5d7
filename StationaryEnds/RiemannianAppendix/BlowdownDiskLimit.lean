module

public import StationaryEnds.RiemannianAppendix.BlowdownAngularDevelopment

/-!
# Proposition 17(a) from intrinsic polar data

The assumptions concern the limiting equations and the geometry in
normal disks. Smooth compatibility, the metric of the developed model
and uniform convergence of every derivative follow from these data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X : Type*} [MetricSpace X]

/-- An intrinsic limit on a cylinder, with the link and all of its
normal disks left unspecified. -/
structure DiskLimit (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ) (p : ℕ → E3) where
  link : Type
  [metric : MetricSpace link]
  [meas : MeasurableSpace link]
  M : ErnstBand link
  L : PolarLink link M.K
  equations : M.Equations
  minimizing : L.Minimizing
  arc : L.ArcLength
  U : ℕ → ℝ × link → E3
  inj : ∀ᶠ n in atTop, InjOn (U n) (radii ×ˢ (univ : Set link))
  pointed : ∀ᶠ n in atTop, p n ∈ U n '' (radii ×ˢ (univ : Set link))
  rays : ∀ y : link, Rays Φ o g S U (M.D y) y
  atlas : PolarAtlas L (fun y => (rays y).e)

attribute [instance] DiskLimit.metric DiskLimit.meas

variable {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {p : ℕ → E3}

def DiskLimit.smooth (P : DiskLimit Φ o g S p) : SmoothLimit Φ o g S p where
  link := P.link
  M := P.M
  L := P.L
  equations := P.equations
  minimizing := P.minimizing
  arc := P.arc
  U := P.U
  inj := P.inj
  pointed := P.pointed
  rays := P.rays
  development hK _ hx := P.atlas.development P.minimizing P.arc hK
    (fun y => (P.rays y).normal_injection) (fun y => (P.rays y).link_distance) hx

variable [MeasurableSpace X] {μ : Measure X} {r₀ : ℝ}

/-- Every sequence passing the volume test admits a subsequence with
the indicated limiting property. -/
def Limits (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X)
    (P : (ℕ → ℝ) → (ℕ → E3) → Prop) : Prop :=
  ∀ a > (0:ℝ), ∀ (S : ℕ → ℝ) (p : ℕ → E3), Tendsto S atTop atTop →
    (∀ n, Pass μ Φ o a (S n) (p n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      P (S ∘ σ) (p ∘ σ)

lemma Limits.mono {P Q : (ℕ → ℝ) → (ℕ → E3) → Prop}
    (hc : Limits μ Φ o P) (h : ∀ S p, P S p → Q S p) :
    Limits μ Φ o Q := by
  intro a ha T z hT hz
  obtain ⟨σ,hσ,hs⟩ := hc a ha T z hT hz
  exact ⟨σ,hσ,h _ _ hs⟩

def DiskCompactness (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) : Prop :=
  Limits μ Φ o (fun S p => Nonempty (DiskLimit Φ o g S p))

theorem DiskCompactness.smooth (hc : DiskCompactness μ Φ o g) :
    SmoothCompactness μ Φ o g :=
  Limits.mono (Q := fun S p => Nonempty (SmoothLimit Φ o g S p)) hc
    (fun _ _ h => h.map DiskLimit.smooth)

theorem DiskCompactness.annuli [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    (hc : DiskCompactness μ Φ o g) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    LocalAnnuli μ Φ o (ExtendedJets g) :=
  hc.smooth.annuli h hr hvar

namespace Round

def diskLimit (hS : ∀ n, 0 < S n) (hp : ∀ n, ‖p n‖ = S n) :
    DiskLimit (Homeomorph.refl E3) 0 (fun _ => flatMetric) S p where
  link := Round
  M := cylinder
  L := link
  equations := equations
  minimizing := minimizing
  arc := arc
  U n := dil (S n)
  inj := (smoothLimit hS hp).inj
  pointed := (smoothLimit hS hp).pointed
  rays := rays hS
  atlas := atlas

theorem diskCompactness :
    DiskCompactness volume (Homeomorph.refl E3) 0 (fun _ => flatMetric) := by
  intro a _ S p _ hp
  refine ⟨id,strictMono_id,⟨diskLimit (p := p) (S := S) (fun n => (hp n).1) ?_⟩⟩
  intro n
  simpa using (hp n).2.1

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
