module

public import StationaryEnds.RiemannianAppendix.BlowdownGaussLimit
public import StationaryEnds.RiemannianAppendix.BlowdownDiskLimit

/-!
# From physical curvature convergence to annular coordinates

The link is shown to have unit curvature by integration in the original
end. The round limit then carries the constant normalized Ernst solution
with its Euclidean polar measure. No convergence of the potentials or
prior weak limit equations are required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Completion.Coupled.Ernst

variable {X : Type*} [MetricSpace X] {g : E3 → Bil3}

structure CurvatureDisk (Φ : E3 ≃ₜ X) (o : X) (C : MetricConnection g)
    (v w : E3 → ℝ) (S : ℕ → ℝ) (p : ℕ → E3) where
  link : Type
  [metric : MetricSpace link]
  [compact : CompactSpace link]
  [meas : MeasurableSpace link]
  [borel : BorelSpace link]
  K : link → ℝ
  D : link → RadialJacobi
  U : ℕ → ℝ × link → E3
  B : PhysicalBand Φ o g S U D
  pointed : ∀ᶠ n in atTop, p n ∈ U n '' cylinder radii link
  curvature : B.Curvature C v w K
  L : PolarLink link K
  minimizing : L.Minimizing
  arc : L.ArcLength
  atlas : PolarAtlas L (fun y => (B.rays y).e)

attribute [instance] CurvatureDisk.metric CurvatureDisk.compact
    CurvatureDisk.meas CurvatureDisk.borel

variable {Φ : E3 ≃ₜ X} {o : X} {S : ℕ → ℝ} {p : ℕ → E3} {C : MetricConnection g}
  {v w : E3 → ℝ}

namespace CurvatureDisk

variable (P : CurvatureDisk Φ o C v w S p)

def polar (x : model) : band × P.link := (⟨‖(x:E3)‖,x.property⟩,P.L.point x)

lemma continuous_polar (hK : ∀ y, P.K y = 1) : Continuous P.polar := by
  have hc : ContinuousOn P.L.point model := by
    intro x hx
    obtain ⟨a,_,ha,he⟩ := P.atlas.development P.minimizing P.arc hK
      (fun y => (P.B.rays y).normal_injection) (fun y => (P.B.rays y).link_distance) hx
    have ht := ((P.B.rays (P.L.point x)).patch ‖x‖ hx).map_cont.continuousAt.comp
      (show ContinuousAt a x from ha.self_of_nhds.continuousAt)
    have hh : (fun z => (normalMap ‖x‖ (P.B.rays (P.L.point x)).e (a z)).2) =ᶠ[𝓝 x]
        P.L.point := he.mono fun z hz => (congrArg Prod.snd hz).symm
    exact (ht.snd.congr hh).continuousWithinAt
  exact (continuous_subtype_val.norm.subtype_mk _).prodMk
    (continuousOn_iff_continuous_domRestrict.mp hc)

lemma surjective_polar (hK : ∀ y, P.K y = 1) : Function.Surjective P.polar := by
  rintro ⟨t,y⟩
  obtain ⟨x,hx,he⟩ := (P.minimizing.coordinates hK band
    (fun _ ht => band_pos ht)).surjOn (show (t.val,y) ∈ band ×ˢ (univ : Set P.link)
      from ⟨t.property,mem_univ _⟩)
  have hv := congrArg Prod.snd he
  exact ⟨⟨x,hx⟩,Prod.ext (Subtype.ext (congrArg Prod.fst he)) hv⟩

def limit : ErnstBand P.link where
  ν := Measure.map P.polar ((volume : Measure E3).comap (Subtype.val : model → E3))
  D := P.D
  V _ _ := 1
  W _ _ := 0
  dV _ := 0
  dW _ := 0
  K := P.K

lemma equations (hq : ∀ y, (P.D y).Quadratic) (hK : ∀ y, P.K y = 1) :
    P.limit.Equations where
  open_pos := by
    have := Measure.IsOpenPosMeasure.comap volume model_open.isOpenEmbedding_subtypeVal
    exact (P.continuous_polar hK).isOpenPosMeasure_map (P.surjective_polar hK)
  positive _ := one_pos
  cv := continuous_const
  ce := by simp [limit]; exact continuous_const
  along t _ _ := ⟨hasDerivAt_const t 1,hasDerivAt_const t 0⟩
  radial t y := by
    simp [limit,ErnstBand.ricci,((hq y).shape t.property).2.2.2]
  weak := by
    intro χ _ _ _ ψ ψ' _ _
    have he : P.limit.testDensity χ ψ ψ' = fun _ => 0 := by
      funext p
      simp [ErnstBand.testDensity,limit]
    rw [he]
    simp
  gauss y := by
    obtain ⟨ha,hc,hb,_⟩ := (hq y).shape band_one
    norm_num [limit,ErnstBand.ricci,hK,ha,hc,hb]

def disk [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ}
    (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop)
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) : DiskLimit Φ o g S p where
  link := P.link
  M := P.limit
  L := P.L
  equations := by
    let : Nonempty P.link := ⟨P.L.north⟩
    exact P.equations (fun y => (P.B.rays y).quadratic hp hg hS hal)
      (P.curvature.curvature hp hS hal hg he)
  minimizing := P.minimizing
  arc := P.arc
  U := P.U
  inj := P.B.inj
  pointed := P.pointed
  rays := P.B.rays
  atlas := P.atlas

end CurvatureDisk

variable [MeasurableSpace X] {μ : Measure X} {r₀ : ℝ}

def CurvatureCompactness (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X)
    (C : MetricConnection g) (v w : E3 → ℝ) : Prop :=
  Limits μ Φ o (fun S p => Nonempty (CurvatureDisk Φ o C v w S p))

namespace CurvatureCompactness

variable [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

theorem disk (hc : CurvatureCompactness μ Φ o C v w) (hp : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    DiskCompactness μ Φ o g := by
  intro a ha S p hS h
  obtain ⟨σ,hσ,⟨P⟩⟩ := hc a ha S p hS h
  exact ⟨σ,hσ,⟨P.disk hp (hS.comp hσ.tendsto_atTop) hal hg he⟩⟩

theorem measured (hc : CurvatureCompactness μ Φ o C v w) (hp : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) : Measured μ Φ o g :=
  (hc.disk hp hal hg he).smooth.measured hp hg hal

theorem annuli (hc : CurvatureCompactness μ Φ o C v w) (hp : Physical μ Φ g)
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (he : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    LocalAnnuli μ Φ o (ExtendedJets g) :=
  (hc.measured hp hal hg he).annuli hp hal

end CurvatureCompactness

end StationaryEnds.RiemannianAppendix.Blowdown
