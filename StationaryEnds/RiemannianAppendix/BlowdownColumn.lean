module

public import StationaryEnds.RiemannianAppendix.BlowdownSlice
public import StationaryEnds.RiemannianAppendix.BlowdownAxes

/-!
# Volume saturation on a coordinate column

The determinant of the rescaled metric on each ray follows from the
measured contractions and the normalization at radius one. The Jacobi
determinant and its radial derivatives are not assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Chart

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {y : Y}

structure Column (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (y : Y) where
  e : Plane → Y
  origin : e 0 = y
  cont : Continuous e
  normal : ∀ᶠ d in 𝓝[>] (0:ℝ), e '' closedBall 0 d = closedBall y d
  H : ℝ → E3 → Bil3
  slice : ∀ t ∈ band, Slice Φ o g S U e t (H t)
  unit : ∀ v, H 1 0 (transverse v) (transverse v) = ‖(split v).2‖^2

namespace Column

variable (A : Column Φ o g S U y)

def disk (t : ℝ) (ht : t ∈ band) : RadialDisk Φ o g S U t y :=
  ⟨A.e,A.origin,A.normal,A.H t,(A.slice t ht).param,A.cont,
    (A.slice t ht).pos,(A.slice t ht).gauss,(A.slice t ht).radius⟩

lemma flat (C : MetricConnection g) : A.H 1 0 = flatMetric := by
  let P := A.slice 1 band_one
  have hs (v w : E3) := (P.symmetric C).self_of_nhds v w
  refine symmetric_limit (B := fun _ => A.H 1 0) tendsto_const_nhds (fun _ => hs) ?_
  intro v
  rw [P.gauss 0 (mem_of_mem_nhds P.param.center),A.unit,one_mul,split_norm]

variable [MeasurableSpace X] {μ : Measure X} {t : ℝ}

theorem volume (ht : t ∈ band) (h : Physical μ Φ g) (hS : Tendsto S atTop atTop) :
    Growth μ S (box (fun n => Φ ∘ U n) t y) (2 * π * density (A.H t 0)) := by
  have hg := (A.slice t ht).param.local_growth h hS
  apply (show Tendsto _ _ _ from hg).congr'
  have he : ∀ᶠ p in mesh, A.e '' closedBall 0 p.1 = closedBall y p.1 :=
    eventually_curry_iff.mpr (A.normal.mono fun _ hh => Eventually.of_forall fun _ => hh)
  filter_upwards [he] with p hp
  simp only [mass,box,Set.image_comp,normalMap_image (band_pos ht) hp]

theorem area [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    (C : MetricConnection g) (h : Physical μ Φ g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) {r₀ : ℝ} (hal : AlignedNormals μ o r₀) (ht : t ∈ band) :
    density (A.H t 0) = t^3 := by
  obtain ⟨v,_,hv,_⟩ := hal.endNormals.limit
  let f (r : ℝ) := 2 * π * density (A.H r 0)
  have hd (s : ℝ) (hs : s ∈ band) : HasDerivAt (fun r => f r / r^3) 0 s := by
    obtain ⟨G⟩ := (A.disk _ hs).neighborhood h hg (band_pos hs) hS
    apply (hasDerivAt_const s (f s / s^3)).congr_of_eventuallyEq
    filter_upwards [G.good_near s y,band_open.mem_nhds hs] with r hr hr'
    exact G.normalized_density (f := f) hS hal hv (band_pos hs) (band_pos hr')
      (G.good_self s y) hr (A.volume hs h hS) (A.volume hr' h hS)
  have he := RadialJacobi.ray_const hd ht
  unfold f at he
  rw [A.flat C,density_flat] at he
  have hu := band_pos ht
  have hπ := Real.pi_pos
  field_simp at he
  exact he

end Column

end StationaryEnds.RiemannianAppendix.Blowdown
