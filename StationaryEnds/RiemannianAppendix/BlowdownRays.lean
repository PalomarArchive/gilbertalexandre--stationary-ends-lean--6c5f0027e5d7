module

public import StationaryEnds.RiemannianAppendix.BlowdownPullback

/-!
# The limiting radial families and normal coordinates

The geometric input here concerns the metric in separate normal disks.
All orders of its derivatives are bounded, but only the coefficients
are known to converge. The limit has the radial Gauss identity and the
first variation along each fixed transverse direction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {Φ : E3 ≃ₜ X}
  {g : E3 → Bil3} {U : ℕ → ℝ × Y → E3} {S : ℕ → ℝ}
  {D : RadialJacobi} {y : Y}

/-- A family of normal coordinates based at one point of the unit link.
Use the same angular coordinates in every radial level. The coordinate
derivative of the relative radial parameter is scaled by the base radius. -/
structure Rays (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (D : RadialJacobi) (y : Y) where
  e : Plane → Y
  origin : e 0 = y
  cont : Continuous e
  normal : ∀ᶠ d in 𝓝[>] (0:ℝ), e '' closedBall 0 d = closedBall y d
  H : ℝ → E3 → Bil3
  param : ∀ t ∈ band, Parametrization g S (fun n => U n ∘ normalMap t e) (H t)
  bounded : ∀ t (ht : t ∈ band), (param t ht).bounded
  pos : ∀ t ∈ band, ∀ v, v ≠ 0 → 0 < H t 0 v v
  area : ∀ t ∈ band, density (H t 0) = t * D.J t / D.J 1
  gauss : ∀ t (ht : t ∈ band), ∀ x ∈ (param t ht).K, ∀ v,
    H t x v v = (t * (split v).1)^2 + H t x (transverse v) (transverse v)
  unit : ∀ v, H 1 0 (transverse v) (transverse v) = ‖(split v).2‖^2
  variation : ∀ v, D.Variation (fun t => H t 0 (transverse v) (transverse v))
  radius : ∀ t (ht : t ∈ band), TendstoUniformlyOn
    (fun n u => dist (Φ (U n (normalMap t e u))) o / S n)
    (fun u => (normalMap t e u).1) atTop (param t ht).K

namespace Rays

variable (A : Rays Φ o g S U D y)

def patch (t : ℝ) (ht : t ∈ band) : Gaussian Φ o g S U D t y where
  e := A.e
  origin := A.origin
  normal := A.normal
  H := A.H t
  param := A.param t ht
  area := A.area t ht
  cont := A.cont
  pos := A.pos t ht
  gauss := A.gauss t ht
  radius := A.radius t ht

lemma isotropic (hq : D.Quadratic) {t : ℝ} (ht : t ∈ band) (v : E3) :
    A.H t 0 v v = t^2 * ‖v‖^2 := by
  rw [A.gauss t ht _ (mem_of_mem_nhds (A.param t ht).center),
    hq.cone (A.variation v) ht,A.unit,split_norm]
  ring

include A in
theorem quadratic [MeasurableSpace X] {μ : Measure X} [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]
    (h : Physical μ Φ g) (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    {r₀ : ℝ} (hal : AlignedNormals μ o r₀) : D.Quadratic := by
  obtain ⟨v,_,hvol,_⟩ := hal.endNormals.limit
  exact quadratic_of_measured (U := fun n => Φ ∘ U n) (y := y) hS hal hvol
    (fun t ht => (A.patch t ht).neighborhood h hg (band_pos ht) hS)
    (fun t ht => (A.patch t ht).growth (band_pos ht) h hS)

lemma normal_injection : ∃ r > 0, InjOn A.e (closedBall 0 r) := by
  let P := A.param 1 band_one
  let f (w : Plane) := split.symm ((0:ℝ),w)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by
    change split.symm 0 = 0
    simp
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.preimage_mem_nhds (show P.K ∈ 𝓝 (f 0) by rw [h0]; exact P.center))
  obtain ⟨n,hn⟩ := P.inj.exists
  refine ⟨r,hr,?_⟩
  intro v hv w hw he
  have hf : f v = f w := by
    apply hn (hs hv) (hs hw)
    simp [normalMap,f,he]
  simpa [f] using congrArg split hf

lemma link_distance :
    ∀ᶠ w in 𝓝 (0:Plane), dist (A.e w) y = ‖w‖ := by
  obtain ⟨r,hr,hi⟩ := A.normal_injection
  have hd := eventually_nhdsWithin_iff.mp A.normal
  obtain ⟨s,hs,h⟩ := nhds_basis_closedBall.mem_iff.mp hd
  have h₀ (d : ℝ) (hp : 0 < d) (hle : d ≤ s) :
      A.e '' closedBall 0 d = closedBall y d :=
    h (show d ∈ closedBall (0:ℝ) s by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]
      exact hle) hp
  filter_upwards [closedBall_mem_nhds (0:Plane) (lt_min hr hs)] with w hw
  by_cases he : w = 0
  · simp [he,A.origin]
  have hp := norm_pos_iff.mpr he
  rw [mem_closedBall,dist_zero_right,le_min_iff] at hw
  refine le_antisymm (mem_closedBall.mp ?_) ?_
  · rw [← h₀ _ hp hw.2]
    exact ⟨w,mem_closedBall.mpr (by rw [dist_zero_right]),rfl⟩
  · by_contra! hlt
    obtain ⟨d,hd,hd'⟩ := exists_between hlt
    have hd₀ := dist_nonneg.trans_lt hd
    have hc : A.e w ∈ closedBall y d := mem_closedBall.mpr hd.le
    rw [← h₀ _ hd₀ (hd'.le.trans hw.2)] at hc
    obtain ⟨u,hu,hu'⟩ := hc
    have hu'' := hi (closedBall_subset_closedBall (hd'.le.trans hw.1) hu)
      (mem_closedBall.mpr (by rw [dist_zero_right]; exact hw.1)) hu'
    rw [hu'',mem_closedBall,dist_zero_right] at hu
    exact hd'.not_ge hu

end Rays

end StationaryEnds.RiemannianAppendix.Blowdown
