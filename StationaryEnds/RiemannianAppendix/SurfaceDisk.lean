module

public import StationaryEnds.RiemannianAppendix.LocalSurfaceIntegral
public import StationaryEnds.Completion.SurfaceCalculus
public import StationaryEnds.RiemannianAppendix.DegreeChains

/-!
# Smooth coordinate disks on a compact cut face

Each closed disk lies strictly inside a larger graph. The two
inverse identities on neighborhoods allow differentiation up to
the edge and the extension by zero of compactly supported forms.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Blowdown MetricConnection
open scoped ContDiff RealInnerProductSpace

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

structure Disk (Φ : E3 ≃ₜ X) {S : Set X} (P : Side S) extends FacePatch Φ P where
  conn : IsPreconnected K
  twice : ∀ z ∈ K, ContDiffAt ℝ 2 B z
  inverse : ∀ z ∈ K, ∀ᶠ y in 𝓝 (B z), Φ y ∈ frontier P.U → B (p y) = y

namespace Disk

variable (Y : Disk Φ P)

def params : Parameters Φ P where
  u := Y.B
  K := Y.K
  compact := Y.compact
  cell := Y.K
  measurable := Y.compact.measurableSet
  subset := Subset.rfl
  inj := Y.toFacePatch.inj
  regular _ := Y.toFacePatch.smooth
  belongs z hz := (Y.regular z hz).mono fun _ h => h.2.1

def region : Set (FaceAtlas.face Φ P) :=
  Subtype.val ⁻¹' (Y.B '' interior Y.K)

theorem region_subset : Y.region ⊆ Subtype.val ⁻¹' Y.params.support :=
  preimage_mono (image_mono interior_subset)

theorem mem {x : E3} (hx : x ∈ Y.B '' interior Y.K) :
    Y.p x ∈ interior Y.K ∧ Y.B (Y.p x) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [Y.toFacePatch.project (interior_subset hz)]
  exact ⟨hz,rfl⟩

theorem near {x : E3} (hx : x ∈ Y.B '' interior Y.K) :
    ∀ᶠ y in 𝓝 x, y ∈ FaceAtlas.face Φ P → y ∈ Y.B '' interior Y.K := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : Y.p (Y.B z) ∈ interior Y.K := by
    rwa [Y.toFacePatch.project (interior_subset hz)]
  filter_upwards [Y.inverse _ (interior_subset hz),Y.p.continuous.continuousAt
    (isOpen_interior.mem_nhds he)] with y hy h h'
  exact ⟨Y.p y,h,hy h'⟩

theorem region_open : IsOpen Y.region := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact ((continuous_subtype_val.tendsto x).eventually (Y.near hx)).mono
    fun y h => h y.property

theorem frontier_excludes {z : Plane} (hz : z ∈ Y.K) (h : z ∉ interior Y.K) :
    Y.B z ∉ Y.B '' interior Y.K := by
  intro hm
  exact h (by simpa only [Y.toFacePatch.project hz] using (Y.mem hm).1)

theorem immersion {z : Plane} (hz : z ∈ Y.K) (v : Plane) :
    Y.p (fderiv ℝ Y.B z v) = v := Y.toFacePatch.immersion hz v

end Disk

namespace GradientFlow

variable [BorelSpace X] [LocallyConnectedSpace X]
variable (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)
include F hR hw

theorem disk {x : E3} (hx : x ∈ FaceAtlas.face Φ P) :
    ∃ Y : Disk Φ P, x ∈ Y.B '' interior Y.K := by
  have h₀ := P.frontier_subset (T.closed hR) hx
  have hs : x ∈ T.strip Φ := by simpa using face_strip (Φ := Φ) hR hw h₀
  obtain ⟨e,he⟩ := level_linear (F.positive x hs)
  let p : E3 →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ Plane).comp e.toContinuousLinearMap
  let f := fun y => (T.pull Φ y - T.t,p y)
  have hc : ContDiffAt ℝ 2 f x :=
    (((F.regular x hs).of_le (by norm_num : (2:WithTop ℕ∞) ≤ ∞)).sub contDiffAt_const).prodMk
      p.contDiff.contDiffAt
  have hd : HasFDerivAt f e.toContinuousLinearMap x := by
    have h₁ := ((F.regular x hs).differentiableAt (by simp)).hasFDerivAt.sub_const T.t
    refine (h₁.prodMk p.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => Prod.ext (he u).symm rfl
  let D := hc.toOpenPartialHomeomorph f hd (by norm_num)
  have hm : x ∈ D.source := hc.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have hf : f x = (0,p x) := Prod.ext (sub_eq_zero.mpr (T.boundary hR h₀)) rfl
  let B := fun u : Plane => D.symm (0,u)
  have hb : B (p x) = x := by unfold B; rw [← hf]; exact D.left_inv hm
  have ht : (0,p x) ∈ D.target := hf ▸ D.map_source hm
  have hi : ContDiffAt ℝ 2 D.symm (0,p x) := by
    rw [← hf]
    exact hc.to_localInverse hd (by norm_num)
  have hb' : ContDiffAt ℝ 2 B (p x) := hi.comp (p x) (contDiffAt_const.prodMk contDiffAt_id)
  have hn : ∀ᶠ u in 𝓝 (p x), ContDiffAt ℝ 2 B u ∧ Φ (B u) ∈ frontier P.U ∧
      p (B u) = u ∧ B u ∈ D.source := by
    have hφ : Tendsto (Φ ∘ B) (𝓝 (p x)) (𝓝 (Φ x)) := by
      simpa [Function.comp_apply,hb] using
        (Φ.continuous.continuousAt.comp hb'.continuousAt).tendsto
    have hu : ∀ᶠ u : Plane in 𝓝 (p x), ((0:ℝ),u) ∈ D.target :=
      (continuous_const.prodMk continuous_id).continuousAt (D.open_target.mem_nhds ht)
    filter_upwards [hb'.eventually (by norm_num),hφ.eventually (F.toFlow.face_near hw hR hx),hu]
      with u hu hτ hu'
    have he' : f (B u) = (0,u) := D.right_inv hu'
    exact ⟨hu,hτ (sub_eq_zero.mp (congrArg Prod.fst he')),congrArg Prod.snd he',D.map_target hu'⟩
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hn
  let K := closedBall (p x) (δ/2)
  have hk : ∀ u ∈ K, ∀ᶠ z in 𝓝 u, ContDiffAt ℝ 2 B z ∧
      Φ (B z) ∈ frontier P.U ∧ p (B z) = z ∧ B z ∈ D.source :=
    fun u hu => mem_of_superset (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith : δ/2 < δ) hu)) hh
  let A : FacePatch Φ P := ⟨K,isCompact_closedBall _ _,B,p,fun u hu => (hk u hu).mono
    fun _ h => ⟨h.1.of_le (by norm_num),h.2.1,h.2.2.1⟩⟩
  refine ⟨⟨A,(convex_closedBall (p x) (δ/2)).isPreconnected,fun z hz => (hk z hz).self_of_nhds.1,?_⟩,
    p x,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by positivity)),hb⟩
  intro z hz
  filter_upwards [D.open_source.mem_nhds (hk z hz).self_of_nhds.2.2.2] with y hy hy'
  have hfy : f y = (0,p y) := Prod.ext
    (sub_eq_zero.mpr (T.boundary hR (P.frontier_subset (T.closed hR) hy'))) rfl
  change D.symm (0,p y) = y
  rw [← hfy]
  exact D.left_inv hy

end GradientFlow

end Cut

end StationaryEnds.RiemannianAppendix
