module

public import StationaryEnds.RiemannianAppendix.GramTransform
public import StationaryEnds.RiemannianAppendix.TubeIntegration

/-!
# The induced area in a regular face parameter

The derivative of a graph chart maps onto the full tangent plane.
Projection back to its parameters computes the Jacobian of every
overlap, including a measurable cell meeting its boundary.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

/-- Parameters restricted to a measurable cell of a face. Smoothness
into the face holds on a neighborhood of the cell. -/
structure Parameters (Φ : E3 ≃ₜ X) {S : Set X} (P : Side S) where
  u : Plane → E3
  K : Set Plane
  compact : IsCompact K
  cell : Set Plane
  measurable : MeasurableSet cell
  subset : cell ⊆ K
  inj : InjOn u cell
  regular : ∀ z ∈ K, ContDiffAt ℝ 1 u z
  belongs : ∀ z ∈ cell, ∀ᶠ y in 𝓝 z, Φ (u y) ∈ frontier P.U

namespace Parameters

variable (A : Parameters Φ P) (B : FacePatch Φ P)

def element (g : E3 → Bil3) (z : Plane) := PlaneMetric.area (g (A.u z)) (fderiv ℝ A.u z) R

def support := A.u '' A.cell

theorem support_measurable : MeasurableSet A.support :=
  A.measurable.image_of_continuousOn_injOn
    (fun _ hz => (A.regular _ (A.subset hz)).continuousAt.continuousWithinAt) A.inj

theorem support_subset : A.support ⊆ FaceAtlas.face Φ P :=
  image_subset_iff.mpr fun z hz => (A.belongs z hz).self_of_nhds

theorem integrable (C : MetricConnection g) : IntegrableOn (A.element g) A.cell := by
  have h : ContinuousOn (A.element g) A.K := fun z hz =>
    (PlaneMetric.area_continuous (C.smooth.continuous.continuousAt.comp
      (A.regular z hz).continuousAt)
      ((A.regular z hz).continuousAt_fderiv one_ne_zero) R).continuousWithinAt
  exact (h.integrableOn_compact A.compact).mono_set A.subset

variable [BorelSpace X] [LocallyConnectedSpace X] (L : MetricFace C Φ μ P)

include L in
theorem tangent {z : Plane} (hz : z ∈ A.cell) (v : Plane) :
    fderiv ℝ (T.pull Φ) (A.u z) (fderiv ℝ A.u z v) = 0 := by
  have he : T.pull Φ ∘ A.u =ᶠ[𝓝 z] fun _ => T.t :=
    (A.belongs z hz).mono fun _ h => T.boundary L.scale (P.frontier_subset (T.closed L.scale) h)
  have hs : A.u z ∈ T.strip Φ := by
    simpa using GradientFlow.face_strip (Φ := Φ) L.scale L.regular
      (P.frontier_subset (T.closed L.scale) (A.belongs z hz).self_of_nhds)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((L.F.regular _ hs).differentiableAt (by simp))
    ((A.regular _ (A.subset hz)).differentiableAt one_ne_zero),fderiv_const_apply] at h
  exact DFunLike.congr_fun h v

include L in
theorem tangent_plane {y : Plane} (hy : y ∈ B.K) {w : E3}
    (hw : fderiv ℝ (T.pull Φ) (B.B y) w = 0) :
    fderiv ℝ B.B y (B.p w) = w := by
  let U := (fderiv ℝ B.B y).toLinearMap
  let Q := (fderiv ℝ (T.pull Φ) (B.B y)).toLinearMap
  have hi : Function.Injective U := (Function.LeftInverse.injective
    (show Function.LeftInverse B.p U from B.immersion hy))
  have hs : Function.Surjective Q := by
    have hp := L.F.positive _ (B.strip L.scale L.regular hy)
    have he : Q (C.normalized (T.pull Φ) (B.B y)) = 1 := C.normalized_speed hp
    exact fun r => ⟨r • C.normalized (T.pull Φ) (B.B y),by rw [map_smul,he,smul_eq_mul,mul_one]⟩
  have h : LinearMap.range U = LinearMap.ker Q := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact B.tangent L.F L.scale L.regular hy v
    have hn := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs] at hn
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Plane,E3,Module.finrank_prod] at hn ⊢
    omega
  have hm : w ∈ LinearMap.range U := by rw [h]; exact hw
  obtain ⟨v,rfl⟩ := hm
  change fderiv ℝ B.B y (B.p (fderiv ℝ B.B y v)) = _
  rw [B.immersion hy]
  rfl

def coords := B.p ∘ A.u

include L in
theorem change_deriv {z y : Plane} (hz : z ∈ A.cell) (hy : y ∈ B.K) (he : B.B y = A.u z) :
    fderiv ℝ A.u z = (fderiv ℝ B.B y).comp (fderiv ℝ (A.coords B) z) := by
  rw [coords,fderiv_comp z B.p.differentiableAt
    ((A.regular z (A.subset hz)).differentiableAt one_ne_zero),B.p.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangent_plane B L hy (by rw [he]; exact A.tangent L hz v)).symm

include L in
theorem change_area {z y : Plane} (hz : z ∈ A.cell) (hy : y ∈ B.K) (he : B.B y = A.u z) :
    A.element g z = |(fderiv ℝ (A.coords B) z).det| * B.element g y := by
  rw [element, A.change_deriv B L hz hy he, ← he,PlaneMetric.area_comp,PlaneMetric.expansion C]
  rfl

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem sub_measurable {V : Set E3} (hV : MeasurableSet V) :
    MeasurableSet (A.cell ∩ (A.u ⁻¹' V)) := by
  have hc : ContinuousOn A.u A.K := fun _ hz =>
    (A.regular _ hz).continuousAt.continuousWithinAt
  classical
  have hm : Measurable (A.cell.piecewise A.u 0) :=
    (hc.mono A.subset).measurable_piecewise continuous_zero.continuousOn A.measurable
  have he : A.cell ∩ A.u ⁻¹' V = A.cell ∩ (A.cell.piecewise A.u 0) ⁻¹' V := by
    ext z
    by_cases hz : z ∈ A.cell <;> simp [hz]
  rw [he]
  exact A.measurable.inter (hV.preimage hm)

def sub (V : Set E3) (hV : MeasurableSet V) : Parameters Φ P where
  u := A.u
  K := A.K
  compact := A.compact
  cell := A.cell ∩ A.u ⁻¹' V
  measurable := A.sub_measurable hV
  subset := inter_subset_left.trans A.subset
  inj := A.inj.mono inter_subset_left
  regular := A.regular
  belongs _ hz := A.belongs _ hz.1

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem sub_support {V : Set E3} (hV : MeasurableSet V) :
    (A.sub V hV).support = A.support ∩ V := image_inter_preimage _ _ _

end Parameters

end Cut

end StationaryEnds.RiemannianAppendix
