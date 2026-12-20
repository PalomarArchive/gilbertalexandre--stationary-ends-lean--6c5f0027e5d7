module

public import StationaryEnds.RiemannianAppendix.TubeMeasure
public import StationaryEnds.RiemannianAppendix.TangentCurvature

/-!
# Collars from the metric and the regular level

Only the Gauss--Bonnet formula for a closed connected orientable
surface is used here as a topological input. The flow, area measure,
Gauss equation, volume distortion, integrability and change of
variables all come from the metric and the distance average.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w L : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

namespace FaceAtlas

def intrinsic (T : RegularCut o R a D w) (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (x : E3) :=
  let f := T.pull Φ
  let u := C.axis f x 0
  let v := C.axis f x 1
  R^2 * g x (C.surfaceCurvature f x u v v) u

/-- The integral on the right is over the induced area of the
embedded face. Its integrand is the curvature of the projected
connection of the tangent bundle. -/
def GaussBonnet (A : FaceAtlas Φ P) (C : MetricConnection g) : Prop :=
  ∃ n : ℕ, 2 * π * (2 - 2 * (n : ℝ)) =
    ∫ x : face Φ P, intrinsic T C Φ x.val ∂A.area g


variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)

include F hR hw

theorem intrinsic_eq {x : E3} (hx : Φ x ∈ frontier T.core) :
    intrinsic T C Φ x = T.levelK C Φ (Φ x) := by
  have hs : x ∈ T.strip Φ := by simpa using GradientFlow.face_strip (Φ := Φ) hR hw hx
  dsimp only [intrinsic,RegularCut.levelK]
  rw [C.intrinsic_level (F.regular _ hs) (F.positive _ hs),Φ.symm_apply_apply]

theorem curvature_continuous :
    Continuous (fun x : face Φ P => intrinsic T C Φ x.val) := by
  have he : (fun x : face Φ P => intrinsic T C Φ x.val) =
      fun x => R^2 * C.levelCurvature (T.pull Φ) x.val := by
    funext x
    rw [intrinsic_eq F hR hw (P.frontier_subset (T.closed hR) x.property),
      RegularCut.levelK,Φ.symm_apply_apply]
  rw [he,continuous_iff_continuousAt]
  intro x
  have hx : Φ x.val ∈ frontier T.core := P.frontier_subset (T.closed hR) x.property
  have heq : T.pull Φ x.val = T.t := T.boundary hR hx
  have hs : T.strip Φ ∈ 𝓝 x.val := by
    have ht : |T.pull Φ x.val - T.t| < w/20 := by rw [heq,sub_self,abs_zero]; positivity
    exact ((T.cont.comp Φ.continuous).sub continuous_const).abs.continuousAt (ge_mem_nhds ht)


  have hf : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ (T.pull Φ) y := by
    filter_upwards [hs] with y hy
    exact F.regular y hy
  have hk := C.level_continuous hf (F.positive _ (mem_of_mem_nhds hs))
  exact continuousAt_const.mul (hk.comp continuous_subtype_val.continuousAt)

variable [ProperSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

def build (A : FaceAtlas Φ P) (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)
    (h : Physical μ Φ g) (hb : A.GaussBonnet C) : Face P where
  S := face Φ P
  Γ := Empty
  area := A.area g
  length := 0
  finite := A.finite_area C.smooth.continuous
  n := 1
  genus _ := hb.choose
  boundary _ := 0
  K x := intrinsic T C Φ x.val
  k := Empty.elim
  intK := by
    have := A.finite_area C.smooth.continuous
    have := isCompact_iff_compactSpace.mp (compact hR P Φ)
    exact (curvature_continuous F hR hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intk := integrable_zero_measure
  gaussBonnet := by simpa using hb.choose_spec
  e x := Φ x.val
  embed := Φ.toMeasurableEquiv.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet)
  image := by
    rw [show (fun x : face Φ P => Φ x.val) = Φ ∘ Subtype.val from rfl,
      range_comp,Subtype.range_coe,face,image_preimage_eq _ Φ.surjective]
  positive := A.positive F hR hw h
  one := rfl
  closed _ := rfl
  empty := inferInstance

end FaceAtlas
/-- Bounds for the actual metric, measured on the regular strip in
the units of the cut. -/
structure RegularCut.Bounds (T : RegularCut o R a D w) (C : MetricConnection g)
    (Φ : E3 ≃ₜ X) (L : ℝ) : Prop where
  grad : ∀ x ∈ T.strip Φ, T.q (Φ x) ≤ L
  ambient : ∀ x ∈ T.strip Φ, |T.sectional C Φ (Φ x)| ≤ L
  hessian : ∀ x ∈ T.strip Φ, ∀ i j, |T.metricHessian C Φ (Φ x) i j| ≤ L

namespace GradientFlow

variable [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

def collars (F : GradientFlow C Φ T) (hR : 0 < R) (hw : 0 < w)
    (h : Physical μ Φ g) (hl : T.Bounds C Φ L)
    (A : ∀ P : Side T.core, FaceAtlas Φ P) (hb : ∀ P, (A P).GaussBonnet C) :
    Collars μ T L where
  toFlow := F.toFlow
  T P := (A P).build F hR hw h (hb P)
  sec := T.sectional C Φ
  h := T.metricHessian C Φ
  grad x hx := by simpa using hl.grad _ (face_strip hR hw hx)
  ambient x hx := by simpa using hl.ambient _ (face_strip hR hw hx)
  hessian x hx i j := by
    have hs : Φ.symm x ∈ T.strip Φ := by simpa [RegularCut.strip,RegularCut.pull]
    simpa using hl.hessian _ hs i j
  gauss P z := by
    have hx : Φ z.val ∈ frontier T.core := P.frontier_subset (T.closed hR) z.property
    have hs : z.val ∈ T.strip Φ := by simpa using face_strip (Φ := Φ) hR hw hx
    exact (FaceAtlas.intrinsic_eq F hR hw hx).trans (F.curvature_eq hR hs)
  J := F.J
  initial x _ := F.J_zero x
  positive _ hx s _ := F.J_pos hR hw hx s
  evolve _ hx _ hs := F.evolve hR hw hx hs
  integrable P := (A P).integrable F hR hw
  change P := (A P).volume_formula F hR hw h

theorem exists_collars (ha : SmoothAverage C Φ T.toSmoothing)
    (hR : 0 < R) (hw : 0 < w) (hw' : w ≤ 1) (hD : 0 < D)
    (h : Physical μ Φ g) (hl : T.Bounds C Φ L)
    (hb : ∀ P : Side T.core, ∀ A : FaceAtlas Φ P, A.GaussBonnet C) :
    Nonempty (Collars μ T L) := by
  obtain ⟨F⟩ := ha.flow hR hw hw' hD
  let A := fun P : Side T.core => Classical.choice (F.atlas hR hw P)
  exact ⟨F.collars hR hw h hl A (fun P => hb P (A P))⟩

end GradientFlow

end Cut

end StationaryEnds.RiemannianAppendix
