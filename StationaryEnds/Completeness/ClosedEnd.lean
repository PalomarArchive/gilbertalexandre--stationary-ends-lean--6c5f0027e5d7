module

public import StationaryEnds.Completeness.MatrixCompleteness
public import StationaryEnds.RiemannianAppendix.AnnularPropagation

/-!
# The closed exterior as a manifold with compact spherical boundary

The inclusion into Euclidean space is a single global ambient chart.
Its restriction to the interior is an open coordinate patch. This
model allows verification of sharpness on the entire vacuum manifold,
with no field equations to check in a filling.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

namespace ClosedEnd
variable {R : ℝ}


def outer (R : ℝ) := {x : E3 | R ≤ ‖x‖}

lemma closed_outer (R : ℝ) : IsClosed (outer R) :=
  isClosed_le continuous_const continuous_norm

instance (R : ℝ) : LocallyCompactSpace (outer R) := (closed_outer R).locallyCompactSpace

instance (R : ℝ) : PreconnectedSpace (outer R) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  by_cases hR : R ≤ 0
  · rw [show outer R = univ by ext x; exact iff_of_true (hR.trans (norm_nonneg x)) trivial]
    exact isPreconnected_univ
  exact preconnected_norm_shell (I := Ici R) isPreconnected_Ici
    (fun _ h => (lt_of_not_ge hR).trans_le h)

def point (R : ℝ) : outer R :=
  ⟨|R| • EuclideanSpace.single 0 1, by
    change R ≤ ‖|R| • (EuclideanSpace.single 0 1 : E3)‖
    simpa [norm_smul] using le_abs_self R⟩

instance (R : ℝ) : Nonempty (outer R) := ⟨point R⟩

def place (R : ℝ) (x : E3) : outer R :=
  if h : R ≤ ‖x‖ then ⟨x,h⟩ else point R

lemma place_val (h : R ≤ ‖v‖) : (place R v).val = v := by simp [place,h]

lemma place_inverse (x : outer R) : place R x.val = x := Subtype.ext (place_val x.property)

lemma place_continuous (R : ℝ) : ContinuousOn (place R) (outer R) := by
  rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
  exact continuousOn_id.congr (fun _ h => place_val h)

def patch (R : ℝ) : OpenPartialHomeomorph E3 (outer R) where
  toFun := place R
  invFun := Subtype.val
  source := {x | R < ‖x‖}
  target := {x | R < ‖x.val‖}
  map_source' x hx := by
    change R < ‖x‖ at hx
    change R < ‖(place R x).val‖
    rwa [place_val hx.le]
  map_target' _ hx := hx
  left_inv' _ hx := place_val (le_of_lt hx)
  right_inv' _ _ := place_inverse _
  continuousOn_toFun := (place_continuous R).mono fun x hx => (show R < ‖x‖ from hx).le
  continuousOn_invFun := continuous_subtype_val.continuousOn
  open_source := isOpen_lt continuous_const continuous_norm
  open_target := isOpen_lt continuous_const continuous_subtype_val.norm

lemma place_near (hv : R < ‖v‖) : Subtype.val ∘ place R =ᶠ[𝓝 v] id := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hv)] with y hy
  exact place_val hy.le

lemma place_derivative (hv : R < ‖v‖) :
    fderiv ℝ (Subtype.val ∘ place R) v = ContinuousLinearMap.id ℝ E3 :=
  (place_near hv).fderiv_eq.trans fderiv_id

lemma compact_boundary (R : ℝ) : IsCompact {x : outer R | ‖x.val‖ = R} := by
  have he : {x : outer R | ‖x.val‖ = R} = place R '' sphere 0 R := by
    ext x
    constructor
    · intro hx
      exact ⟨x.val,by simpa [mem_sphere] using hx,place_inverse _⟩
    rintro ⟨v,hv,rfl⟩
    have h : ‖v‖ = R := by simpa [mem_sphere] using hv
    change ‖(place R v).val‖ = R
    rwa [place_val h.ge]
  rw [he]
  apply (isCompact_sphere _ _).image_of_continuousOn
  apply (place_continuous R).mono
  intro v hv
  exact (show ‖v‖ = R by simpa [mem_sphere] using hv).ge

def atlas (R : ℝ) : Atlas Unit (outer R) where
  patch _ := patch R
  boundary := {x | ‖x.val‖ = R}
  compact := compact_boundary R
  interior _ _ h := (show R < _ from h).ne'
  cover x hx := ⟨(),by
    change R < ‖x.val‖
    exact lt_of_le_of_ne x.property (Ne.symm hx)⟩
  smooth _ _ v hv _ := by
    change ContDiffAt ℝ ∞ (Subtype.val ∘ place R) v
    exact contDiffAt_id.congr_of_eventuallyEq (place_near hv)

lemma atlas_change (i j : Unit) (hv : R < ‖v‖) :
    (atlas R).change i j v = v ∧
      fderiv ℝ ((atlas R).change i j) v = ContinuousLinearMap.id ℝ E3 :=
  ⟨place_val hv.le,place_derivative hv⟩

def geometry (R : ℝ) (C : MetricConnection g) : Riemannian (atlas R) where
  form _ := g
  smooth _ _ _ := C.smooth.contDiffAt
  symm _ _ _ := C.symm _
  pos _ _ _ := C.pos _
  change i j v hv u w := by
    obtain ⟨he,hd⟩ := atlas_change i j (show R < ‖v‖ from hv.1)
    rw [he,hd]
    rfl

lemma tendsto_val (R : ℝ) : Tendsto Subtype.val (cocompact (outer R)) (cocompact E3) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  have hk : IsCompact (Subtype.val ⁻¹' K : Set (outer R)) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    rw [image_preimage_eq_inter_range,Subtype.range_coe]
    exact hK.inter_right (closed_outer _)
  exact hk.compl_mem_cocompact

lemma tendsto_place (R : ℝ) : Tendsto (place R) (cocompact E3) (cocompact (outer R)) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  filter_upwards [(hK.image continuous_subtype_val).compl_mem_cocompact,
    (isCompact_closedBall (0:E3) R).compl_mem_cocompact] with v hv hv'
  have h : R ≤ ‖v‖ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at hv'
    exact hv'.le
  exact fun h' => hv ⟨_,h',place_val h⟩

end ClosedEnd

end StationaryEnds.Completeness.Full
