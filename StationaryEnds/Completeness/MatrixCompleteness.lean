module

public import StationaryEnds.Completeness.UnitEscape

/-!
# A matrix statement of the arbitrary-manifold theorem

The geodesic equation can be written directly with the same four by
four coefficient matrices as the vacuum Ricci tensor. The conformal
power appears explicitly in the escaping-curve test.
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

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

open scoped Matrix

def ProductMetric.matrix (S : ProductMetric G) (i : I) :=
  stat4 (inCoords (S.lapse i)) (S.shift i) (inCoords (chartMetric (G.form i)))

def MatrixGeo (A : Atlas I X) (V : I → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ → ℝ × X) (t : ℝ) :=
  ∃ i, ∀ᶠ s in 𝓝 t, (c s).2 ∈ (A.patch i).target ∧
    let q := patchCoord A i ∘ c
    let B := fun x u w : Event => vector u ⬝ᵥ V i (vector x) *ᵥ vector w
    HasDerivAt q (deriv q s) s ∧ DifferentiableAt ℝ (deriv q) s ∧
      ∀ w, HasDerivAt (fun r => B (q r) (deriv q r) w)
        (fderiv ℝ (fun y => B y (deriv q s) (deriv q s)) (q s) w / 2) s

def MatrixComplete (A : Atlas I X) (V : I → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
  let arrives := fun c : ℝ → ℝ × X => ∃ z, Tendsto c (𝓝[>] (0:ℝ)) (𝓝 z) ∧
    (z.2 ∈ A.boundary ∨ ∃ d : ℝ → ℝ × X, d 0 = z ∧ MatrixGeo A V d 0 ∧ d =ᶠ[𝓝[>] (0:ℝ)] c)
  ∀ a b : ℝ, a < b → ∀ c : ℝ → ℝ × X, (∀ t ∈ Ioo a b, MatrixGeo A V c t) →
    arrives (fun t => c (a+t)) ∧ arrives (fun t => c (b-t))

def NoFiniteEscape (G : Riemannian A) (V : X → ℝ) (p : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ d : ℝ → X, Tendsto d (𝓝[>] 0) (cocompact X) →
    (∀ t ∈ Ioo (0:ℝ) b, ∃ i, ∀ᶠ s in 𝓝 t, d s ∈ (A.patch i).target ∧
      let q := (A.patch i).symm ∘ d
      ContDiffAt ℝ ∞ q s ∧ V (d s) ^ (-p) * G.form i (q s) (deriv q s) (deriv q s) = 1) → False

lemma matrix_diagonal (S : ProductMetric G) {x : Event} (hx : x.2 ∈ (A.patch i).source)
    (u w : Event) :
    fderiv ℝ (fun y => S.spacetime i y u u) x w = fderiv ℝ (S.spacetime i) x w u u := by
  have hc := hasFDerivAt_const (𝕜 := ℝ) u x
  have hd := ((((S.smooth_space hx).differentiableAt (by simp)).hasFDerivAt.clm_apply hc).clm_apply hc)
  rw [hd.fderiv]
  simp

lemma matrix_geo_iff (S : ProductMetric G) : MatrixGeo A S.matrix c t ↔ GeoAt S c t := by
  simp only [MatrixGeo,ProductMetric.matrix,coordinate_pair]
  change (∃ i, ∀ᶠ s in 𝓝 t, (c s).2 ∈ (A.patch i).target ∧
    let q := patchCoord A i ∘ c
    HasDerivAt q (deriv q s) s ∧ DifferentiableAt ℝ (deriv q) s ∧
      ∀ w, HasDerivAt (fun r => S.spacetime i (q r) (deriv q r) w)
        (fderiv ℝ (fun y => S.spacetime i y (deriv q s) (deriv q s)) (q s) w / 2) s) ↔ _
  unfold GeoAt Solves
  simp only [← eventually_and,affineAt_iff]
  apply exists_congr
  intro i
  refine eventually_congr (Eventually.of_forall fun s => ?_)
  apply and_congr_right
  intro hs
  have hv : ((patchCoord A i ∘ c) s).2 ∈ (A.patch i).source := (A.patch i).map_target hs
  simp only [matrix_diagonal S hv]

lemma matrix_complete_iff (S : ProductMetric G) :
    MatrixComplete A S.matrix ↔ AffineComplete S := by
  simp only [MatrixComplete,matrix_geo_iff,AffineComplete,Arrives]

lemma no_escape_power_iff (S : ProductMetric G) (p : ℝ) :
    NoFiniteEscape G S.norm p ↔ NoUnitEscape (S.conformal p) := by
  unfold NoFiniteEscape NoUnitEscape UnitSpeed
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  apply imp_congr_left
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  apply exists_congr
  intro i
  refine eventually_congr (Eventually.of_forall fun s => ?_)
  apply and_congr_right
  intro hs
  dsimp
  rw [S.power p ((A.patch i).map_target hs),(A.patch i).right_inv hs,
    smul_apply,smul_apply,smul_eq_mul]

lemma Riemannian.vacuum_of_ricci (G : Riemannian A) {V : E3 → ℝ} {a : Coords → Coords}
    (hv : v ∈ (A.patch i).source) (h₁ : 0 < V v) (h₂ : ContDiffAt ℝ ∞ V v)
    (h₃ : ContDiffAt ℝ ∞ a v.ofLp)
    (hr : let B := stat4 (inCoords V) a (inCoords (chartMetric (G.form i)))
          ∀ j k, StationaryEnds.ricci B (fun p => (B p)⁻¹) j k (Fin.cons (0:ℝ) v.ofLp) = 0) :
    RawVacuumAt (chartMetric (G.form i)) V a v := by
  refine ⟨?_,h₁,?_,h₂,h₃,hr⟩
  · obtain ⟨g',C,_,he⟩ := G.model hv
    have hh : chartMetric g' v = chartMetric (G.form i) v := by
      unfold chartMetric
      rw [he.self_of_nhds]
    rw [← hh]
    exact C.chart_positive _
  intro j k
  have h : ContDiffAt ℝ 3 (G.form i) v := (G.smooth i v hv).of_le (by simp)
  exact (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma Riemannian.shift_pair (a : Coords → Coords) (x u : E3) :
    Punctured.shiftOf a x u = a x.ofLp ⬝ᵥ u.ofLp := by
  simp only [Punctured.shiftOf,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rfl

variable [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X] [Nonempty X]

theorem ProductMetric.matrix_completeness (S : ProductMetric G) (hs : SmoothBoundary S) :
    (MatrixComplete A S.matrix ↔ NoFiniteEscape G S.norm 0) ∧
    (∀ p : ℝ, |p| < 2 → (NoFiniteEscape G S.norm p ↔ NoFiniteEscape G S.norm 0)) ∧
    (NoFiniteEscape G S.norm 0 → ∀ p : ℝ, |p| ≤ 2 → NoFiniteEscape G S.norm p) := by
  obtain ⟨D,_⟩ := Core.enlarge A isCompact_empty
  simp only [matrix_complete_iff,no_escape_power_iff,no_unit_escape_iff _ D,
    S.conformal_iff D (show |(0:ℝ)| < 2 by norm_num)]
  exact ⟨S.affine_iff D hs,fun _ hp => S.conformal_iff D hp,fun h _ hp => S.conformal_endpoint D hp h⟩

end StationaryEnds.Completeness.Full
