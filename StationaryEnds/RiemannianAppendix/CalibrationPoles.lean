module

public import StationaryEnds.RiemannianAppendix.CompactBarrier
public import StationaryEnds.RiemannianAppendix.ExteriorVariations
public import StationaryEnds.RiemannianAppendix.CutSegments

/-!
# A finite set of exterior comparison poles

Select one distant point for each surviving patch of a fixed sphere.
All sufficiently far points belong to a patch with a pole admitting
an exterior contraction. The number of poles is independent of both
the cut and the distance of the chosen sphere.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection

variable {X : Type*} [MetricSpace X] {o : X} {r₀ L R : ℝ}

theorem finite_poles [ProperSpace X] (hg : HasSegments X) (o : X) {r₀ : ℝ} (hr : 0 ≤ r₀) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ L ≥ r₀ + 1, ∃ A : Finset X, A.card ≤ N ∧
      (∀ y ∈ A, dist y o = L) ∧
      ∀ x : X, R ≤ dist x o → ∃ y ∈ A, dist x y < dist x o + dist y o - 2*r₀ := by
  classical
  let b := r₀ + 1
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨a,_,ha,hcov⟩ := (isCompact_sphere o b).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  let G := fun c : X => {z : X | ∃ p ∈ sphere o b, p ∈ ball c (1/2) ∧ dist z p = dist z o - b}
  let U := {c : X | ∀ L : ℝ, ∃ z ∈ G c, L ≤ dist z o}
  have hgroup : ∀ c ∈ a, ∀ᶠ R : ℝ in atTop, ∀ x ∈ G c, R ≤ dist x o → c ∈ U := by
    intro c _
    by_cases h : c ∈ U
    · exact Eventually.of_forall fun _ _ _ _ => h
    change ¬ ∀ L : ℝ, ∃ z ∈ G c, L ≤ dist z o at h
    push Not at h
    obtain ⟨T,hT⟩ := h
    filter_upwards [eventually_ge_atTop T] with R hR
    intro x hx hh
    exact ((hT x hx).not_ge (hR.trans hh)).elim
  refine ⟨ha.toFinset.card,?_⟩
  filter_upwards [eventually_ge_atTop b,(eventually_all_finite ha).mpr hgroup] with R hR hR'
  intro L hL
  have he (c : X) (hc : c ∈ U) :
      ∃ y : X, dist y o = L ∧ ∀ x ∈ G c, dist x y < dist x o + dist y o - 2*r₀ := by
    obtain ⟨z,⟨q,hq,hqc,hzq⟩,hz⟩ := hc L
    obtain ⟨y,hyq,hzy⟩ := hg q z (L-b) ⟨sub_nonneg.mpr hL,by linarith⟩
    have hqo := mem_sphere.mp hq
    have hyo : dist y o = L := by linarith [dist_triangle y q o,dist_triangle z y o]
    refine ⟨y,hyo,?_⟩
    rintro x ⟨p,_,hpc,hxp⟩
    have hpq := dist_triangle_right p q c
    unfold b at hxp hyq
    linarith [mem_ball.mp hpc,mem_ball.mp hqc,dist_triangle4 x p q y,dist_comm q y]
  have : Nonempty X := ⟨o⟩
  choose! y hy using he
  refine ⟨(ha.toFinset.filter (· ∈ U)).image y,
    Finset.card_image_le.trans (Finset.card_filter_le _ _),?_,?_⟩
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    exact (hy c (Finset.mem_filter.mp hc).2).1
  intro x hx
  obtain ⟨p,hp,hxp⟩ := hg o x b ⟨hb.le,hR.trans hx⟩
  obtain ⟨c,hc,hpc⟩ := mem_iUnion₂.mp (hcov (mem_sphere.mpr hp))
  have hG : x ∈ G c := ⟨p,mem_sphere.mpr hp,hpc,hxp⟩
  have hh := hR' c hc x hG hx
  exact ⟨y c,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr
    ⟨ha.mem_toFinset.mpr hc,hh⟩,rfl⟩,(hy c hh).2 x hG⟩

/-- A crossing point on a shortest segment is metrically between
the endpoints. -/
def Crosses (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ∃ z ∈ frontier S, dist x z + dist z y = dist x y

def ExteriorDilation [MeasurableSpace X] (μ : Measure X) (o : X) (r₀ : ℝ) : Prop :=
  ∀ y : X, ∀ D : Set X, (∀ x ∈ D, dist x y < dist x o + dist y o - 2*r₀) →
    ∀ l ∈ Ioo (0:ℝ) 1, ∃ C : NormalContraction μ D y l,
      ∀ x ∈ D \ C.cut, dist x (C.f x) = dist x y - dist (C.f x) y

variable [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

theorem crosses [ProperSpace X] (C : MetricConnection g) (h : Physical μ Φ g)
    (ha : LengthApprox Φ g) (S : Set X) : Crosses S := by
  intro x hx y hy
  obtain ⟨p⟩ := Segment.exists_of_length C h ha x y
  obtain ⟨t,ht,hz⟩ := p.crosses hx hy
  refine ⟨_,hz,le_antisymm ?_ (dist_triangle _ _ _ )⟩
  have h₁ := p.lip t 0
  have h₂ := p.lip 1 t
  rw [p.start,sub_zero,abs_of_nonneg ht.1,dist_comm] at h₁
  rw [p.finish,abs_of_nonneg (sub_nonneg.mpr ht.2),dist_comm] at h₂
  linarith

theorem pole_estimates [BorelSpace X] [IsFiniteMeasureOnCompacts μ] (h : Physical μ Φ g)
    (hv : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    HasSegments X ∧ ExteriorDilation μ o r₀ := by
  constructor
  · intro x
    exact (hv x).choose.radial_midpoint
  intro y D hD l hl
  obtain ⟨G,A⟩ := hv y
  refine G.contract_aligned h A.diff A.injective le_rfl hl (fun _ _ hy => dist_pos.mpr hy) ?_
  intro v hv hy hn
  obtain ⟨T,hT,hmin,ho⟩ := G.avoid hv hn (hD _ hy)
  exact A.jacobi le_rfl hn hT hmin ho

end StationaryEnds.RiemannianAppendix.Cut.Calibration
