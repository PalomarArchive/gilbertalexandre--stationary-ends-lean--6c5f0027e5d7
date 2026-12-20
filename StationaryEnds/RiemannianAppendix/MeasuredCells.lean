module

public import StationaryEnds.RiemannianAppendix.TrunkObstruction

/-!
# Measured pieces and uniform smallness

The intrinsic volume is compared with the original volume restricted
to the physical piece. The boundary integrals use the very same faces
as the disjoint collars. At an outgoing face the area conversion is
the square of the ratio between two consecutive cut scales.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable {o : X} {R K C δ₀ D : ℝ} {n N r : ℕ}

namespace Boundary

variable {A : Torus} {b : Boundary X A} {S : Set X} {h : range b.e ⊆ S}

/-- Realization of the harmonic calculation on a bounded complementary
region and its incoming face in the physical metric of that cut. -/
structure Physical (μ : Measure X) (o : X) (R : ℝ) (area : Set X → ℝ)
    (H : b.Neumann h C) where
  ambient : H.data.space ≃ X
  center : ambient H.data.center = o
  distance : letI := H.data.metric
    ∀ x y, dist x y = dist (ambient x) (ambient y) / R
  inj : Function.Injective H.data.coord
  image : range (ambient ∘ H.data.coord) = S
  volume : ∀ U : Set X, MeasurableSet U →
    H.data.μ.real ((ambient ∘ H.data.coord) ⁻¹' U) = μ.real (U ∩ S) / R^3
  boundary : ∀ U : Set X, MeasurableSet U → H.data.ν.real (b.e ⁻¹' U) = area U

end Boundary

namespace Exhaustion

variable {E : Exhaustion X}

/-- Surface measures of the physical cut faces, and their intrinsic
distances in the units of the corresponding cut. -/
structure Faces (E : Exhaustion X) where
  area : ∀ k, Side (E.K k) → Set X → ℝ
  distance : ℕ → X → X → ℝ
  torus : ∀ k, Side (E.K k) → Prop

namespace Faces

variable (F : E.Faces) {k : ℕ} {P : Side (E.K k)}

def AllTori (k : ℕ) (P : Side (E.K k)) :=
  F.torus k P ∧ ∀ Q : E.Child k P, F.torus (k+1) Q.val

def unit (k : ℕ) (P : Side (E.K k)) := F.area k P univ

/-- Volumes and areas of every measurable subset in the physical
coordinates, allowing the fixed distortion from the product collar
modification. -/
structure Scaled (μ : Measure X) (n : ℕ) (B : Block (E.piece k P) K) : Prop where
  volume : ∀ U : Set X, MeasurableSet U → B.G.μ.real (B.e ⁻¹' U) ≤
    K * (μ.real (U ∩ E.piece k P) / decade n k ^ 3)
  boundary : ∀ j l (Q : Side (E.K l)), range (B.face j).e = frontier Q.U →
    ∀ U : Set X, MeasurableSet U →
      (∫ z in square ∩ ((B.e ∘ (B.G.parameter j).φ) ⁻¹' U), (B.G.parameter j).density z) ≤
        K * (decade n l / decade n k)^2 * F.area l Q U
  metric : ∀ j l (Q : Side (E.K l)), range (B.face j).e = frontier Q.U →
    ∀ x y, dist x y = F.distance l ((B.face j).e x) ((B.face j).e y)

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Local geometric input for just one truncated region when its
incident boundary components have all been identified as tori.
No compatibility of frames is imposed across adjacent regions. -/
structure Local (μ : Measure X) (o : X) (n : ℕ) (K C δ₀ D : ℝ) (N r : ℕ)
    (k : ℕ) (P : Side (E.K k)) where
  B : Block (E.piece k P) K
  scaled : F.Scaled μ n B
  analysis : ∃ δ ∈ Ioc 0 δ₀, Nonempty (B.G.Analysis δ D N r)
  neumann : P ≠ E.main k →
    ∃ H : (B.face B.entry).Neumann (B.entry_eq.subset.trans frontier_subset_closure) C,
      Nonempty (Boundary.Physical μ o (decade n k) (F.area k P) H)

variable {F} {B : Block (E.piece k P) K}

namespace Scaled

variable (h : F.Scaled μ n B)

include h

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem volume_le : B.G.μ.real univ ≤ K * (μ.real (E.piece k P) / decade n k ^ 3) := by
  simpa using h.volume univ MeasurableSet.univ

theorem incoming : (B.G.parameter B.entry).area ≤ K * F.unit k P := by
  have hp := decade_pos n k
  simpa [TorusParameter.area,unit,hp.ne'] using h.boundary _ _ P B.entry_eq univ MeasurableSet.univ

theorem outgoing (Q : E.Child k P) :
    (B.G.parameter (B.out Q)).area ≤ K * 100 * F.unit (k+1) Q.val := by
  have hp := decade_pos n k
  have he := h.boundary _ _ Q.val (B.out_eq Q) univ MeasurableSet.univ
  rw [decade_succ,mul_div_cancel_right₀ _ hp.ne'] at he
  norm_num [TorusParameter.area,unit] at he ⊢
  exact he

/-- Bound the incoming and outgoing area sums separately, allowing
an arbitrary finite subset of next-level faces. -/
theorem mass : ∃ S : Finset (Side (E.K (k+1))), B.G.mass ≤
    K * (μ.real (E.piece k P) / decade n k ^ 3) +
      (K * F.unit k P + K * 100 * (∑ Q ∈ S, F.unit (k+1) Q)) := by
  classical
  have := E.finite (k+1)
  let := Fintype.ofFinite (E.Child k P)
  let ι : E.Child k P → Side (E.K (k+1)) := Subtype.val
  refine ⟨Finset.univ.image ι,?_⟩
  unfold Body.mass size
  refine add_le_add h.volume_le ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B.entry)]
  refine add_le_add h.incoming ?_
  have he : Finset.univ.erase B.entry = Finset.univ.image B.out := by
    ext j
    rw [Finset.mem_erase,Finset.mem_image]
    refine ⟨fun hj => ?_,?_⟩
    · obtain ⟨Q,hQ⟩ := B.out_surjective hj.1
      exact ⟨Q,Finset.mem_univ _,hQ⟩
    rintro ⟨Q,_,rfl⟩
    exact ⟨B.out_ne _,Finset.mem_univ _⟩
  rw [he,Finset.sum_image B.out_injective.injOn,
    Finset.sum_image (show Function.Injective ι from Subtype.val_injective).injOn,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun Q _ => h.outgoing Q

end Scaled
variable (F)

def LocalModels (μ : Measure X) (o : X) (n : ℕ) (K C δ₀ D : ℝ) (N r : ℕ) : Prop :=
  ∀ k P, F.AllTori k P → Nonempty (F.Local μ o n K C δ₀ D N r k P)

/-- Once genus one is known, the independently realized pieces
assemble without any hypotheses about the incidence or exterior
homology of the end. -/
theorem assemble (H : F.LocalModels μ o n K C δ₀ D N r) (ht : ∀ k P, F.torus k P) :
    ∃ G : E.Pieces K, G.HasNeumann C ∧ G.Charts δ₀ D N r ∧
      ∀ k P, F.Scaled μ n (G.B k P) := by
  let L := fun k P => Classical.choice (H k P ⟨ht _ _,fun _ => ht _ _⟩)
  let G : E.Pieces K := ⟨fun k P => (L k P).B,F.distance,fun k P => (L k P).scaled.metric⟩
  refine ⟨G,?_,fun k P => (L k P).analysis,fun k P => (L k P).scaled⟩
  intro k P hp
  obtain ⟨N,_⟩ := (L k P).neumann hp
  exact ⟨N⟩


end Faces
end Exhaustion

namespace Cuts

variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] [ProperSpace X]
variable {a w L r₀ : ℝ} (F : Cuts μ o n a D w L)
variable (Φ : E3 ≃ₜ X) (G : ExteriorNormals μ o r₀) (hw : 0 < w)
variable (d : ℕ → X → X → ℝ)

/-- Both the intrinsic measures and the genus come from the very
same flow-collar surface. -/
def faces : (F.exhaustion Φ G hw).Faces where
  area k P U := ((F.B k).T P).area.real (((F.B k).T P).e ⁻¹' U)
  distance := d
  torus k P := ((F.B k).T P).IsTorus

theorem unit (k : ℕ) (P : Side (F.C k).core) :
    (F.faces Φ G hw d).unit k P = ((F.B k).T P).measure := by
  simp [Exhaustion.Faces.unit,faces,Face.measure]

variable [IsFiniteMeasureOnCompacts μ] (hD : 0 < D) (hL : 0 < L)

def Small (μ : Measure X) (o : X) (n : ℕ) (η : ℝ) :=
  ∀ k, μ.real (ball o (20 * decade n k)) / decade n k ^ 3 < η

variable {η : ℝ} (h : Small μ o n η)

include h

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem small_volume (k : ℕ) :
    μ.real (ball o (2 * decade n k)) / decade n k ^ 3 < η := by
  have hp := decade_pos n k
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono
    (ball_subset_ball (by linarith : 2 * decade n k ≤ 20 * decade n k)) measure_ball_lt_top.ne)
    (by positivity)) (h k)

include hD hL

theorem tori (hη : η ≤ areaFactor D w L * (4 * π / secBound D w L)) :
    ∀ k P, (F.faces Φ G hw d).torus k P :=
  fun k P => (F.B k).torus_of_small hw hD hL (decade_pos _ _)
    ((small_volume h k).trans_le hη) P

theorem area_small (k : ℕ) (S : Finset (Side (F.C k).core)) :
    (∑ P ∈ S, (F.faces Φ G hw d).unit k P) < η / areaFactor D w L := by
  simp_rw [F.unit Φ G hw d]
  rw [lt_div_iff₀ (areaFactor_pos hw hL _),mul_comm]
  exact ((F.B k).total_area hw hD hL (decade_pos _ _) S).trans_lt (small_volume h k)

theorem mass_small (hK : 0 < K) {k : ℕ} {P : Side (F.C k).core}
    {B : Block ((F.exhaustion Φ G hw).piece k P) K}
    (hb : (F.faces Φ G hw d).Scaled μ n B) :
    B.G.mass < (K + (K + K * 100) / areaFactor D w L) * η := by
  obtain ⟨S,hS⟩ := hb.mass
  have hi := F.area_small Φ G hw d hD hL h k {P}
  erw [Finset.sum_singleton] at hi
  have ho := F.area_small Φ G hw d hD hL h (k+1) S
  have hp := decade_pos n k
  have hsub : (F.exhaustion Φ G hw).piece k P ⊆ ball o (20 * decade n k) := by
    refine inter_subset_right.trans (((F.C (k+1)).outer (decade_pos _ _)).trans
      (ball_subset_ball ?_))
    rw [decade_succ]
    linarith
  have hv := lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono hsub
    measure_ball_lt_top.ne) (by positivity : 0 ≤ decade n k ^ 3)) (h k)
  refine hS.trans_lt ?_
  calc
    _ < K*η + (K * (η / areaFactor D w L) + K * 100 * (η / areaFactor D w L)) :=
      add_lt_add (mul_lt_mul_of_pos_left hv hK) (add_lt_add (mul_lt_mul_of_pos_left hi hK)
        (mul_lt_mul_of_pos_left ho (by positivity)))
    _ = _ := by ring

end Cuts
end Cut

end StationaryEnds.RiemannianAppendix
