module

public import StationaryEnds.Completeness.SpatialTravel

/-!
# Uniform phase-space bounds for the affine spray

Properness of the orbit metric confines a finite affine trajectory
to a compact spatial region. The conserved Killing momentum then
bounds the time component of the velocity as well.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
  {V L k t : ℝ} {z : ℝ → State}

def recoveredVelocity (v : E3 → ℝ) (A : Form) (p : E3 × E3 × ℝ) : Event :=
  (p.2.2 / v p.1 - A p.1 p.2.1,p.2.1)

include S in
theorem Field.continuous_recovered : Continuous (recoveredVelocity v A) :=
  ((continuous_snd.snd.div (S.norm.continuous.comp continuous_fst)
    (fun p => (S.lapse p.1).ne')).sub
      ((S.shift.continuous.comp continuous_fst).clm_apply continuous_snd.fst)).prodMk
    continuous_snd.fst

include S in
theorem Field.compact_bounds {K : Set E3} (hk : IsCompact K) (L M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : State, p.1.2 ∈ K → orbitSpeed g p ≤ M →
      |momentum (metric g v A) p| ≤ L → ‖p.1.2‖ ≤ R ∧ ‖p.2‖ ≤ R := by
  obtain ⟨D,hD,hd⟩ := S.C.velocity_bound hk
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨T,hT⟩ := (hk.prod ((isCompact_closedBall (0:E3) (D*M)).prod
    (isCompact_Icc (a := -L) (b := L)))).exists_bound_of_continuousOn
      S.continuous_recovered.continuousOn
  refine ⟨max 0 (max R T),le_max_left _ _,fun p hp hm he => ⟨?_,?_⟩⟩
  · exact le_max_of_le_right (le_max_of_le_left (hR _ hp))
  have hu : p.2.2 ∈ closedBall (0 : E3) (D*M) := by
    rw [mem_closedBall,dist_zero_right]
    exact (hd _ hp _).trans (mul_le_mul_of_nonneg_left hm hD)
  have hh := hT (p.1.2,p.2.2,momentum (metric g v A) p) ⟨hp,hu,abs_le.mp he⟩
  have hf : recoveredVelocity v A (p.1.2,p.2.2,momentum (metric g v A) p) = p.2 :=
    Prod.ext (clock_momentum S.lapse g A p).symm rfl
  rw [hf] at hh
  exact le_max_of_le_right (le_max_of_le_right hh)

include S in
theorem Field.initial_bounds (Φ : E3 ≃ₜ X) (o : X) {K : Set (State × ℝ)} (hk : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K, ‖p‖ ≤ L ∧ |p.2| ≤ L ∧ Controlled (metric g v A) Φ o p.1 L := by
  let f (p : State × ℝ) := ‖p‖ + radial Φ o p.1 + |momentum (metric g v A) p.1| +
    |energy (metric g v A) p.1|
  have hc : Continuous f := ((continuous_norm.add
    ((radial_continuous Φ o).comp continuous_fst)).add
    (S.continuous_momentum.comp continuous_fst).abs).add
    (S.continuous_energy.comp continuous_fst).abs
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 L,le_max_left _ _,fun p hp => ?_⟩
  have h₀ : f p ≤ max 0 L := ((le_abs_self _).trans (hL p hp)).trans (le_max_right _ _)
  have h₁ : |p.2| ≤ ‖p‖ := le_max_right _ _
  have h₂ : 0 ≤ radial Φ o p.1 := dist_nonneg
  have h₃ := abs_nonneg (momentum (metric g v A) p.1)
  have h₄ := abs_nonneg (energy (metric g v A) p.1)
  unfold f at h₀
  refine ⟨?_,?_,⟨?_,?_,?_⟩⟩ <;> linarith [norm_nonneg p]

lemma state_bound {B : Event → Bil} {R : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hz : ∀ s ∈ Icc 0 t, HasDerivAt z (k • spray B (z s)) s)
    (h₀ : ‖z 0‖ ≤ L) (hk : |k| ≤ L)
    (h₁ : ∀ s ∈ Icc 0 t, ‖(z s).2‖ ≤ R) : ‖z t‖ ≤ max (L*R + L) R := by
  have h₂ := h₁ _ (right_mem_Icc.mpr ht.1)
  have hL := (abs_nonneg _).trans hk
  have hR := (norm_nonneg _).trans h₂
  have h₃ (s : ℝ) (hs : s ∈ Ico 0 t) : ‖k • (z s).2‖ ≤ L*R := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hk (h₁ _ (Ico_subset_Icc_self hs)) (norm_nonneg _) hL
  have h₄ := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (scaled_tangent (hz s hs)).hasDerivWithinAt) h₃ t (right_mem_Icc.mpr ht.1)
  rw [sub_zero] at h₄
  have h₅ := h₄.trans (mul_le_of_le_one_right (mul_nonneg hL hR) ht.2)
  exact max_le_max ((norm_le_norm_sub_add _ _).trans (add_le_add h₅
    (le_trans (le_max_left _ _) h₀))) h₂

open Evolutions
variable [MeasurableSpace X] [ProperSpace X] {μ : Measure X}

include S in
theorem Field.local_bounds (h : Physical μ Φ g) (hV : 0 ≤ V) (hv : LinearGrowth Φ o v V) :
    LocalBounds (timeField (spray (metric g v A))) 1 := by
  intro p
  obtain ⟨L,hL,hi⟩ := S.initial_bounds Φ o (isCompact_closedBall p 1)
  let K := Φ.symm '' closedBall o (L + L*speedBound L V)
  have hk : IsCompact K := (isCompact_closedBall _ _).image Φ.symm.continuous
  obtain ⟨R,_,hb⟩ := S.compact_bounds hk L (speedBound L V)
  refine ⟨closedBall p 1,closedBall_mem_nhds _ zero_lt_one,max (max (L*R + L) R) L + 1,
    fun y hy => ((hi _ hy).1.trans (le_max_right _ _)).trans_lt (lt_add_one _),?_⟩
  intro y hy t ht w hw hd
  let z (s : ℝ) := (w s).1
  have hz (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt z (y.2 • spray (metric g v A) (z s)) s := by
    have hh := (fst ℝ State ℝ).hasFDerivAt.comp_hasDerivAt _ (hd s hs)
    change HasDerivAt z ((w s).2 • spray (metric g v A) (z s)) s at hh
    rwa [timeField_const hw hd hs] at hh
  have h₀ : z 0 = y.1 := congrArg Prod.fst hw
  obtain ⟨hy₀,hy₁,hy₂⟩ := hi _ hy
  rw [← h₀] at hy₂
  have he := S.bounds h hV hv ht hz hy₁ hy₂
  have hs (s : ℝ) (hs : s ∈ Icc 0 t) : ‖(z s).2‖ ≤ R := by
    have hx : (z s).1.2 ∈ K := ⟨_,mem_closedBall.mpr (he s hs).2,Φ.symm_apply_apply _⟩
    have hP := S.conserved hs.1 (fun _ hs' => hz _ (Icc_subset_Icc le_rfl hs.2 hs'))
    exact (hb _ hx (he s hs).1 (by rw [hP.1]; exact hy₂.momentum_le)).2
  have hj := state_bound ht hz (by rw [h₀]; exact (le_max_left _ _).trans hy₀) hy₁ hs
  rw [Prod.norm_def,timeField_const hw hd (right_mem_Icc.mpr ht.1)]
  exact (max_le_max hj hy₁).trans_lt (lt_add_one _)

include S in
theorem Field.complete_of_growth (h : Physical μ Φ g) (hV : 0 ≤ V) (hv : LinearGrowth Φ o v V) :
    AffineComplete (metric g v A) := by
  obtain ⟨F⟩ := smooth_flow_of_local_bounds S.smooth_spray (S.local_bounds h hV hv)
  intro x u
  let z (t : ℝ) := F.map ((x,u),t)
  exact ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst (F.zero _),
    congrArg Prod.snd (F.zero _),fun t => of_spray_curve (z := z) (F.solve (x,u) t)
      S.smooth_metric (S.invertible _)⟩

end StationaryEnds.Completeness.Spacetime
