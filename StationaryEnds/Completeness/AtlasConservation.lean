module

public import StationaryEnds.Completeness.ChartGeodesic

/-!
# The two first integrals on a manifold

Each short subinterval lies in a smooth stationary model. Conservation
of energy and Killing momentum in that model propagates across the
whole interval by subdivision.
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

def Geodesic (S : ProductMetric G) (c : ℝ → ℝ × X) (b : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) b, GeoAt S c t

def HasConstants (S : ProductMetric G) (c : ℝ → ℝ × X) (t : ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ i, (c t).2 ∈ (A.patch i).target →
    constants (S.spacetime i) (patchCoord A i ∘ c) t = p

def Conserved (S : ProductMetric G) (c : ℝ → ℝ × X) (b : ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) b, HasConstants S c t p

lemma GeoAt.hasConstants_iff (h : GeoAt S c t) (M : Model S x) (hm : (c t).2 ∈ M.region) :
    HasConstants S c t p ↔ constants M.metric (M.path c) t = p := by
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := A.cover _ h.interior
    exact (h.constant_model M hm hi).trans (hp i hi)
  exact fun h' _ hi => (h.constant_model M hm hi).symm.trans h'

lemma GeoAt.model_deriv (h : GeoAt S c t) (M : Model S x) (hm : (c t).2 ∈ M.region) :
    HasDerivAt (state (M.path c)) (spray M.metric (state (M.path c) t)) t :=
  (h.model M hm).spray_curve M.field.smooth_metric (M.field.invertible _)

lemma GeoAt.constants_deriv (h : GeoAt S c t) (M : Model S x) (hm : (c t).2 ∈ M.region) :
    HasDerivAt (constants M.metric (M.path c)) 0 t := by
  have hd := h.model_deriv M hm
  rw [← one_smul ℝ (Spacetime.spray _ _)] at hd
  exact (M.field.energy_deriv hd).prodMk (M.field.momentum_deriv hd)

lemma segment_Ioo (hs : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) :
    Icc s t ⊆ Ioo 0 b := fun _ hu => ⟨hs.1.trans_le hu.1,hu.2.trans_lt ht.2⟩

theorem Geodesic.hasConstants_iff (h : Geodesic S c b) (p : ℝ × ℝ)
    (hs : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t) :
    HasConstants S c s p ↔ HasConstants S c t p := by
  refine on_segment (P := fun u v => HasConstants S c u p ↔ HasConstants S c v p)
    hst Iff.rfl (fun _ _ _ _ _ h₀ h₁ => h₀.trans h₁) ?_
  intro r hr
  have hc := h r (segment_Ioo hs ht hr)
  obtain ⟨i,hi⟩ := A.cover _ hc.interior
  obtain ⟨M,_,_⟩ := patch_model_exists S hi
  refine ⟨{u | (c u).2 ∈ M.region},mem_nhdsWithin_of_mem_nhds
    (hc.continuous.snd (M.open_region.mem_nhds M.contains)),?_⟩
  intro u v hu huv hv huv'
  have hh (w : ℝ) (hw : w ∈ Icc u v) := h w (segment_Ioo hs ht
    ⟨hu.trans hw.1,hw.2.trans hv⟩)
  have hd (w : ℝ) (hw : w ∈ Icc u v) :=
    (hh w hw).constants_deriv M (huv' hw)
  have hw := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun w hw => (hd w hw).hasDerivWithinAt) (C := 0) (by simp) v (right_mem_Icc.mpr huv)
  have hu' := left_mem_Icc.mpr huv
  have hv' := right_mem_Icc.mpr huv
  rw [(hh _ hu').hasConstants_iff M (huv' hu'),(hh _ hv').hasConstants_iff M (huv' hv')]
  have he : constants M.metric (M.path c) v = constants M.metric (M.path c) u := by
    simpa [sub_eq_zero] using hw
  rw [he]

theorem Geodesic.conserved (h : Geodesic S c b) (hb : 0 < b) : ∃ p, Conserved S c b p := by
  have hs : b/2 ∈ Ioo (0:ℝ) b := ⟨by linarith,by linarith⟩
  have h₀ := h _ hs
  obtain ⟨i,hi⟩ := A.cover _ h₀.interior
  let p := constants (S.spacetime i) (patchCoord A i ∘ c) (b/2)
  have hp : HasConstants S c (b/2) p := fun _ hj => h₀.constant_chart hj hi
  refine ⟨p,fun t ht => ?_⟩
  rcases le_total (b/2) t with hst | hts
  · exact (h.hasConstants_iff p hs ht hst).mp hp
  exact (h.hasConstants_iff p ht hs hts).mpr hp

end StationaryEnds.Completeness.Full
