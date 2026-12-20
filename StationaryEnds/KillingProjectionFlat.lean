module

public import StationaryEnds.TranslationInvariant
public import StationaryEnds.KillingGenerator
public import StationaryEnds.KillingInvariants
public import StationaryEnds.StationaryFlat

/-!
# A commuting Killing field with spatial translation forces flatness

Projection of a commuting Killing field preserves three decaying scalars.
The observer metric is Riemannian, so vanishing of the last two scalars
gives the full curvature and curl equations needed to recover flatness
of the four-dimensional stationary metric.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Matrix

theorem end_spat : Tendsto spat atEnd spatialInfinity :=
  to_spatial.comp atEnd_space

theorem zero_section (x : Space) : zeroSection x = includeSpace (toLpL x) :=
  zeroSection_apply x

theorem end_zero : Tendsto zeroSection spatialInfinity atEnd := by
  refine (tendsto_include.comp from_spatial).congr' ?_
  exact Eventually.of_forall fun x => (zero_section x).symm

theorem spatial_local {P : Space → Prop} (h : ∀ᶠ x in spatialInfinity, P x) :
    ∀ᶠ x in spatialInfinity, ∀ᶠ y in 𝓝 x, P y := by
  filter_upwards [end_zero.eventually (local_tail (end_spat.eventually h))] with x hx
  filter_upwards [(zeroSection.continuous.tendsto x).eventually hx] with y hy
  rwa [spat_zeroSection] at hy

theorem projection_tends {Y : Transform} {v : Event}
    (h : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 v)) :
    Tendsto (killingProjection Y) spatialInfinity (𝓝 (spat v)) := by
  refine (spatL.continuous.continuousAt.tendsto.comp (h.comp from_spatial)).congr' ?_
  exact Eventually.of_forall fun x => by simp [Function.comp, killingProjection, zero_section, spatL_apply]

variable {V : Space → ℝ} {α : Space → Space} {γ : SectionChange.Metric} {Y : Transform}

def RegularObserver (V : Space → ℝ) (α : Space → Space) (γ : SectionChange.Metric)
    (x : Space) : Prop :=
  let q := fun z => (V z)⁻¹ • γ z
  0 < V x ∧ ContDiffAt ℝ 3 V x ∧ ContDiffAt ℝ 3 α x ∧
  (∀ i j, ContDiffAt ℝ 3 (fun y => γ y i j) x) ∧
  (q x).PosDef ∧ MetricC3 q (fun z => (q z)⁻¹) x

def Preserved (f : Space → ℝ) (Y : Transform) (x : Space) : Prop :=
  DifferentiableAt ℝ f x ∧ fderiv ℝ f x (killingProjection Y x) = 0

theorem Field.preserves (h : Field (stat4 V α γ) Y)
    (hr : ∀ᶠ x in spatialInfinity, RegularObserver V α γ x)
    (hc : ∀ᶠ p in atEnd, pd 0 Y p = 0) :
    let q := fun z => (V z)⁻¹ • γ z
    ∀ᶠ x in spatialInfinity, Preserved (fun z => V z - 1) Y x ∧
      Preserved (ADM.shiftCurlSq q α) Y x ∧ Preserved (ADM.restCurvatureSq q) Y x := by
  filter_upwards [hr, spatial_local (end_zero.eventually h.kills),
    spatial_local (end_zero.eventually hc), end_zero.eventually h.smooth] with x hx hk ht hy
  obtain ⟨hv, hV, hα, hγ, _, G⟩ := hx
  have hα₂ := hα.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨hv', hk', hc'⟩ := stationary_killing_projection hk ht (hV.of_le (by norm_num))
    hv.ne' hα₂ (fun i j => (hγ i j).of_le (by norm_num)) (hy.of_le (by simp))
  have hd := hV.differentiableAt (by norm_num)
  refine ⟨⟨hd.sub_const 1, ?_⟩,
    ⟨differentiableAt_shiftCurlSq G hα₂, killing_shiftCurlSq G hα₂ hk'.self_of_nhds hc'⟩,
    ⟨differentiableAt_restCurvatureSq G, killing_restCurvatureSq G
      (contDiffAt_killingProjection (hy.of_le (by simp))) hk'⟩⟩
  rw [(hd.hasFDerivAt.sub_const 1).fderiv]
  exact hv'

theorem Field.spatial_flat {v : Event} (h : Field (stat4 V α γ) Y)
    (hr : ∀ᶠ x in spatialInfinity, RegularObserver V α γ x)
    (hl : let q := fun z => (V z)⁻¹ • γ z
      Tendsto (fun z => V z - 1) spatialInfinity (𝓝 0) ∧
      Tendsto (ADM.shiftCurlSq q α) spatialInfinity (𝓝 0) ∧
      Tendsto (ADM.restCurvatureSq q) spatialInfinity (𝓝 0))
    (hc : ∀ᶠ p in atEnd, pd 0 Y p = 0)
    (hy : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 v)) (hv : spat v ≠ 0) :
    ∀ᶠ p in atEnd, FlatAt (stat4 V α γ) p := by
  let q := fun z => (V z)⁻¹ • γ z
  have hb := projection_tends hy
  have hp := h.preserves hr hc
  have hV : V =ᶠ[spatialInfinity] fun _ => 1 :=
    (translated_scalar hv hb hl.1 (hp.mono fun _ h => h.1)).mono fun _ h => sub_eq_zero.mp h
  have hd := translated_scalar hv hb hl.2.1 (hp.mono fun _ h => h.2.1)
  have hR := translated_scalar hv hb hl.2.2 (hp.mono fun _ h => h.2.2)
  have hα : ∀ᶠ x in spatialInfinity, ∀ i j, pd i (fun z => α z j) x = pd j (fun z => α z i) x :=
    (hr.and hd).mono fun _ h => (shiftCurlSq_zero_iff h.1.2.2.2.2.1).mp h.2
  filter_upwards [end_spat.eventually (spatial_local hV),
    end_spat.eventually (spatial_local hα), end_spat.eventually hr,
    end_spat.eventually hR] with p h₁ h₂ h₃ h₄
  obtain ⟨_, _, hα', _, hq, G⟩ := h₃
  exact flatAt_stat4 h₁ hα' h₂ G ((restCurvatureSq_zero_iff hq).mp h₄)

theorem Field.congr {g g' : Spacetime} (h : Field g Y) (he : g =ᶠ[atEnd] g') : Field g' Y := by
  refine ⟨h.smooth, ?_⟩
  filter_upwards [h.kills, local_tail he] with p hk hp
  intro i j
  have hd (k : Fin 4) : pd k (fun y => g' y i j) p = pd k (fun y => g y i j) p :=
    pd_congr (hp.mono fun _ h => congrArg (fun g => g i j) h.symm) k
  simp only [hd, ← hp.self_of_nhds]
  exact hk i j

end

end StationaryEnds.Killing
