module

public import StationaryEnds.Completeness.IntrinsicLength

/-!
# A smooth three-manifold outside a compact boundary

Use arbitrary overlapping charts on the interior. Nothing about the
topology of an end or the existence of a global coordinate system is
required. The exceptional compact set may in particular be the smooth
boundary. We work in the ordinary tangent coordinates of the charts.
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


structure Atlas (I X : Type*) [TopologicalSpace X] where
  patch : I → OpenPartialHomeomorph E3 X
  boundary : Set X
  compact : IsCompact boundary
  interior : ∀ i, (patch i).target ⊆ boundaryᶜ
  cover : ∀ x ∉ boundary, ∃ i, x ∈ (patch i).target
  smooth : ∀ i j, ∀ y ∈ (patch i).source, patch i y ∈ (patch j).target →
    ContDiffAt ℝ ∞ ((patch j).symm ∘ patch i) y

variable {A : Atlas I X} {i j k : I}

namespace Atlas

def change (A : Atlas I X) (i j : I) := (A.patch j).symm ∘ A.patch i

def overlap (A : Atlas I X) (i j : I) :=
  (A.patch i).source ∩ (A.patch i) ⁻¹' (A.patch j).target

lemma open_overlap (A : Atlas I X) (i j : I) : IsOpen (A.overlap i j) :=
  (A.patch i).continuousOn.isOpen_inter_preimage (A.patch i).open_source (A.patch j).open_target

variable {y : E3}

lemma change_maps (h : y ∈ A.overlap i j) : A.change i j y ∈ (A.patch j).source :=
  (A.patch j).map_target h.2

lemma change_near (h : y ∈ A.overlap i j) : A.patch j ∘ A.change i j =ᶠ[𝓝 y] A.patch i := by
  filter_upwards [(A.open_overlap i j).mem_nhds h] with z hz
  exact (A.patch j).right_inv hz.2

lemma change_inv (h : y ∈ A.overlap i j) : A.change i j y ∈ A.overlap j i :=
  ⟨change_maps h,by
    rw [mem_preimage,show A.patch j (A.change i j y) = A.patch i y from (change_near h).self_of_nhds]
    exact (A.patch i).map_source h.1⟩

lemma change_smooth (h : y ∈ A.overlap i j) : ContDiffAt ℝ ∞ (A.change i j) y :=
  A.smooth _ _ _ h.1 h.2

lemma cancel (h : y ∈ A.overlap i j) : A.change j i ∘ A.change i j =ᶠ[𝓝 y] id := by
  filter_upwards [(A.open_overlap i j).mem_nhds h] with z hz
  exact (congrArg (A.patch i).symm
    (show A.patch j (A.change i j z) = A.patch i z from (change_near hz).self_of_nhds)).trans
      ((A.patch i).left_inv hz.1)

lemma differential_left (h : y ∈ A.overlap i j) (u : E3) :
    fderiv ℝ (A.change j i) (A.change i j y) (fderiv ℝ (A.change i j) y u) = u := by
  have hd := ((change_smooth (change_inv h)).differentiableAt (by simp)).hasFDerivAt.comp y
    ((change_smooth h).differentiableAt (by simp)).hasFDerivAt
  have he := hd.congr_of_eventuallyEq (cancel h).symm
  exact DFunLike.congr_fun (he.unique (hasFDerivAt_id _)) u

lemma differential_invertible (h : y ∈ A.overlap i j) :
    (fderiv ℝ (A.change i j) y).IsInvertible := by
  let D := fderiv ℝ (A.change i j) y
  have hi : Function.Injective D.toLinearMap :=
    Function.LeftInverse.injective (differential_left h)
  have hs := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

end Atlas

structure Riemannian (A : Atlas I X) where
  form : I → E3 → Bil3
  smooth : ∀ i, ∀ y ∈ (A.patch i).source, ContDiffAt ℝ ∞ (form i) y
  symm : ∀ i, ∀ y ∈ (A.patch i).source, ∀ u w, form i y u w = form i y w u
  pos : ∀ i, ∀ y ∈ (A.patch i).source, ∀ u, u ≠ 0 → 0 < form i y u u
  change : ∀ i j, ∀ y ∈ A.overlap i j, ∀ u w,
    form i y u w = form j (A.change i j y)
      (fderiv ℝ (A.change i j) y u) (fderiv ℝ (A.change i j) y w)

/-- A compact neighborhood of the boundary with a chosen point.
Its collapse will be used only to construct minimizing segments. -/
structure Core (A : Atlas I X) where
  carrier : Set X
  compact : IsCompact carrier
  neighborhood : A.boundary ⊆ interior carrier
  center : X
  contains : center ∈ carrier

variable {a b s t : ℝ} {q u : ℝ → E3}

structure Arc (A : Atlas I X) (i : I) (a b : ℝ) (q u : ℝ → E3) : Prop where
  ordered : a ≤ b
  regular : IndexForm.Admissible a b q u
  domain : MapsTo q (Icc a b) (A.patch i).source

namespace Arc

lemma sub (h : Arc A i a b q u) (h₁ : a ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ b) :
    Arc A i s t q u :=
  let hs := Icc_subset_Icc h₁ h₃
  ⟨h₂,⟨fun _ hx => h.regular.1 _ (hs hx),h.regular.2.mono hs⟩,
    fun _ hx => h.domain (hs hx)⟩

lemma continuous_param (h : Arc A i a b q u) : ContinuousOn q (Icc a b) :=
  fun x hx => (h.regular.1 x hx).continuousAt.continuousWithinAt

lemma continuous (h : Arc A i a b q u) : ContinuousOn (A.patch i ∘ q) (Icc a b) :=
  (A.patch i).continuousOn.comp h.continuous_param h.domain

lemma speed_continuous (h : Arc A i a b q u) (G : Riemannian A) :
    ContinuousOn (speed (G.form i) q u) (Icc a b) := by
  have hc : ContinuousOn (G.form i ∘ q) (Icc a b) :=
    fun t ht => ((G.smooth i _ (h.domain ht)).continuousAt.comp_continuousWithinAt
      (h.continuous_param t ht))
  exact ((hc.clm_apply h.regular.2).clm_apply h.regular.2).sqrt

lemma integrable (h : Arc A i a b q u) (G : Riemannian A) :
    IntervalIntegrable (speed (G.form i) q u) volume a b :=
  (h.speed_continuous G).intervalIntegrable_of_Icc h.ordered

lemma change (h : Arc A i a b q u) (hm : MapsTo (A.patch i ∘ q) (Icc a b) (A.patch j).target) :
    Arc A j a b (A.change i j ∘ q) (fun t => fderiv ℝ (A.change i j) (q t) (u t)) := by
  have he (t : ℝ) (ht : t ∈ Icc a b) : q t ∈ A.overlap i j := ⟨h.domain ht, hm ht⟩
  refine ⟨h.ordered,⟨fun t ht => ?_, ?_⟩,fun _ ht => Atlas.change_maps (he _ ht)⟩
  · exact ((Atlas.change_smooth (he t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (h.regular.1 t ht)
  · have hc : ContinuousOn (fderiv ℝ (A.change i j) ∘ q) (Icc a b) :=
      fun t ht => ((Atlas.change_smooth (he t ht)).continuousAt_fderiv (by simp)).comp_continuousWithinAt
        (h.continuous_param t ht)
    exact hc.clm_apply h.regular.2

end Arc

namespace Riemannian

def length (G : Riemannian A) (i : I) (a b : ℝ) (q u : ℝ → E3) : ℝ :=
  ∫ s in a..b, speed (G.form i) q u s

variable (G : Riemannian A)

lemma length_nonneg (h : a ≤ b) : 0 ≤ G.length i a b q u :=
  intervalIntegral.integral_nonneg h (fun _ _ => speed_nonneg _ _ _ _)

lemma length_split (h : Arc A i a b q u) (ht : t ∈ Icc a b) :
    G.length i a t q u + G.length i t b q u = G.length i a b q u :=
  intervalIntegral.integral_add_adjacent_intervals ((h.sub le_rfl ht.1 ht.2).integrable G)
    ((h.sub ht.1 ht.2 le_rfl).integrable G)

lemma length_change (h : Arc A i a b q u) (hm : MapsTo (A.patch i ∘ q) (Icc a b) (A.patch j).target) :
    G.length i a b q u = G.length j a b (A.change i j ∘ q)
      (fun t => fderiv ℝ (A.change i j) (q t) (u t)) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.ordered]
  intro t ht
  exact congrArg Real.sqrt (G.change i j _ ⟨h.domain ht,hm ht⟩ _ _)

end Riemannian

lemma Core.enlarge [Nonempty X] [WeaklyLocallyCompactSpace X] (A : Atlas I X)
    {K : Set X} (hK : IsCompact K) : ∃ D : Core A, K ⊆ interior D.carrier := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨L,hL,h⟩ := exists_compact_superset ((A.compact.union hK).insert x)
  exact ⟨⟨L,hL,fun y hy => h (Or.inr (Or.inl hy)),x,interior_subset (h (Or.inl rfl))⟩,
    fun y hy => h (Or.inr (Or.inr hy))⟩

lemma Core.outside (D : Core A) {x : X} (hx : x ∉ D.carrier) : x ∉ A.boundary :=
  fun h => hx (interior_subset (D.neighborhood h))

end StationaryEnds.Completeness.Full
