module

public import StationaryEnds.RiemannianAppendix.InteriorStokes

/-!
# A scalar transition for one selected boundary torus

Use the circle ramp on just one collar and lift it on all of
Euclidean space. Normalize the lift to vanish on the connected
region. Its derivative is supported on the selected exterior collar.
This avoids a separate separation theorem for each torus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes

theorem lifts_agree_on {E : Type*} [TopologicalSpace E] {S : Set E}
    (hs : IsPreconnected S) {f g : E → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ x ∈ S, (f x:Circle) = (g x:Circle)) {a : E} (ha : a ∈ S) (h : f a = g a) :
    EqOn f g S := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  have hh := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq hf.domRestrict hg.domRestrict
    (funext fun y => he _ y.property) ⟨_,ha⟩ h
  exact fun x hx => congrFun hh ⟨x,hx⟩

namespace Tube

open scoped Classical

variable (T : Tube) {x : E3}

theorem zone_preconnected : IsPreconnected T.zone := by
  let L := ((ContinuousLinearMap.fst ℝ ℝ Plane).comp splitL.toContinuousLinearMap).toLinearMap
  have he : strip = L ⁻¹' Ioo (-4) 4 := by
    ext x
    exact abs_lt (a := (splitL x).1) (b := (4:ℝ))
  exact (show IsPreconnected strip by
    rw [he]
    exact ((convex_Ioo _ _).linear_preimage L).isPreconnected).image _
      T.smooth.continuous.continuousOn

def ramp (x : E3) : Circle :=
  if x ∈ T.zone then (smoothTransition (T.height x):Circle) else 0

theorem ramp_on (hx : x ∈ T.zone) : T.ramp x = (smoothTransition (T.height x):Circle) := by
  rw [ramp,ite_eq_left hx]

theorem ramp_off (hx : x ∉ T.band) : T.ramp x = 0 := by
  by_cases h : x ∈ T.zone
  · rw [T.ramp_on h]
    have ht : T.height x ∉ Icc 0 1 := fun ht => hx (T.mem_band h ht)
    rcases not_and_or.mp ht with hn|hn
    · rw [smoothTransition.zero_of_nonpos (le_of_not_ge hn),AddCircle.coe_zero]
    rw [smoothTransition.one_of_one_le (le_of_not_ge hn),AddCircle.coe_period]
  rw [ramp,ite_eq_right h]

theorem band_closed : IsClosed T.band := by
  have he : T.band = (T.φ ∘ splitL.symm) '' (Icc (0:ℝ) 1 ×ˢ square) := by
    ext y
    constructor
    · intro hy
      obtain ⟨t,ht,z,hz,rfl⟩ := T.decompose hy
      have hm : z ∈ square := ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2.le,hz.2.2.le⟩
      exact ⟨(t,z),⟨ht,hm⟩,rfl⟩
    rintro ⟨⟨t,z⟩,ht,rfl⟩
    exact T.slice_mem ht.1 z
  rw [he]
  exact ((isCompact_Icc.prod isCompact_Icc).image (T.smooth.continuous.comp splitL.symm.continuous)).isClosed

theorem ramp_smooth (x : E3) : SmoothAt T.ramp x := by
  by_cases hx : x ∈ T.zone
  · refine ⟨smoothTransition ∘ T.height,
      (smoothTransition.contDiff (n := 2)).contDiffAt.comp _ (T.height_smooth hx),?_⟩
    filter_upwards [T.open_zone.mem_nhds hx] with y hy
    exact (T.ramp_on hy).symm
  have hh : x ∉ T.band := fun h => hx (T.band_subset h)
  refine (smooth_const 0 x).congr ?_
  filter_upwards [T.band_closed.isOpen_compl.mem_nhds hh] with y hy
  exact (T.ramp_off hy).symm

end Tube

namespace Region

variable {n : ℕ} (R : Region n) (i : Fin n)

theorem ramp_interior (x : E3) (hx : x ∈ R.K) : (R.T i).ramp x = 0 := by
  by_cases h : x ∈ (R.T i).zone
  · rw [(R.T i).ramp_on h,smoothTransition.zero_of_nonpos ((R.sign i _ h).mp hx),
      AddCircle.coe_zero]
  exact (R.T i).ramp_off fun hh => h ((R.T i).band_subset hh)

theorem exterior_cutoff :
    ∃ u : E3 → ℝ, ContDiff ℝ 2 u ∧ EqOn u (fun _ => 0) R.K ∧
      EqOn u (smoothTransition ∘ (R.T i).height) (R.T i).zone ∧
      ∀ x ∉ (R.T i).band, fderiv ℝ u x = 0 := by
  let T := R.T i
  let a := T.slice 0 0
  have ha : a ∈ T.zone := T.slice_zone (by norm_num) _
  have hz : T.height a = 0 := T.slice_height (by norm_num) _
  have hm : a ∈ R.K := (R.sign i _ ha).mpr hz.le
  let f : C(E3,Circle) := ⟨T.ramp,
    continuous_iff_continuousAt.mpr fun x => (T.ramp_smooth x).continuousAt⟩
  have hf : ((0:ℝ):Circle) = f a := by
    rw [AddCircle.coe_zero]
    exact (R.ramp_interior i a hm).symm
  obtain ⟨u,⟨hu,he⟩,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f a 0 hf
  have he' (x : E3) : (u x:Circle) = T.ramp x := congrFun he x
  refine ⟨u,contDiff_iff_contDiffAt.mpr (fun x =>
    (T.ramp_smooth x).lift u.continuous.continuousAt (Eventually.of_forall he')),?_,?_,?_⟩
  · apply lifts_agree_on R.connected.isPreconnected u.continuous.continuousOn continuousOn_const
      _ hm hu
    intro x hx
    rw [he',AddCircle.coe_zero]
    exact R.ramp_interior i x hx
  · have hc : ContinuousOn (smoothTransition ∘ T.height) T.zone := fun x hx =>
      ((smoothTransition.contDiff (n := 2)).continuous.continuousAt.comp
        (T.height_smooth hx).continuousAt).continuousWithinAt
    exact lifts_agree_on T.zone_preconnected u.continuous.continuousOn hc
      (fun y hy => (he' y).trans (T.ramp_on hy)) ha
      (hu.trans (smoothTransition.zero_of_nonpos hz.le).symm)
  intro x hx
  have hh : ∀ᶠ y in 𝓝 x, (u y:Circle) = ((0:ℝ):Circle) := by
    filter_upwards [T.band_closed.isOpen_compl.mem_nhds hx] with y hy
    rw [he',T.ramp_off hy,AddCircle.coe_zero]
  have ht := difference u.continuous.continuousAt (continuousAt_const (y := (0:ℝ))) hh
  rw [ht.fderiv_eq]
  exact fderiv_const_apply _

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
