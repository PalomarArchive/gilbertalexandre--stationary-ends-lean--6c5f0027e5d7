module

public import StationaryEnds.RiemannianAppendix.TubeIntegration

/-!
# Smooth time and angular coordinates on collar images

Local inverses agree on time and on both circle coordinates. Compact
closed subcollars control the extensions outside the full open tube.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Cut.FacePatch

namespace Cut.Stokes.Tube

variable (T : Tube) {x : E3}

def zone := T.φ '' strip

def coordinates (x : E3) := splitL (Function.invFunOn T.φ strip x)

def height (x : E3) := (T.coordinates x).1

def angles (x : E3) := flatTorus.φ (T.coordinates x).2

theorem properties (hx : x ∈ T.zone) :
    |T.height x| < 4 ∧ T.slice (T.height x) (T.coordinates x).2 = x := by
  obtain ⟨hp,he⟩ := Function.invFunOn_pos (show ∃ p ∈ strip, T.φ p = x from hx)
  refine ⟨hp,?_⟩
  rw [slice,Function.comp_apply,height,coordinates,join_split,he]

theorem at_point (hx : x ∈ strip) :
    T.height (T.φ x) = (splitL x).1 ∧ T.angles (T.φ x) = flatTorus.φ (splitL x).2 := by
  obtain ⟨hp,he⟩ := Function.invFunOn_pos (show ∃ p ∈ strip, T.φ p = T.φ x from ⟨_,hx,rfl⟩)
  exact (T.fibers _ hp _ hx).mp he

theorem slice_zone {t : ℝ} (ht : |t| < 4) (z : Plane) : T.slice t z ∈ T.zone :=
  ⟨_,join_mem ht z,rfl⟩

theorem slice_height {t : ℝ} (ht : |t| < 4) (z : Plane) : T.height (T.slice t z) = t := by
  simpa only [slice,Function.comp_apply,split_join] using (T.at_point (join_mem ht z)).1

theorem slice_angles {t : ℝ} (ht : |t| < 4) (z : Plane) : T.angles (T.slice t z) = flatTorus.φ z := by
  simpa only [slice,Function.comp_apply,split_join] using (T.at_point (join_mem ht z)).2

theorem inverse (hx : x ∈ T.zone) :
    ∃ u : E3 → E3, ContDiffAt ℝ 2 u x ∧ ∀ᶠ y in 𝓝 x, u y ∈ strip ∧ T.φ (u y) = y := by
  obtain ⟨p,hp,rfl⟩ := hx
  let L := ((fderiv ℝ T.φ p).toLinearMap.equivOfDetNeZero (T.positive _ hp).ne').toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 2 T.φ p := T.smooth.contDiffAt
  have hd : HasFDerivAt T.φ L.toContinuousLinearMap p :=
    (hc.differentiableAt (by simp)).hasFDerivAt
  let D := hc.toOpenPartialHomeomorph T.φ hd (by simp)
  have hp' : p ∈ D.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hm : T.φ p ∈ D.target := D.map_source hp'
  have hi : ContDiffAt ℝ 2 D.symm (T.φ p) := hc.to_localInverse hd (by simp)
  have he : D.symm (T.φ p) = p := D.left_inv hp'
  have hs : ∀ᶠ y in 𝓝 (T.φ p), D.symm y ∈ strip :=
    hi.continuousAt (open_strip.mem_nhds (he.symm ▸ hp))
  exact ⟨D.symm,hi,(hs.and (D.open_target.mem_nhds hm)).mono fun _ h => ⟨h.1,D.right_inv h.2⟩⟩

theorem open_zone : IsOpen T.zone := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨u,-,hu⟩ := T.inverse hx
  exact hu.mono fun _ h => ⟨_,h⟩

theorem height_smooth (hx : x ∈ T.zone) : ContDiffAt ℝ 2 T.height x := by
  obtain ⟨u,hu,h⟩ := T.inverse hx
  refine (splitL.contDiff.contDiffAt.comp x hu).fst.congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  exact (congrArg T.height hy.2.symm).trans (T.at_point hy.1).1

theorem angular_smooth (hx : x ∈ T.zone) :
    SmoothAt (fun y => (T.angles y).1) x ∧ SmoothAt (fun y => (T.angles y).2) x := by
  obtain ⟨u,hu,h⟩ := T.inverse hx
  have he : ∀ᶠ y in 𝓝 x, T.angles y = flatTorus.φ (splitL (u y)).2 :=
    h.mono fun _ hy => (congrArg T.angles hy.2.symm).trans (T.at_point hy.1).2
  have hs := (splitL.contDiff.contDiffAt.comp x hu).snd
  exact ⟨⟨_,hs.fst,he.mono fun _ hy => (congrArg Prod.fst hy).symm⟩,
    ⟨_,hs.snd,he.mono fun _ hy => (congrArg Prod.snd hy).symm⟩⟩

def closedZone (d : ℝ) := {x | x ∈ T.zone ∧ |T.height x| ≤ d}

theorem closedZone_compact {d : ℝ} (hd : d < 4) : IsCompact (T.closedZone d) := by
  have he : T.closedZone d = (T.φ ∘ splitL.symm) '' (Icc (-d) d ×ˢ square) := by
    ext y
    constructor
    · rintro ⟨hy,hh⟩
      obtain ⟨ht,he⟩ := T.properties hy
      obtain ⟨z,hz,ha⟩ := tile_rep (T.coordinates y).2
      have hm : z ∈ square := ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2.le,hz.2.2.le⟩
      exact ⟨(T.height y,z),⟨abs_le.mp hh,hm⟩,
        ((T.slice_eq ht ht).mpr ⟨rfl,ha.symm⟩).trans he⟩
    rintro ⟨⟨t,z⟩,ht,rfl⟩
    have h : |t| ≤ d := abs_le.mpr ht.1
    exact ⟨T.slice_zone (h.trans_lt hd) z, by
      change |T.height (T.slice t z)| ≤ d
      rw [T.slice_height (h.trans_lt hd)]
      exact h⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image (T.smooth.continuous.comp splitL.symm.continuous)

theorem band_subset : T.band ⊆ T.zone := image_mono in_strip

theorem band_height (hx : x ∈ T.band) : T.height x ∈ Icc 0 1 := by
  obtain ⟨t,ht,z,_,rfl⟩ := T.decompose hx
  rwa [T.slice_height (time_lt ht)]

theorem mem_band (hx : x ∈ T.zone) (ht : T.height x ∈ Icc 0 1) : x ∈ T.band :=
  (T.properties hx).2 ▸ T.slice_mem ht (T.coordinates x).2

theorem profile {χ : E3 → ℝ} {k : ℝ → ℝ}
    (he : ∀ x ∈ T.zone, χ x = k (T.height x)) : T.Profile χ k := by
  intro t ht z
  filter_upwards [open_strip.mem_nhds (join_mem (time_lt ht) z)] with y hy
  rw [Function.comp_apply, he _ ⟨_,hy,rfl⟩,(T.at_point hy).1]

end Cut.Stokes.Tube

end StationaryEnds.RiemannianAppendix
