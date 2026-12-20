module

public import StationaryEnds.RiemannianAppendix.BlowdownDevelopment

/-!
# The limiting angular development is one-to-one and onto

Choose a direction on the unit link by geodesic polar angles. The cut
radius theorem and the angular-length estimate force all meridians to
meet at the antipode. Before the first cut, uniqueness of minimizing
rays identifies all other angles. Thus transferring the cylinder of
rays to physical space gives no extra sheets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def azimuths := Icc 0 (2 * π)

namespace PolarLink

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ} (L : PolarLink Y K)

/-- Metric facts about a geodesic exponential map and its minimizing domain.
The comparison of two azimuths uses the speed of the angular curve `J`. -/
structure Minimizing : Prop where
  radial : ∀ φ ∈ azimuths, ∀ t ∈ Icc 0 (L.cut φ), dist (L.exp t φ) L.north = t
  exp_cont : ∀ φ ∈ azimuths, ContinuousOn (fun t => L.exp t φ) (Icc 0 (L.cut φ))
  direction : ∀ t φ ψ, cos φ = cos ψ → sin φ = sin ψ → L.exp t φ = L.exp t ψ
  unique : ∀ φ ∈ azimuths, ∀ ψ ∈ azimuths, ∀ t > 0, t < L.cut φ → t < L.cut ψ →
    L.exp t φ = L.exp t ψ → cos φ = cos ψ ∧ sin φ = sin ψ
  onto : ∀ y, ∃ φ ∈ azimuths, ∃ t ∈ Icc 0 (L.cut φ), L.exp t φ = y
  length : ∀ t > 0, (∀ φ ∈ azimuths, t < L.cut φ) → ∀ B : ℝ,
    (∀ φ ∈ azimuths, L.J φ t ≤ B) → ∀ φ ∈ azimuths, ∀ ψ ∈ azimuths,
      dist (L.exp t φ) (L.exp t ψ) ≤ B * |φ - ψ|

variable {L}

theorem Minimizing.antipode (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {φ ψ : ℝ} (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    L.exp π φ = L.exp π ψ := by
  have hc (a : ℝ) (ha : a ∈ azimuths) :
      ContinuousOn (fun t => L.exp t a) (Icc 0 π) := by
    rw [← L.cut_eq_pi hK ha]
    exact hm.exp_cont a ha
  have he (t : ℝ) (ht : t ∈ Ioo 0 π) :
      dist (L.exp t φ) (L.exp t ψ) ≤ sin t * |φ - ψ| := by
    have hlt (a : ℝ) (ha : a ∈ azimuths) : t < L.cut a := by
      rw [L.cut_eq_pi hK ha]
      exact ht.2
    exact hm.length t ht.1 hlt (sin t) (fun a ha =>
      (L.sine hK ht.1.le (hlt a ha)).le) φ hφ ψ hψ
  have hπ : π ∈ closure (Ioo 0 π) := by rw [closure_Ioo pi_pos.ne]; exact ⟨pi_pos.le,le_rfl⟩
  have ht : Tendsto (fun t => dist (L.exp t φ) (L.exp t ψ)) (𝓝[Ioo 0 π] π)
      (𝓝 (dist (L.exp π φ) (L.exp π ψ))) :=
    Tendsto.dist ((hc φ hφ π ⟨pi_pos.le,le_rfl⟩).mono Ioo_subset_Icc_self)
      ((hc ψ hψ π ⟨pi_pos.le,le_rfl⟩).mono Ioo_subset_Icc_self)
  have : NeBot (𝓝[Ioo 0 π] π) := mem_closure_iff_nhdsWithin_neBot.mp hπ
  have h := le_of_tendsto_of_tendsto ht
    ((Real.continuous_sin.continuousWithinAt (x := π) (s := Ioo 0 π)).mul_const |φ - ψ|)
    (eventually_mem_nhdsWithin.mono he)
  simpa using h

theorem Minimizing.polar_iff (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {R θ σ φ ψ : ℝ} (hR : 0 < R) (hθ : θ ∈ Icc 0 π) (hσ : σ ∈ Icc 0 π)
    (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    sph R θ φ = sph R σ ψ ↔ L.exp θ φ = L.exp σ ψ := by
  have same (t : ℝ) (ht : t ∈ Icc 0 π) :
      sph R t φ = sph R t ψ ↔ L.exp t φ = L.exp t ψ := by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp [sph,L.start]
    rcases ht.2.eq_or_lt with rfl | hπ
    · simp [sph,hm.antipode hK hφ hψ]
    have hsin := sin_pos_of_pos_of_lt_pi h0 hπ
    constructor
    · intro he
      have h₁ := congrArg (fun v : E3 => v 0) he
      have h₂ := congrArg (fun v : E3 => v 1) he
      simp only [sph,sv_apply_zero,sv_apply_one] at h₁ h₂
      exact hm.direction _ _ _
        (mul_left_cancel₀ hsin.ne' (mul_left_cancel₀ hR.ne' h₁))
        (mul_left_cancel₀ hsin.ne' (mul_left_cancel₀ hR.ne' h₂))
    · intro he
      obtain ⟨hc,hs⟩ := hm.unique φ hφ ψ hψ t h0
        (by rwa [L.cut_eq_pi hK hφ]) (by rwa [L.cut_eq_pi hK hψ]) he
      rw [sph,sph,hc,hs]
  constructor
  · intro he
    have h := congrArg (fun v : E3 => v 2) he
    simp only [sph,sv_apply_two] at h
    obtain rfl := injOn_cos hθ hσ (mul_left_cancel₀ hR.ne' h)
    exact (same θ hθ).mp he
  · intro he
    have h := congrArg (fun z => dist z L.north) he
    rw [hm.radial φ hφ θ (by rwa [L.cut_eq_pi hK hφ]),
      hm.radial ψ hψ σ (by rwa [L.cut_eq_pi hK hψ])] at h
    subst σ
    exact (same θ hθ).mpr he

/-- Every nonzero position specifies a direction by its polar angles.
Only values within the model annulus enter subsequent formulas. -/
def point (L : PolarLink Y K) (x : E3) : Y := by
  classical
  exact if hx : 0 < ‖x‖ then
    L.exp (spherical_representation x hx).choose (spherical_representation x hx).choose_spec.2.choose
  else L.north

theorem Minimizing.point_sph (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {R θ φ : ℝ} (hR : 0 < R) (hθ : θ ∈ Icc 0 π) (hφ : φ ∈ azimuths) :
    L.point (sph R θ φ) = L.exp θ φ := by
  let x := sph R θ φ
  have hx : 0 < ‖x‖ := by simpa [x,norm_sph hR] using hR
  have h := (spherical_representation x hx).choose_spec
  change L.point x = _
  rw [point,dite_eq_left hx]
  refine (hm.polar_iff hK hR h.1 hθ h.2.choose_spec.1 hφ).mp ?_
  have he := h.2.choose_spec.2
  exact ((congrArg (fun a => sph a (spherical_representation x hx).choose h.2.choose)
    (show ‖x‖ = R from norm_sph hR θ φ)).symm).trans he.symm

theorem Minimizing.coordinates (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    (I : Set ℝ) (hI : I ⊆ Ioi 0) :
    BijOn (fun x => (‖x‖,L.point x)) {x | ‖x‖ ∈ I} (I ×ˢ (univ : Set Y)) := by
  refine ⟨fun _ hx => ⟨hx,mem_univ _⟩,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨θ,hθ,φ,hφ,hs⟩ := spherical_representation x (hI hx)
    obtain ⟨σ,hσ,ψ,hψ,hs'⟩ := spherical_representation y (hI hy)
    have hr : ‖x‖ = ‖y‖ := congrArg Prod.fst he
    have hp : L.point x = L.point y := congrArg Prod.snd he
    rw [hr] at hs
    have hR : 0 < ‖y‖ := hI hy
    have hx' := congrArg L.point hs
    have hy' := congrArg L.point hs'
    rw [hm.point_sph hK hR hθ hφ] at hx'
    rw [hm.point_sph hK hR hσ hψ] at hy'
    exact hs.trans (((hm.polar_iff hK hR hθ hσ hφ hψ).mpr
      (hx'.symm.trans (hp.trans hy'))).trans hs'.symm)
  · rintro ⟨r,y⟩ ⟨hr,_⟩
    have hr' : 0 < r := hI hr
    obtain ⟨φ,hφ,θ,hθ,rfl⟩ := hm.onto y
    rw [L.cut_eq_pi hK hφ] at hθ
    refine ⟨sph r θ φ,?_,?_⟩
    · change ‖sph r θ φ‖ ∈ I
      rwa [norm_sph hr']
    · dsimp only
      rw [norm_sph hr',hm.point_sph hK hr' hθ hφ]

end PolarLink

end StationaryEnds.RiemannianAppendix.Blowdown
