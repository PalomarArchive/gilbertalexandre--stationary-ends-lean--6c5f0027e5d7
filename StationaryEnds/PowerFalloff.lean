module

public import StationaryEnds.CoordinateFalloff

/-!
# Power-law bounds for Killing transport

The estimates in the stationary Killing argument apply with any positive
exponent. The analytic solutions give the case `β = 1`.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange

/-- Uniform bounds at every time in a Cartesian stationary product chart. -/
structure PowerFalloff (β : ℝ) (g : Spacetime) : Prop where
  positive : 0 < β
  smooth : ∀ᶠ p in atEnd, MetricC3 g (fun z => (g z)⁻¹) p
  stationary : ∀ᶠ p in atEnd, ∀ i j, pd 0 (fun z => g z i j) p = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atEnd,
    (∀ i j, |g p i j - eta4 i j| ≤ C / eucR (spat p) ^ β) ∧
    (∀ i j k, |pd i (fun z => g z j k) p| ≤ C / eucR (spat p) ^ (1+β)) ∧
    (∀ i j k, |christoffel g (fun z => (g z)⁻¹) i j k p| ≤ C / eucR (spat p) ^ (1+β)) ∧
    ∀ i j k l, |pd i (christoffel g (fun z => (g z)⁻¹) j k l) p| ≤ C / eucR (spat p) ^ (2+β)

theorem CoordinateFalloff.power {g : Spacetime} (h : CoordinateFalloff g) :
    PowerFalloff 1 g := by
  refine ⟨one_pos, h.smooth, h.stationary, ?_⟩
  obtain ⟨C, hp, hc⟩ := h.bounds
  refine ⟨C, hp, ?_⟩
  filter_upwards [hc] with p he
  norm_num [Real.rpow_ofNat] at *
  exact he

end StationaryEnds.Marked
