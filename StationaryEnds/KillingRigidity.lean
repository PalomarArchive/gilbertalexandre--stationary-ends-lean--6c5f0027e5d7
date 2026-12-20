module

public import StationaryEnds.KillingProjectionFlat
public import StationaryEnds.PowerCoordinates

/-!
# Killing rigidity on a nonflat stationary product end

No assumption is made on the ADM mass, the existence of a nonzero
monopole, or the asymptotic behavior of the Killing field. A positive
power of metric decay with two derivatives is enough.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {g : Spacetime} {β : ℝ} {Y : Transform} {v : Event}

theorem Field.flat_of_translation (h : Field g Y) (pg : PowerFalloff β g)
    (hc : ∀ᶠ p in atEnd, pd 0 Y p = 0)
    (hy : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 v)) (hv : spat v ≠ 0) :
    ∀ᶠ p in atEnd, FlatAt g p := by
  obtain ⟨V, α, γ, he, hp⟩ := pg.exists_stat4
  have hr : ∀ᶠ x in spatialInfinity, RegularObserver V α γ x :=
    hp.orbit_data.mono fun _ ⟨h₁,h₂,h₃,_,h₄,h₅,h₆⟩ => ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hf := (h.congr he).spatial_flat hr hp.invariants hc hy hv
  filter_upwards [hf, local_tail he] with p hp hq
  exact hp.congr (show g =ᶠ[𝓝 p] stat4 V α γ from hq).symm

theorem Field.rest (h : Field g Y) (pg : PowerFalloff β g)
    (hn : ¬ ∀ᶠ p in atEnd, FlatAt g p) (hc : ∀ᶠ p in atEnd, pd 0 Y p = 0)
    (hy : Tendsto (Y ∘ includeSpace) ADM.infinity (𝓝 v)) :
    v = v 0 • vector := by
  have hs : spat v = 0 := by
    by_contra hf
    exact hn (h.flat_of_translation pg hc hy hf)
  have hv : space v = 0 := by rw [space_eq, hs]; rfl
  have he := split_event v
  rw [hv, map_zero, zero_add] at he
  exact he.symm

/-- Every Killing field commutes with the stationary field on a tail. -/
theorem Field.commutes (h : Field g Y) (pg : PowerFalloff β g)
    (hn : ¬ ∀ᶠ p in atEnd, FlatAt g p) :
    ∀ᶠ p in atEnd, pd 0 Y p = 0 := by
  obtain ⟨A, hd⟩ := h.derivative pg
  have hy : Tendsto (pd 0 Y ∘ includeSpace) ADM.infinity (𝓝 (A 0)) :=
    tendsto_pi_nhds.mp hd 0
  have he := (h.time pg).rest pg hn (h.second_time pg) hy
  rw [(h.skew pg hd).time, zero_smul] at he
  rw [he] at hy
  exact (h.time pg).unique pg (h.time_derivative pg) hy

/-- Timelikeness on a tail rules out a nonzero spatial rotation. -/
theorem Field.timelike (h : Field g Y) (pg : PowerFalloff β g)
    (hn : ¬ ∀ᶠ p in atEnd, FlatAt g p) (ht : Timelike g Y) :
    ∃ c : ℝ, ∀ᶠ p in atEnd, Y p = c • vector := by
  have hc := h.commutes pg hn
  have hd := h.no_rotation pg hc ht
  obtain ⟨v, hy⟩ := h.translation pg hd
  have he := h.rest pg hn hc hy
  exact ⟨v 0, h.pure_time pg hd (he ▸ hy)⟩

/-- Lemma 13, in coordinate form for full product neighborhoods. -/
theorem rigidity (pg : PowerMetric β g) (hn : ¬ ∀ᶠ p in atEnd, FlatAt g p)
    (h : Field g Y) :
    (∀ᶠ p in atEnd, pd 0 Y p = 0) ∧
    (Timelike g Y → ∃ c : ℝ, ∀ᶠ p in atEnd, Y p = c • vector) :=
  ⟨h.commutes pg.power hn, h.timelike pg.power hn⟩

end

end StationaryEnds.Killing
