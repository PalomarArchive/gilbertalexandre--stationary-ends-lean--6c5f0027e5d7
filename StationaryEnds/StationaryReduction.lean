module

public import StationaryEnds.CompactClassification
public import StationaryEnds.PushforwardKilling
public import StationaryEnds.MarkedFlat

/-!
# Recovering the time field of an unmarked analytic end

In the nonflat case a proper isometry of full product tails carries the
stationary field to the stationary field or its negative. The limiting
metric fixes the scale. In the flat case the entire moment list vanishes.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {l m : Filter Event} {g h : Spacetime} {Φ Ψ : Transform} {A B : Compact}

theorem Bare.pull_flat (T : Bare l m g h Φ Ψ) (hl : Stable l)
    (hg : ∀ᶠ p in l, MetricC3 g (fun z => (g z)⁻¹) p)
    (hh : ∀ᶠ p in m, MetricC3 h (fun z => (h z)⁻¹) p)
    (hf : ∀ᶠ p in m, FlatAt h p) : ∀ᶠ p in l, FlatAt g p := by
  filter_upwards [hg, T.sends.eventually hh, T.smooth, hl T.metric, T.sends.eventually hf]
    with p hp hq hΦ hm hF
  exact hF.pull hq hp (hΦ.of_le (by simp)) hm

theorem Bare.flat_iff (T : Bare l m g h Φ Ψ) (hl : Stable l) (hm : Stable m)
    (hg : ∀ᶠ p in l, MetricC3 g (fun z => (g z)⁻¹) p)
    (hh : ∀ᶠ p in m, MetricC3 h (fun z => (h z)⁻¹) p) :
    (∀ᶠ p in l, FlatAt g p) ↔ ∀ᶠ p in m, FlatAt h p :=
  ⟨(T.reverse hm).pull_flat hm hh hg, T.pull_flat hl hg hh⟩

theorem Compact.metricC3 (A : Compact) :
    ∀ᶠ p in innerEnd, MetricC3 A.metric (fun z => (A.metric z)⁻¹) p := by
  have hs : Tendsto spat innerEnd puncture := tendsto_comap
  filter_upwards [hs.eventually A.chart.physical_c3, hs.eventually A.primitive,
    hs.eventually A.smooth] with p hg ha hv
  exact Fields.metricC3 (A := A.fields) hg ha.1 (hv.1.of_le (by simp)) (A.positive _)

theorem Compact.time_negative (A : Compact) :
    ∀ᶠ p in innerEnd, A.metric p 0 0 < 0 := by
  refine Eventually.of_forall fun p => ?_
  change -(A.fields.V (spat p)) < 0
  exact neg_neg_of_pos (A.positive _)

theorem Compact.flat_iff (A : Compact) :
    (∀ᶠ p in innerEnd, FlatAt A.metric p) ↔ A.moments = 0 := by
  obtain ⟨D⟩ := A.radialize 0
  rw [← D.link.bare.flat_iff outer_stable inner_stable D.rep.metricC3 A.metricC3,
    D.rep.flat_iff, D.fixed]

theorem Bare.zero_iff (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) :
    A.moments = 0 ↔ B.moments = 0 := by
  rw [← A.flat_iff, ← B.flat_iff]
  exact T.flat_iff inner_stable inner_stable A.metricC3 B.metricC3

theorem Compact.decaying_chart (A : Compact) :
    ∃ D : Representative, D.moments = A.moments ∧ PowerFalloff 1 D.metric ∧
    ∃ P Q, Link atEnd innerEnd D.metric A.metric P Q := by
  obtain ⟨D⟩ := A.radialize 0
  obtain ⟨E, hE, hα⟩ := D.rep.decaying
  obtain ⟨_, _, T, _⟩ := Representative.isometric_iff.mpr (Representative.equivalent_iff.mp hE)
  exact ⟨E, (Representative.equivalent_iff.mp hE).trans D.fixed, (E.coordinateFalloff hα).power,
    _, _, (Link.of_radial T).compose D.link⟩

theorem Bare.stationary (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hn : B.moments ≠ 0) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Time innerEnd Φ c := by
  obtain ⟨D, _, hg, _, _, U⟩ := A.decaying_chart
  obtain ⟨E, he, hh, _, _, V⟩ := B.decaying_chart
  have hnf : ¬ ∀ᶠ p in atEnd, FlatAt E.metric p := by rwa [E.flat_iff, he]
  have W := U.bare.compose (T.compose (V.reverse outer_stable inner_stable).bare)
  obtain ⟨c, hc, hr⟩ := W.carries_time hg hh hnf
  exact ⟨c, hc, Time.of_conjugate T U V inner_stable inner_stable outer_stable outer_stable hr⟩

theorem Bare.future_link (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ)
    (hn : B.moments ≠ 0) (hf : Future innerEnd B.metric Φ) :
    Link innerEnd innerEnd A.metric B.metric Φ Ψ := by
  obtain ⟨c, hc, ht⟩ := T.stationary hn
  rcases hc with rfl | rfl
  · exact T.link ht
  have : puncture.NeBot := by unfold puncture; infer_instance
  have : innerEnd.NeBot := (slice_tendsto puncture).neBot
  obtain ⟨p, hp, hi, hu⟩ := (ht.and (hf.and (T.sends.eventually B.time_negative))).exists
  rw [hp, smul_dotProduct, vector_norm, smul_eq_mul, neg_one_mul] at hi
  linarith

end

end StationaryEnds.Punctured
