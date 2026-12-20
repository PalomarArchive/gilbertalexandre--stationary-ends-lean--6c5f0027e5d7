module

public import StationaryEnds.Completion.RawClassification

/-!
# Rigidity in the original stationary coordinates

The zero list gives the Minkowski spacetime germ. On every nonflat end
the normalized time is recovered from an arbitrary isometry up to sign.
The formula also keeps the actual clock factors of the two physical
representatives. The first nonvanishing rank and unique center are then
available on the raw exteriors.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix SectionChange StationaryEnds.Punctured
open Marked (Transform atEnd)

variable {Q Q' : MetricField} {v v' w : Scalar} {α α' : Coords → Coords}
  {s s' : ℝ} {A B : Compact} {Φ Ψ Υ Χ F G : Transform}

theorem metricC3_atEnd (h : ∀ᶠ x in infinity, FiniteVacuumAt Q v α x) :
    let g := stat4 (inCoords v) α (inCoords Q)
    ∀ᶠ p in atEnd, MetricC3 g (fun y => (g y)⁻¹) p := by
  filter_upwards [exterior_space.eventually (ADM.eventually_local h)] with p hp
  have hx := hp.self_of_nhds
  have hg : MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (spat p) :=
    metricC3_inCoords hx.metric
      (hp.mono fun _ e => Matrix.mul_nonsing_inv _ e.positive.det_pos.ne'.isUnit)
      (hp.mono fun _ e => by simpa using e.positive.isHermitian.eq)
  exact metricC3_literal (metricC3_stat4 (hx.norm.comp (spat p) coordMap.contDiff.contDiffAt)
    hx.lapse.ne' (contDiffAt_pi.mp hx.shift) hg)

namespace Realizes

theorem flat_iff (h : Realizes Q v α s A Φ Ψ)
    (hv : ∀ᶠ x in infinity, FiniteVacuumAt Q v α x) :
    (∀ᶠ p in atEnd, FlatAt (stat4 (inCoords v) α (inCoords Q)) p) ↔ A.moments = 0 :=
  (h.bare.flat_iff inner_stable outer_stable A.metricC3 (metricC3_atEnd hv)).symm.trans A.flat_iff

theorem first_iff (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ)
    (T : Bare atEnd atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) F G) (n : ℕ) :
    First A.moments n ↔ First B.moments n :=
  (h.bare.compose (T.compose (h'.bare.reverse outer_stable))).first_iff n

theorem reverse_time (h : Realizes Q v α s A Φ Ψ) : Time atEnd Ψ (√s) := by
  filter_upwards [h.bare.returns.eventually (inner_stable h.bare.left),h.bare.right,
    h.bare.returns.eventually h.bare.diff,h.bare.diff_inv,
    h.bare.returns.eventually h.time] with p he hr hd hi hh
  change Φ (Ψ p) = p at hr
  have hx := congrArg (fun L : Event →L[ℝ] Event => L vector)
    ((show Ψ ∘ Φ =ᶠ[𝓝 (Ψ p)] id from he).fderiv_eq (𝕜:=ℝ))
  rw [fderiv_comp _ (by rwa [hr]) hd,ContinuousLinearMap.comp_apply,fderiv_id,
    ContinuousLinearMap.id_apply,hr,hh,map_smul] at hx
  simpa using (eq_inv_smul_iff₀ (inv_ne_zero (Real.sqrt_pos.mpr h.positive).ne')).mpr hx

theorem time_of_conjugate (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ)
    (T : Bare atEnd atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) F G)
    {ε : ℝ} (ht : Time innerEnd (Χ ∘ F ∘ Φ) ε) : Time atEnd F (√s * ε * (√s')⁻¹) := by
  have U := (h.bare.compose T).compose (h'.bare.reverse outer_stable)
  have he := ((h.bare.reverse outer_stable).compose U).compose_time h'.bare
    ((h.bare.reverse outer_stable).compose_time U h.reverse_time ht) h'.time
  refine he.congr outer_stable ?_
  filter_upwards [h.bare.right,T.sends.eventually h'.bare.right] with p hp hq
  change Φ (Ψ p) = p at hp
  simp only [Function.comp_apply,hp]
  exact hq

/-- On a nonflat exterior any isometry recovers the normalized
stationary time up to sign. The clock factors are those of the actual
spacetimes on the two sides. -/
theorem stationary (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ)
    (T : Bare atEnd atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) F G) (hn : B.moments ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Time atEnd F (√s * ε * (√s')⁻¹) := by
  obtain ⟨ε,he,ht⟩ := (h.bare.compose (T.compose (h'.bare.reverse outer_stable))).stationary hn
  exact ⟨ε,he,h.time_of_conjugate h' T ht⟩

theorem time_of_future (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ)
    (T : Bare atEnd atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) F G) (hn : B.moments ≠ 0)
    (ht : Future atEnd (stat4 (inCoords v') α' (inCoords Q')) F) :
    Time atEnd F (√s / √s') := by
  have R := h'.chart.reverse inner_stable outer_stable
  have U := h.bare.compose (T.compose R.bare)
  have hf := h.chart.future_left (T.compose R.bare) (R.future_right T ht)
  simpa only [mul_one,div_eq_mul_inv] using
    h.time_of_conjugate h' T (U.future_link hn hf).preserves_time

end Realizes

namespace RawEnd

variable {A B : RawEnd}

theorem vacuum (A : RawEnd) : ∀ᶠ x in infinity, FiniteVacuumAt A.Q A.v A.α x := by
  rcases A.asymptotics with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h.vacuum

theorem flat_iff (A : RawEnd) : (∀ᶠ p in atEnd, FlatAt A.metric p) ↔ A.compact.moments = 0 := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  exact h.flat_iff A.vacuum

theorem first_iff (T : Bare atEnd atEnd A.metric B.metric F G) (n : ℕ) :
    First A.compact.moments n ↔ First B.compact.moments n := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  obtain ⟨_,_,h'⟩ := B.compact_spec
  exact h.first_iff h' T n

theorem stationary (T : Bare atEnd atEnd A.metric B.metric F G)
    (hn : ¬ ∀ᶠ p in atEnd, FlatAt B.metric p) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Time atEnd F ε := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  obtain ⟨_,_,h'⟩ := B.compact_spec
  simpa using h.stationary h' T (mt B.flat_iff.mpr hn)

theorem future_link (T : Bare atEnd atEnd A.metric B.metric F G)
    (hn : ¬ ∀ᶠ p in atEnd, FlatAt B.metric p) (hf : Future atEnd B.metric F) :
    Link atEnd atEnd A.metric B.metric F G := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  obtain ⟨_,_,h'⟩ := B.compact_spec
  exact T.link (by simpa using h.time_of_future h' T (mt B.flat_iff.mpr hn) hf)

theorem unique_center (hn : ¬ ∀ᶠ p in atEnd, FlatAt A.metric p) :
    ∃! z, A.compact.IsCenter z :=
  Compact.unique_center (mt A.flat_iff.mpr hn)

theorem minkowski_stat :
    stat4 (inCoords (fun _ => (1:ℝ))) (fun _ => 0) (inCoords (fun _ => (1:Mat3))) =
      (fun _ => eta4) := by
  funext p
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stat4,inCoords,stationaryMetric4D,eta4,blk4]

noncomputable def minkowski : RawEnd where
  Q := fun _ => 1
  v := fun _ => 1
  α := fun _ => 0
  smooth := Eventually.of_forall fun _ => contDiffAt_const
  asymptotics := Or.inl ⟨by
    apply rawExterior_of_ricci (by decide)
    · intro i j
      simp only [sub_self]
      exact Completion.Estimate.zero_fun _ _ _
    · simp only [sub_self]
      exact Completion.Estimate.zero_fun _ _ _
    · intro i j
      simp only [pd_const_fun,sub_self]
      exact Completion.Estimate.zero_fun _ _ _
    · rw [minkowski_stat]
      filter_upwards with x
      refine ⟨Matrix.PosDef.one,one_pos,contDiffAt_const,?_⟩
      intro i j
      rw [ricci]
      exact Finset.sum_eq_zero fun k _ => Marked.flatAt_eta4 _ k i k j,
    Eventually.of_forall fun _ => Matrix.one_mulVec _⟩

theorem minkowski_metric : minkowski.metric = fun _ => eta4 := minkowski_stat

theorem minkowski_moments : minkowski.compact.moments = 0 := by
  rw [← minkowski.flat_iff,minkowski_metric]
  exact Eventually.of_forall Marked.flatAt_eta4

/-- Flatness of the actual spacetime is equivalent to the Minkowski
germ, with the time and spatial orientations preserved. -/
theorem minkowski_iff (A : RawEnd) : A.Unmarked minkowski ↔ ∀ᶠ p in atEnd, FlatAt A.metric p := by
  rw [unmarked_iff,A.flat_iff]
  constructor
  · rintro ⟨_,_,h,_,_⟩
    exact h.zero_iff.mpr minkowski_moments
  · intro h
    exact Compact.Isometric.unmarked (Compact.isometric_iff.mpr
      (h.trans minkowski_moments.symm))

end RawEnd

end StationaryEnds.Completion.Coupled.Ernst
