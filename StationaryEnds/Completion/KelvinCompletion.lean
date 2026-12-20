module

public import StationaryEnds.Completion.KelvinReduction
public import StationaryEnds.OrbitTransport

/-!
# Analytic completion with the defining function and physical equations

The same metric and potentials extend across the puncture. Their coordinate
representatives give an analytic completion in the interface of the
multipole theorem with squared distance as defining function.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Punctured Eikonal Unrestricted

variable {G G' I I' : MetricField} {U V : Pair} {z : Coords} {R r : ℝ}

theorem CoordinateOrbit.congr (h : CoordinateOrbit G I U z)
    (hg : inCoords G =ᶠ[𝓝 z] inCoords G')
    (hi : inCoords I =ᶠ[𝓝 z] inCoords I')
    (hu : ∀ k, inCoords (U k) =ᶠ[𝓝 z] inCoords (V k)) :
    CoordinateOrbit G' I' V z := by
  have hg' : StationaryEnds.confMetric invSq (inCoords G) =ᶠ[𝓝 z]
      StationaryEnds.confMetric invSq (inCoords G') :=
    hg.mono fun _ e => congrArg (fun M : Mat3 => _ • M) e
  have hi' : confInv invSq (inCoords I) =ᶠ[𝓝 z] confInv invSq (inCoords I') :=
    hi.mono fun _ e => congrArg (fun M : Mat3 => _ • M) e
  have hy : ernstY (inCoords (U 0)) (inCoords (U 1)) =ᶠ[𝓝 z]
      ernstY (inCoords (V 0)) (inCoords (V 1)) := by
    filter_upwards [hu 0, hu 1] with y hm hj
    simp only [ernstY, ernstPF, hm, hj]
  have ht (i j : Fin 3) : stressT minkowski21L (ernstY (inCoords (U 0)) (inCoords (U 1))) i j z =
      stressT minkowski21L (ernstY (inCoords (V 0)) (inCoords (V 1))) i j z := by
    simp only [stressT, pd_congr hy]
  constructor
  · intro i j
    rw [← ricci_congr hg' hi', h.ric, ht]
  · intro k
    have hf : (fun y => Real.sqrt (sqR y) * inCoords (U k) y) =ᶠ[𝓝 z]
        fun y => Real.sqrt (sqR y) * inCoords (V k) y :=
      (hu k).mono fun _ e => congrArg (fun t => _ * t) e
    have hk := h.lap k
    rw [covLap_congr hg' hi'.self_of_nhds, covLap_congr_fun hf] at hk
    simpa only [curvedTrace, hi'.self_of_nhds, ht, (hu k).self_of_nhds] using hk

theorem coordMap_ne_zero {z : Coords} (h : z ≠ 0) : coordMap z ≠ 0 :=
  fun e => h (coordMap.injective (e.trans (map_zero coordMap).symm))

theorem coordMap_ball (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0 : Coords), coordMap z ∈ ball (0 : R3) r := by
  have hc : Tendsto coordMap (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (coordMap.continuous.continuousAt (x := 0)).tendsto
  exact hc.eventually (ball_mem_nhds _ hr)

theorem coordMap_punct (hr : 0 < r) :
    ∀ᶠ z in 𝓝[≠] (0 : Coords), coordMap z ∈ punct r := by
  filter_upwards [(coordMap_ball hr).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hn
  exact ⟨hz,coordMap_ne_zero hn⟩

theorem analytic_inCoords {f : Scalar} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (inCoords f) 0 := by
  have h' : AnalyticAt ℝ f (coordMap 0) := by rwa [map_zero]
  exact h'.comp (coordMap.analyticAt 0)

theorem LocalCompletion.chart {Z : MetricField} (h : LocalCompletion r U G I Z)
    (hr : 0 < r) : Chart radS (inCoords G) := by
  refine ⟨fun i j => analytic_inCoords (f := fun y => G y i j)
    (h.metric i j _ (mem_ball_self hr)), ?_, ?_, analyticAt_radS,
    eventually_mem_nhdsWithin.mono fun _ hn => radS_pos hn, by simp [radS], ?_, ?_⟩
  · exact (coordMap_ball hr).mono fun _ hz => h.symmetric _ hz
  · rw [inCoords, map_zero, h.origin]
  · intro i
    rw [radS_eq_sqR_fun, pd_sqR]
    simp
  · intro i j
    rw [radS_eq_sqR_fun, show pd j sqR = fun x => 2 * x j from
      funext fun x => pd_sqR x j, pd_const_mul (differentiableAt_coord j _), pd_coord]
    simp [Matrix.one_apply, eq_comm]

theorem LocalCompletion.full {Z : MetricField} (h : LocalCompletion r U G I Z)
    (hr : 0 < r)
    (ho : ∀ᶠ z in 𝓝[≠] (0 : Coords), CoordinateOrbit G (fun t => (G t)⁻¹) U z) :
    FullCompletion radS (inCoords (U 0)) (inCoords (U 1)) (inCoords G) := by
  refine ⟨⟨h.chart hr, analytic_inCoords (h.potentials 0 _ (mem_ball_self hr)),
    analytic_inCoords (h.potentials 1 _ (mem_ball_self hr)), ?_⟩, ?_⟩
  · rw [factor_radS, potentials_radS]
    exact ho.mono fun _ hz => hz.ric
  · rw [factor_radS, potentials_radS]
    filter_upwards [ho] with z hz
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    have ep (f : Coords → ℝ) : physicalPot radS f = fun x => Real.sqrt (sqR x) * f x := by
      rw [radS_eq_sqR_fun]
      rfl
    rw [ep]
    rcases hu with rfl | rfl
    · exact hz.lap 0
    · exact hz.lap 1

theorem complete_orbit (hr : 0 < r)
    (ho : ∀ y ∈ punct r, CoordinateOrbit G (fun t => (G t)⁻¹) U (vec y))
    (he : ∀ k, EqOn (V k) (U k) (punct r)) :
    ∀ᶠ z in 𝓝[≠] (0 : Coords),
      CoordinateOrbit (completeMetric G) (fun t => (completeMetric G t)⁻¹) V z := by
  filter_upwards [coordMap_punct hr] with z hz
  have hn : ∀ᶠ w in 𝓝 z, coordMap w ∈ punct r :=
    coordMap.continuous.continuousAt.eventually ((isOpen_punct _).mem_nhds hz)
  refine (ho _ hz).congr ?_ ?_ ?_
  · exact hn.mono fun _ hw => (completeMetric_eq G hw).symm
  · exact hn.mono fun _ hw => congrArg Inv.inv (completeMetric_eq G hw).symm
  · exact fun k => hn.mono fun _ hw => (he k hw).symm

end Ernst

open Ernst Eikonal

/-- An analytic completion in the same form needed by the radial reduction
for the moment theorem. Both potentials are extensions of the original
ones on a common punctured ball. -/
structure KelvinCompletion (r : ℝ) (G : MetricField) (U V : Pair) : Prop where
  radius : 0 < r
  agrees : ∀ k, EqOn (V k) (U k) (punct r)
  fields : LocalCompletion r V (completeMetric G)
    (completeMetric (fun y => (G y)⁻¹)) (metricEuler (completeMetric G))
  positive : ∀ y ∈ ball (0:R3) r, (completeMetric G y).PosDef
  first : ∀ i j, fderiv ℝ (fun x => completeMetric G x i j) 0 = 0
  orbit : FullCompletion radS (inCoords (V 0)) (inCoords (V 1))
    (inCoords (completeMetric G))

/-- Analytic conformal completion from weighted radial estimates and the
physical orbit equations on a punctured ball. This chooses neither a mass
sign nor a nonzero value for the leading mass coefficient. -/
theorem KelvinBounds.analytic_completion {R : ℝ} {G : MetricField} {U : Pair}
    (h : KelvinBounds R G U)
    (ho : ∀ y ∈ punct R, CoordinateOrbit G (fun t => (G t)⁻¹) U (vec y)) :
    ∃ r : ℝ, r < R ∧ ∃ V : Pair, KelvinCompletion r G U V := by
  obtain ⟨r,hr,hrR,V,he,hv,hf,_,_⟩ := (h.punctured ho).analytic_extension
  have sub : (punct r : Set R3) ⊆ punct R := fun _ hy =>
    ⟨ball_subset_ball hrR.le hy.1,hy.2⟩
  refine ⟨r,hrR,V,hr,he,hv,?_,hf,
    hv.full hr (complete_orbit hr (fun y hy => ho y (sub hy)) he)⟩
  intro y hy
  by_cases h0 : y = 0
  · rw [h0,completeMetric_zero]
    exact Matrix.PosDef.one
  · have hp : y ∈ punct r := ⟨hy,h0⟩
    rw [completeMetric_eq G hp]
    exact h.positive _ (sub hp)

end StationaryEnds.Completion.Coupled
