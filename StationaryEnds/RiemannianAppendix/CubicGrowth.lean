module

public import StationaryEnds.RiemannianAppendix.MeasuredCells

/-!
# Cubic volume growth via the torus-cut argument

The hypotheses separate the local differential geometry and Hodge
inputs from the contradiction. Neither the existence of a regular
cut nor a lower bound for any volume ratio is among the inputs. The
piece constructions are only used when all incident faces have genus
one. They need not specify an incidence graph or a homology relation
for the exterior.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {μ : Measure X} {o : X} {r₀ : ℝ} {Φ : E3 ≃ₜ X}

namespace Cut

/-- Uniform local geometry in the units of the current cut.

The smoothing kernels have regular lifts individually. At any choice
of regular levels with a fixed band lower bound, the normalized flow,
area and curvature laws hold with uniform controls. Each connected
truncated region with torus faces has a measured realization, Hodge
data on the bounded side and the local analytic controls at the
requested net scale. The uniform constants do not depend on the
starting index of a sufficiently distant tail. -/
structure Geometry (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (r₀ : ℝ) where
  a : ℝ
  D : ℝ
  radius : 0 < a
  bound : 0 < D
  local_models : ∀ w : ℝ, ∀ hw : 0 < w, w ≤ 1 →
    ∃ L K C : ℝ, 0 < L ∧ 0 < K ∧ 0 < C ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
    ∃ (N r : ℕ) (M : ℝ), 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : ∀ k, Smoothing o (decade n k) a D,
    ∀ T : ∀ k, RegularCut o (decade n k) a D w, (∀ k, (T k).toSmoothing = A k) →
    ∃ (B : ∀ k, Collars μ (T k) L) (d : ℕ → X → X → ℝ),
    ∀ G : ExteriorNormals μ o r₀,
      (Cuts.faces ⟨T,B⟩ Φ G hw d).LocalModels μ o n K C δ₀ M N r

variable [NoncompactSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

namespace Geometry

variable (H : Geometry μ Φ o r₀) (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)

/-- Obtain the quantitative regular cuts by annular packing, compactness
of the bounded lifts and the scalar Sard theorem. -/
theorem regular (hr : 0 ≤ r₀) :
    ∃ w : ℝ, ∃ hw : 0 < w, ∃ L K C : ℝ, 0 < L ∧ 0 < K ∧ 0 < C ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → ∃ (N r : ℕ) (M : ℝ), 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (F : Cuts μ o n H.a H.D w L) (d : ℕ → X → X → ℝ),
        (F.faces Φ G hw d).LocalModels μ o n K C δ₀ M N r := by
  obtain ⟨v,hv,hvcut⟩ := Smoothing.regular_cuts G hr H.radius H.bound
  let w := min v 1
  have hw : 0 < w := lt_min hv zero_lt_one
  have hcut : ∀ᶠ R : ℝ in atTop, ∀ A : Smoothing o R H.a H.D,
      ∃ T : RegularCut o R H.a H.D w, T.toSmoothing = A := by
    filter_upwards [hvcut] with R h A
    obtain ⟨T,rfl⟩ := h A
    have hh : w ≤ v := min_le_left _ _
    exact ⟨⟨T.toSmoothing,T.t,T.level,fun x hx => hh.trans (T.band x (by linarith))⟩,rfl⟩
  obtain ⟨L,K,C,hL,hK,hC,hmodel⟩ := H.local_models w hw (min_le_right _ _)
  refine ⟨w,hw,L,K,C,hL,hK,hC,?_⟩
  intro δ₀ hδ
  obtain ⟨N,r,M,hM,h⟩ := hmodel δ₀ hδ
  refine ⟨N,r,M,hM,?_⟩
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).eventually hcut)
  filter_upwards [h,eventually_ge_atTop k₀] with n hn hn'
  obtain ⟨A,hA⟩ := hn
  choose T hT using fun k => hk₀ (k+n) (hn'.trans (Nat.le_add_left n k)) (A k)
  obtain ⟨B,d,hB⟩ := hA T hT
  exact ⟨⟨T,B⟩,d,hB G⟩

include H G hr

/-- **Theorem 16, positivity.** Assuming collapse first forces every
cut face far enough out to be a torus. On such a tail, the total
volume plus the sum of all boundary areas is uniformly small on every
truncated region. This would give two-sided character extension at
every level, which the ordinary Euclidean annulus rules out. -/
theorem positive (h : EndNormals μ o r₀) :
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) := by
  by_contra hneg
  obtain ⟨w,hw,L,K,C,hL,hK,hC,hmodel⟩ := H.regular G hr
  obtain ⟨δ₀,hδ,hsmall⟩ := Exhaustion.Pieces.no_collapse X hK hC
  obtain ⟨N,r,M,hM,hcontrols⟩ := hmodel δ₀ hδ
  obtain ⟨ε,hε,hε'⟩ := hsmall N r M hM
  let A := areaFactor H.D w L
  let cost := K + (K + K * 100) / A
  have hA : 0 < A := areaFactor_pos hw hL _
  have hcost : 0 < cost := by unfold cost; positivity
  let η := min (A * (4 * π / secBound H.D w L)) (ε / cost)
  have hη : 0 < η := by
    have := secBound_pos hL H.D w
    unfold η
    positivity
  have ht := h.collapse_of_not_positive hneg (by norm_num : (0:ℝ) < 20)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hη))
  obtain ⟨n,⟨F,d,hF⟩,hn⟩ := (hcontrols.and (eventually_ge_atTop n₀)).exists
  have hs : Cuts.Small μ o n η := fun k => hn₀ (k+n) (hn.trans (Nat.le_add_left n k))
  have htori := F.tori Φ G hw d H.bound hL hs (min_le_left _ _)
  obtain ⟨P,hP,hcharts,hscale⟩ := (F.faces Φ G hw d).assemble hF htori
  refine hε' P hP hcharts (fun k Q => ?_)
  have hl : η ≤ ε / cost := min_le_right _ _
  exact (F.mass_small Φ G hw d H.bound hL hs hK (hscale k Q)).trans_le
    ((le_div_iff₀' hcost).mp hl)

/-- The monotonicity, positive limit and two-sided estimates together. -/
theorem cubic (h : EndNormals μ o r₀) :
    AntitoneOn (excessRatio μ o r₀) (Ioi r₀) ∧
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 v) ∧
      (∀ R, r₀ < R → v ≤ excessRatio μ o r₀ R) ∧
      ∀ᶠ R : ℝ in atTop, v/2 * R^3 ≤ μ.real (ball o R) ∧ μ.real (ball o R) ≤ 2*v*R^3 := by
  obtain ⟨v,hv,hvol⟩ := H.positive G hr h
  obtain ⟨u,_,hu,hl⟩ := h.limit
  obtain rfl := tendsto_nhds_unique hvol hu
  exact ⟨h.ratio_antitone,v,hv,hvol,hl,EndNormals.cubic_estimates hv hvol⟩

end Geometry
end Cut

end StationaryEnds.RiemannianAppendix
