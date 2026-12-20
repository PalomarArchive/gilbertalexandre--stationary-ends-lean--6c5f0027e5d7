module

public import StationaryEnds.Completeness.AtlasSubcritical
public import StationaryEnds.Completeness.MatrixCompleteness

/-!
# The escaping geodesic of Lemma 15

On a manifold with compact core, incompleteness yields one escaping,
locally unit-speed geodesic. Its remaining arclength parameter gives
the precise logarithmic budget simultaneously on every subinterval.
The same path has finite conformal length for every subcritical exponent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology
open scoped ContDiff


open Real Metric RiemannianAppendix Completion Blowdown
open scoped ENNReal

variable {I X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
  {A : Atlas I X} {G : Riemannian A} {D : Core A} {L : X → ℝ}
  {b t : ℝ} {γ : ℝ → Point G D}

/-- In every chart, the curve agrees near the parameter with a solution of
the unit-speed geodesic equations for a smooth extension of the chart metric. -/
def UnitGeodesicAt (G : Riemannian A) (c : ℝ → X) (t : ℝ) : Prop :=
  c t ∉ A.boundary ∧ ∀ i, c t ∈ (A.patch i).target →
    ∃ (g : E3 → Bil3) (C : MetricConnection g) (q u : ℝ → E3),
      g =ᶠ[𝓝 ((A.patch i).symm (c t))] G.form i ∧ Line C q u ∧
      ∀ᶠ s in 𝓝 t, q s ∈ (A.patch i).source ∧ A.patch i (q s) = c s

lemma UnitArc.unitGeodesicAt (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base G D) : UnitGeodesicAt G (fun r => (γ r).val) t := by
  refine ⟨D.outside ((outside_iff _).mpr hn),?_⟩
  intro i hi
  obtain ⟨g,C,hc,he⟩ := G.model ((A.patch i).map_target hi)
  have hs := half_lt_self ht.1
  have hh := h.mono (show Icc (t/2) b ⊆ Ioc 0 b from fun _ hu =>
    ⟨(half_pos ht.1).trans_le hu.1,hu.2⟩)
  obtain ⟨q,u,hq,heq⟩ := hh.local_line (hs.trans ht.2) ⟨hs.le,ht.2.le⟩ hn hi C hc he
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs ht.2)] at heq
  exact ⟨g,C,q,u,he,hq,heq⟩

omit [T2Space X] [PreconnectedSpace X] in
theorem UnitGeodesicAt.chart {c : ℝ → X} (h : UnitGeodesicAt G c t)
    {i : I} (hi : c t ∈ (A.patch i).target) :
    let q := (A.patch i).symm ∘ c
    ContDiffAt ℝ ∞ q t ∧ G.form i (q t) (deriv q t) (deriv q t) = 1 ∧
      ∀ w, HasDerivAt (fun s => G.form i (q s) (deriv q s) w)
        (fderiv ℝ (G.form i) (q t) w (deriv q t) (deriv q t) / 2) t := by
  intro p
  obtain ⟨g,C,q,u,hg,hl,he⟩ := h.2 i hi
  have hp : p =ᶠ[𝓝 t] q := by
    filter_upwards [he] with s hs
    rw [show p s = (A.patch i).symm (c s) from rfl,← hs.2,(A.patch i).left_inv hs.1]
  have hu : deriv p =ᶠ[𝓝 t] u :=
    hp.deriv.trans (Eventually.of_forall fun s => (hl.tangent s).deriv)
  change g =ᶠ[𝓝 (p t)] G.form i at hg
  rw [hp.self_of_nhds] at hg
  refine ⟨hl.smooth.contDiffAt.congr_of_eventuallyEq hp,?_,?_⟩
  · rw [hp.self_of_nhds,hu.self_of_nhds,← hg.self_of_nhds,hl.unit]
  intro w
  rw [hp.self_of_nhds,hu.self_of_nhds,← hg.fderiv_eq]
  apply (Spacetime.rest_euler C (hl.tangent t) (hl.motion t) w).congr_of_eventuallyEq
  filter_upwards [hp,hu,hl.smooth.continuous.continuousAt.eventually hg] with s hs ht hs'
  rw [hs,ht,hs']

/-- A single escaping geodesic witnesses incompleteness for the entire
subcritical family of conformal metrics. -/
theorem RicciTail.index_escape [LocallyCompactSpace X] (h : RicciTail G D L)
    (hi : ¬ Complete G) :
    ∃ (b : ℝ) (c : ℝ → X), 0 < b ∧ Tendsto c (𝓝[>] 0) (cocompact X) ∧
      (∀ t ∈ Ioo 0 b, UnitGeodesicAt G c t) ∧
      (∀ a d : ℝ, 0 < a → a ≤ d → d ≤ b/2 → |L (c d) - L (c a)| ≤ log (d/a)/2 + 3) ∧
      ∀ p : ℝ, |p| < 2 → curveLength (scale G h.smooth p) c (b/2) < ⊤ := by
  obtain ⟨b,γ,hb,hγ,ho,ht⟩ := incomplete_arc (intermediate G D) (base G D)
    (mt (complete_iff_proper G D).mpr hi)
  refine ⟨b,fun r => (γ r).val,hb,val_cocompact.comp ht,
    fun t ht => hγ.unitGeodesicAt ht (ho t ⟨ht.1,ht.2.le⟩),?_,fun _ hp => h.short hp hb hγ ho⟩
  intro a d ha had hd
  have hs : Icc (a/2) (2*d) ⊆ Ioc 0 b := fun _ hx =>
    ⟨(half_pos ha).trans_le hx.1,hx.2.trans (by linarith)⟩
  exact h.log_bound ha had (hγ.mono hs) (fun _ ht => ho _ (hs ht))

theorem ProductMetric.logpath [LocallyCompactSpace X] [Nonempty X] (S : ProductMetric G)
    (hn : ¬ NoFiniteEscape G S.norm 0) :
    ∃ (b : ℝ) (c : ℝ → X), 0 < b ∧ Tendsto c (𝓝[>] 0) (cocompact X) ∧
      (∀ t ∈ Ioo 0 b, c t ∉ A.boundary ∧ ∀ i, c t ∈ (A.patch i).target →
        let q := (A.patch i).symm ∘ c
        ContDiffAt ℝ ∞ q t ∧ G.form i (q t) (deriv q t) (deriv q t) = 1 ∧
          ∀ w, HasDerivAt (fun s => G.form i (q s) (deriv q s) w)
            (fderiv ℝ (G.form i) (q t) w (deriv q t) (deriv q t) / 2) t) ∧
      ∀ a d : ℝ, 0 < a → a ≤ d → d ≤ b/2 →
        |Real.log (S.norm (c d))/2 - Real.log (S.norm (c a))/2| ≤ Real.log (d/a)/2 + 3 := by
  obtain ⟨D,_⟩ := Core.enlarge A isCompact_empty
  rw [no_escape_power_iff S,no_unit_escape_iff _ D,
    S.conformal_iff D (show |(0:ℝ)| < 2 by norm_num)] at hn
  obtain ⟨b,c,hb,ht,hc,hl,-⟩ := (S.vacuumTail D).control.index_escape hn
  exact ⟨b,c,hb,ht,fun t h => ⟨(hc t h).1,fun _ hi => (hc t h).chart hi⟩,hl⟩

end StationaryEnds.Completeness.Full
