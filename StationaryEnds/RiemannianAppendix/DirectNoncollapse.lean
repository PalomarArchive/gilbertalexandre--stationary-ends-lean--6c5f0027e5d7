module

public import StationaryEnds.RiemannianAppendix.SmallCurvature

/-!
# Volume-ratio positivity from period detection and survival

The topology used on a bounded branch depends on the incoming
diameter. Long faces are handled by the intrinsic period argument,
so bounded-side detection is needed only on short faces. The
curvature gap is applied before assigning a genus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

open Truncation

/-- The noncollapse argument uses one choice of angular coordinates on each
boundary. Coordinates may be selected after the metric on the piece is known. -/
def SelectedSurvival (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → ∀ Q : Controls g Φ D L, ∀ hw : 0 < w, w ≤ 1 →
    ∀ N : ℕ, ∀ᶠ K : ℝ in atTop, ∀ H : Uniform N D w L K, ∀ c₀ : ℝ, 0 < c₀ →
      ∃ c ∈ Ioc (0:ℝ) c₀, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        ∀ J : Truncation A h hw G, ∀ U : AnnularNet o (decade n J.k) (thickness w L) N,
        ∀ W : SheetAtlas (J.Point Q) K, (A.measured h hw G).AllTori J.k J.P →
          ∃ Y : ∀ i, J.Orient i,
          (J.block Q U H Y W).G.mass < ε → Nonempty (Carried (J.block Q U H Y W).G c)
theorem ShortSurvival.selected {h : Physical μ Φ g} (hp : ShortSurvival C h o r₀ σ)
    (hc : ZeroTori C Φ μ o) : SelectedSurvival C h o r₀ σ := by
  intro a D L w ha Q hw hw' N
  filter_upwards [hp a D L w ha Q hw hw' N] with K HK H c₀ hc₀
  obtain ⟨c,hc',ε,hε,h₁⟩ := HK H c₀ hc₀
  refine ⟨c,hc',ε,hε,?_⟩
  filter_upwards [h₁] with n hn A G J U W ht
  obtain ⟨Y⟩ := J.angles hc ht
  exact ⟨Y,hn A G J U Y W⟩

variable [NoncompactSpace X]

theorem far_threshold_of_selected {B : CurvatureTower C} (hd : B.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (hn : DetectionTheory C h o r₀ σ)
    (hp : SelectedSurvival C h o r₀ σ) (ha' : 0 < a) (hD : 0 < D) (hL : 0 < L)
    (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ areaFactor D w L * (4*π / secBound D w L) ∧
      ∀ᶠ n : ℕ in atTop, ∀ _A : MetricSequence C Φ o σ n a D w L,
        ¬ Cuts.Small μ o n η := by
  let Q : Controls g Φ D L := ⟨hD,hL,ha⟩
  obtain ⟨N,hN⟩ := uniform_sheets hd h hr G hw Q a σ
  obtain ⟨K,⟨H,hs⟩,hk⟩ := (hN.and (hp a D L w ha' Q hw hw' N)).exists
  obtain ⟨c₀,hc₀,h₀⟩ := hn a D L w ha' hD hL hw hw'
  obtain ⟨c,hc',ε,hε,h₁⟩ := hk H c₀ hc₀
  let cost := K + (K + K * 100) / areaFactor D w L
  let η := min (areaFactor D w L * (4*π / secBound D w L)) (ε / cost)
  have hK := H.pos
  have harea := areaFactor_pos hw hL D
  have hsec := secBound_pos hL D w
  have hcost : 0 < cost := by unfold cost; positivity
  refine ⟨η,by unfold η; positivity,min_le_left _ _,?_⟩
  filter_upwards [hs,h₀,h₁] with n hn₁ hn₂ hn₃ A hsmall
  let F := A.toCuts h hw
  let d := fun k => (A.T k).distance g Φ
  let E := F.exhaustion Φ G hw
  have ht : ∀ k P, (A.measured h hw G).torus k P :=
    F.tori Φ G hw d hD hL hsmall (min_le_left _ _)
  have hpiece (k : ℕ) (P : Side (E.K k)) :
      ∃ B : Block (E.piece k P) K, (A.measured h hw G).Scaled μ n (k := k) (P := P) B ∧
        Nonempty (Carried B.G c) ∧ (P ≠ E.main k →
          (B.face (Block.entry (E := E) (k := k) (P := P) B)).SmallDetection
            ((Block.entry_eq (E := E) (k := k) (P := P) B).subset.trans frontier_subset_closure) c) := by
    let J : Truncation A h hw G := ⟨k,P⟩
    obtain ⟨U,⟨W⟩⟩ := hn₁ A J
    obtain ⟨Y,hY⟩ := hn₃ A G J U W ⟨ht _ _,fun _ => ht _ _⟩
    have hb := J.scaled Q U H Y W
    refine ⟨J.block Q U H Y W,hb,hY ?_,fun hP =>
      J.incoming_detection Q U H Y W (hn₂ A G J hP (Y none) c hc')⟩
    have hl : η ≤ ε / cost := min_le_right _ _
    exact (F.mass_small Φ G hw d hD hL hsmall hK hb).trans_le ((le_div_iff₀' hcost).mp hl)
  choose b hb using hpiece
  let U : E.Pieces K := ⟨b,d,fun k P => (hb k P).1.metric⟩
  exact U.obstruction_of_small (c := c) (fun k P => Classical.choice (hb k P).2.1)
    (fun k P => (hb k P).2.2)


theorem positive_of_selected {B : CurvatureTower C} (hd : B.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (HG : EndNormals μ o r₀) (ha' : 0 < a) (hD : 0 < D) (hu : UniformAverages C Φ o σ a D)
    {M : ℝ} (hM : 0 < M) (hκ : C.SectionBound Φ o r₀ M)
    (hb : CurvatureGap C Φ μ o) (hn : DetectionTheory C h o r₀ σ)
    (hp : SelectedSurvival C h o r₀ σ) :
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) := by
  by_contra hneg
  obtain ⟨v,hv,hvcut⟩ := Smoothing.regular_cuts G hr ha' hD
  let w := min v 1
  have hw : 0 < w := lt_min hv zero_lt_one
  have hcut : ∀ᶠ R : ℝ in atTop, ∀ A : Smoothing o R a D,
      ∃ T : RegularCut o R a D w, T.toSmoothing = A := by
    filter_upwards [hvcut] with R h A
    obtain ⟨T,rfl⟩ := h A
    have hh : w ≤ v := min_le_left _ _
    exact ⟨⟨T.toSmoothing,T.t,T.level,fun x hx => hh.trans (T.band x (by linarith))⟩,rfl⟩
  have hw' : w ≤ 1 := min_le_right _ _
  let L := tensorBound a D M
  have hL : 0 < L := tensorBound_pos _ _ hM
  obtain ⟨η,hη,hbound,hT⟩ := far_threshold_of_selected hd h ha hr G hn hp ha' hD hL hw hw'
  have ht := HG.collapse_of_not_positive hneg (by norm_num : (0:ℝ) < 20)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hη))

  obtain ⟨n,⟨⟨⟨hn',hW⟩,hcut'⟩,hr'⟩,hn₀'⟩ :=
    ((((hT.and (far_decade hu)).and (far_decade hcut)).and
      (far_decade (eventually_gt_atTop r₀))).and (eventually_ge_atTop n₀)).exists
  have hs : Cuts.Small μ o n η := fun k => hn₀ (k+n) (hn₀'.trans (Nat.le_add_left n k))
  choose W hactual hnormal using fun k => hW k (decade_pos _ _)
  choose T hT using fun k => hcut' k (W k)
  have he (k) : (T k).toAverage = σ _ (decade_pos _ _) :=
    (congrArg Smoothing.toAverage (hT k)).trans (hactual k)
  have hg (k) : NormalAverage C Φ (T k).toSmoothing := by rw [hT]; exact hnormal k
  let F (k) := Classical.choice
    ((hg k).toSmoothAverage.flow (decade_pos _ _) hw hw' hD)
  let A (k) (P : Side (T k).core) :=
    Classical.choice ((F k).atlas (decade_pos _ _) hw P)
  have hbounds (k) : (T k).Bounds C Φ L :=
    (hg k).bounds (decade_pos _ _) hw' ha' (hr' k) hM hκ
  refine hn' ⟨T,he,hg,hbounds,F,A,?_⟩ hs
  intro k P
  let Y : MetricFace C Φ μ P := ⟨F k,h,decade_pos _ _,hw⟩
  exact Y.gauss_bonnet (A k P) (hbounds k) hD hL hb
    ((Cuts.small_volume hs k).trans_le hbound)

theorem far_threshold {B : CurvatureTower C} (hd : B.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (hc : ZeroTori C Φ μ o) (hn : DetectionTheory C h o r₀ σ)
    (hp : ShortSurvival C h o r₀ σ) (ha' : 0 < a) (hD : 0 < D) (hL : 0 < L)
    (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ areaFactor D w L * (4*π / secBound D w L) ∧
      ∀ᶠ n : ℕ in atTop, ∀ _A : MetricSequence C Φ o σ n a D w L,
        ¬ Cuts.Small μ o n η :=
  far_threshold_of_selected hd h ha hr G hn (hp.selected hc) ha' hD hL hw hw'

theorem positive_of_survival {B : CurvatureTower C} (hd : B.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (HG : EndNormals μ o r₀) (ha' : 0 < a) (hD : 0 < D) (hu : UniformAverages C Φ o σ a D)
    {M : ℝ} (hM : 0 < M) (hκ : C.SectionBound Φ o r₀ M)
    (hb : CurvatureGap C Φ μ o) (hc : ZeroTori C Φ μ o) (hn : DetectionTheory C h o r₀ σ)
    (hp : ShortSurvival C h o r₀ σ) :
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) :=
  positive_of_selected hd h ha hr G HG ha' hD hu hM hκ hb hn (hp.selected hc)

end Cut

end StationaryEnds.RiemannianAppendix
