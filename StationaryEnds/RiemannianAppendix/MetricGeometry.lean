module

public import StationaryEnds.RiemannianAppendix.SurfaceDistance
public import StationaryEnds.RiemannianAppendix.CubicGrowth

/-!
# Construction of the metric cut system

A family of normalized radial kernels at the physical scales fixes
the smoothed distances. We derive the metric collars at arbitrary
regular levels of those same distances. The local analytic input
for a compact piece then uses the induced face measures and the
intrinsic distances on those embedded surfaces.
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
variable {a D w L r₀ : ℝ} {n : ℕ}

abbrev Averages (X : Type*) [MetricSpace X] [MeasurableSpace X] :=
  ∀ R : ℝ, 0 < R → Average X R

/-- Uniform bounds on the normal lifts of the fixed averages. -/
def UniformAverages (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X) (σ : Averages X)
    (a D : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∃ W : Smoothing o R a D,
    W.toAverage = σ R hR ∧ NormalAverage C Φ W


namespace Kernel

variable {c δ : ℝ}

def averages (K : Kernel δ) (P : Endpoint C) (h : Physical μ Φ g)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) : Averages X :=
  fun _ hR => K.average P h hR hδ hd

theorem uniform (K : Kernel δ) (P : Endpoint C) (h : Physical μ Φ g)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (ha : 0 < a) (ha' : a ≤ 1)
    (hc : 0 < c) (hD : 1 ≤ D)
    (A : ∀ x, C.Exponential Φ x) (hr : ∀ x, (A x).Reaches)
    (hl : ∀ᶠ R : ℝ in atTop, ∀ x, R ≤ dist x o → dist x o < 2*R →
      ∃ L : Transition P R δ (chart (A x) a R), L.Control liftOrder c D) :
    ∃ M, 0 < M ∧ UniformAverages C Φ o (K.averages P h hδ hd) a M := by
  obtain ⟨M,hM,hW⟩ := K.uniform_smoothing h P hδ hd ha ha' hc hD le_rfl
  refine ⟨M,hM,?_⟩
  filter_upwards [hl] with R hh hR
  obtain ⟨W,he,hg,hφ,_⟩ := hW o R hR A hr hh
  exact ⟨W,he,⟨hg,fun x _ _ => ⟨A x,congrFun hφ x⟩⟩⟩

end Kernel
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Gauss--Bonnet only for the compact embedded components of the
regular levels of the specified smoothings on the far end. -/
def ClosedLevels (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X) (σ : Averages X) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∀ a D w : ℝ, 0 < a → 0 < D → 0 < w → w ≤ 1 →
    ∀ T : RegularCut o R a D w, T.toAverage = σ R hR → NormalAverage C Φ T.toSmoothing →
      ∀ P : Side T.core, ∀ A : FaceAtlas Φ P, A.GaussBonnet C

/-- One family of level choices and the geometry constructed on it. -/
structure MetricSequence (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X)
    (σ : Averages X) (n : ℕ) (a D w L : ℝ) where
  T : ∀ k, RegularCut o (decade n k) a D w
  actual : ∀ k, (T k).toAverage = σ _ (decade_pos _ _)
  normal : ∀ k, NormalAverage C Φ (T k).toSmoothing
  bounds : ∀ k, (T k).Bounds C Φ L
  F : ∀ k, GradientFlow C Φ (T k)
  A : ∀ k, ∀ P : Side (T k).core, FaceAtlas Φ P
  closed : ∀ k P, (A k P).GaussBonnet C

namespace MetricSequence

variable {σ : Averages X}
variable (A : MetricSequence C Φ o σ n a D w L) (h : Physical μ Φ g) (hw : 0 < w)

def toCuts : Cuts μ o n a D w L where
  C := A.T
  B k := (A.F k).collars (decade_pos _ _) hw h (A.bounds k) (A.A k) (A.closed k)

def measured (G : ExteriorNormals μ o r₀) :
    ((A.toCuts h hw).exhaustion Φ G hw).Faces :=
  (A.toCuts h hw).faces Φ G hw fun k => (A.T k).distance g Φ

theorem measured_area (G : ExteriorNormals μ o r₀) (k : ℕ) (P : Side (A.T k).core) (U : Set X) :
    (A.measured h hw G).area k P U =
      ((A.A k P).area g).real {x | Φ x.val ∈ U} := rfl

theorem measured_distance (G : ExteriorNormals μ o r₀) (k : ℕ) {P : Side (A.T k).core}
    {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ frontier P.U) :
    (A.measured h hw G).distance k x y =
      sInf {l | FaceRoute g Φ (frontier P.U) x y l} / decade n k :=
  (A.F k).distance_eq (decade_pos _ _) hw hx hy

end MetricSequence

/-- The compact-region input is tested on individual regions between
regular cuts with the induced metrics and areas. Neither a global
exhaustion nor its existence is part of this hypothesis. -/
def CompactTheory (C : MetricConnection g) (h : Physical μ Φ g) (o : X) (r₀ : ℝ)
    (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → 0 < D → 0 < L → ∀ hw : 0 < w, w ≤ 1 →
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
    ∃ (N r : ℕ) (M : ℝ), 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        (A.measured h hw G).LocalModels μ o n K H δ₀ M N r

theorem far_decade {p : ℝ → Prop} (h : ∀ᶠ R in atTop, p R) :
    ∀ᶠ n in atTop, ∀ k, p (decade n k) := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).eventually h)
  filter_upwards [eventually_ge_atTop n₀] with n hn k
  exact hn₀ (k+n) (hn.trans (Nat.le_add_left n k))

variable {σ : Averages X}

def metric_geometry (h : Physical μ Φ g) (ha : 0 < a) (hD : 0 < D)
    (hu : UniformAverages C Φ o σ a D) {M : ℝ} (hM : 0 < M) (hκ : C.SectionBound Φ o r₀ M)
    (hb : ClosedLevels C Φ o σ) (ht : CompactTheory C h o r₀ σ) :
    Geometry μ Φ o r₀ where
  a := a
  D := D
  radius := ha
  bound := hD
  local_models := by
    intro w hw hw'
    let L := tensorBound a D M
    have hL : 0 < L := tensorBound_pos _ _ hM
    obtain ⟨K,H,hK,hH,hlocal⟩ := ht a D L w ha hD hL hw hw'
    refine ⟨L,K,H,hL,hK,hH,?_⟩
    intro δ₀ hδ
    obtain ⟨N,r,U,hU,hn⟩ := hlocal δ₀ hδ
    refine ⟨N,r,U,hU,?_⟩
    filter_upwards [hn,far_decade hu,far_decade hb,far_decade (eventually_gt_atTop r₀)]
      with n hn' hW hB hr
    choose W hactual hnormal using fun k => hW k (decade_pos _ _)
    refine ⟨W,?_⟩
    intro T hT
    have he (k) : (T k).toAverage = σ _ (decade_pos _ _) :=
      (congrArg Smoothing.toAverage (hT k)).trans (hactual k)
    have hg (k) : NormalAverage C Φ (T k).toSmoothing := by rw [hT]; exact hnormal k
    let F (k) := Classical.choice
      ((hg k).toSmoothAverage.flow (decade_pos _ _) hw hw' hD)
    let A (k) (P : Side (T k).core) :=
      Classical.choice ((F k).atlas (decade_pos _ _) hw P)
    let Q : MetricSequence C Φ o σ n a D w L :=
      ⟨T,he,hg,fun k => (hg k).bounds (decade_pos _ _) hw' ha (hr k) hM hκ,F,A,
        fun k P => hB k (decade_pos _ _) a D w ha hD hw hw' (T k) (he k) (hg k) P (A k P)⟩
    exact ⟨(Q.toCuts h hw).B,fun k => (T k).distance g Φ,fun G => hn' Q G⟩

end Cut

end StationaryEnds.RiemannianAppendix
