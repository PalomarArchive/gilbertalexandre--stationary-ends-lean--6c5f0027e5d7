module

public import StationaryEnds.Completion.ComparisonCoordinates

/-!
# Local regularity of distance-preserving bijections

All function-space regularity of the maps follows from their action on
intrinsic distances. Pullback of the metric follows by differentiating
the two-point action once in each variable.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 7

variable {g k : Point → Form} {V W : Pair → VProfile}
    {x y : Point} {U T : Set Point} {F G : Point → Point}

theorem distance_continuous (a : Model g U x V) (b : Model k T (F x) W)
    (h : ∀ᶠ y in 𝓝 x, distance g U x y = distance k T (F x) (F y)) :
    ContinuousAt F x := by
  apply tendsto_def.mpr
  intro P hP
  obtain ⟨ε,hε,he⟩ := near_point b.regular b.continuous (show ∀ᶠ v in 𝓝 (F x), v ∈ P from hP)
  filter_upwards [h,a.small hε] with y hy hs
  exact he _ (hy ▸ hs)

def Preserves (g : Point → Form) (U : Set Point) (k : Point → Form) (T : Set Point)
    (F : Point → Point) (x : Point) : Prop :=
  ∀ᶠ p in 𝓝 (x,x), distance g U p.1 p.2 = distance k T (F p.1) (F p.2)

theorem Preserves.cont (h : Preserves g U k T F x)
    (a : Model g U x V) (b : Model k T (F x) W) : ContinuousAt F x :=
  distance_continuous a b ((continuous_const.prodMk continuous_id).continuousAt.eventually h)

theorem action_congr {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : ENNReal.ofReal √v = ENNReal.ofReal √w) : v = w := by
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hh
  rw [← Real.sq_sqrt hv,hh,Real.sq_sqrt hw]

theorem Preserves.actions (h : Preserves g U k T F x)
    (a : Model g U x V) (b : Model k T (F x) W) :
    ∀ᶠ p in 𝓝 (x,x), action g V p = action k W (F p.1,F p.2) := by
  have hc := h.cont a b
  have ht : Tendsto (fun p : Pair => (F p.1,F p.2)) (𝓝 (x,x)) (𝓝 (F x,F x)) := by
    rw [nhds_prod_eq]
    exact (hc.tendsto.comp tendsto_fst).prodMk_nhds (hc.tendsto.comp tendsto_snd)
  filter_upwards [h,a.geodesics,a.represents,ht.eventually b.geodesics,
    ht.eventually b.represents] with p hp ha he hb he'
  exact action_congr ha.nonneg hb.nonneg (he.symm.trans (hp.trans he'))

theorem through_probes {D : Point → Point} (hc : ContinuousAt F x)
    (hs : ContDiffAt ℝ 2 D (F x)) (hi : Function.Injective (fderiv ℝ D (F x)))
    (hd : ContDiffAt ℝ 2 (D ∘ F) x) :
    ContDiffAt ℝ 2 F x := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ D (F x)).toLinearMap hi).toContinuousLinearEquiv
  have hv : HasFDerivAt D (L : Point →L[ℝ] Point) (F x) :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hu := hs.hasStrictFDerivAt hv (by norm_num)
  let e := hu.toOpenPartialHomeomorph D
  have hm : F x ∈ e.source := hu.mem_toOpenPartialHomeomorph_source
  have he : e.symm ∘ D =ᶠ[𝓝 (F x)] id := by
    filter_upwards [e.open_source.mem_nhds hm] with y hy using e.left_inv hy
  have hI := regular_left_inverse (by norm_num) hs hi he
  apply (hI.comp x hd).congr_of_eventuallyEq
  filter_upwards [hc.eventually he] with y hy using hy.symm

theorem Preserves.c2 (h : Preserves g U k T F x)
    (a : Model g U x V) (b : Model k T (F x) W)
    (hG : Tendsto G (𝓝 (F x)) (𝓝 x)) (hr : F ∘ G =ᶠ[𝓝 (F x)] id) :
    ContDiffAt ℝ 2 F x := by
  have ha := h.actions a b
  have hy : ∀ᶠ z in 𝓝 x, (∀ᶠ p in 𝓝 (x,z), Segment g V p) ∧
      (∀ᶠ y in 𝓝 x, action g V (y,z) = action k W (F y,F z)) := by
    have ht : Tendsto (fun z => (x,z)) (𝓝 x) (𝓝 (x,x)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [ht.eventually a.geodesics.eventually_nhds,
      ht.eventually ha.eventually_nhds] with z hz hh
    exact ⟨hz,(continuous_id.prodMk continuous_const).continuousAt.eventually hh⟩
  obtain ⟨d,hd,hs,hi⟩ := b.coordinates (hr.and (hG.eventually hy))
  refine through_probes (h.cont a b) hs hi ?_
  have he : probes k W d ∘ F =ᶠ[𝓝 x] probes g V (G ∘ d) := by
    have eq (i : Fin 3) : F (G (d i)) = d i := (hd i).1
    filter_upwards [eventually_all.mpr (fun i => (hd i).2.2)] with z hz
    funext i
    simpa only [probes,Function.comp_apply,eq i] using (hz i).symm
  exact (probes_c2 (b:=G ∘ d) (fun i => (hd i).2.1)).congr_of_eventuallyEq he

theorem Preserves.velocity (h : Preserves g U k T F x)
    (a : Model g U x V) (b : Model k T (F x) W) (hf : DifferentiableAt ℝ F x)
    (v : Point) :
    ∀ᶠ y in 𝓝 x, g x (initialLog V x y) v =
      k (F x) (initialLog W (F x) (F y)) (fderiv ℝ F x v) := by
  have hd : Tendsto (fun y => (x,y)) (𝓝 x) (𝓝 (x,x)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have ht : Tendsto (fun y => (F x,F y)) (𝓝 x) (𝓝 (F x,F x)) :=
    tendsto_const_nhds.prodMk_nhds hf.continuousAt.tendsto
  filter_upwards [hd.eventually a.geodesics.eventually_nhds,
    hd.eventually (h.actions a b).eventually_nhds,
    ht.eventually b.geodesics.eventually_nhds] with y hy he hy'
  have ha : (fun z => action g V (z,y)) =ᶠ[𝓝 x]
      fun z => action k W (F z,F y) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually he
  have h₁ := first_action (x:=x) (y:=y) hy
  have h₂ := (first_action (x:=F x) (y:=F y) hy').comp x hf.hasFDerivAt
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq ha)
  exact mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by norm_num) (DFunLike.congr_fun h₃ v)

theorem Preserves.metric (h : Preserves g U k T F x)
    (a : Model g U x V) (b : Model k T (F x) W) (hf : DifferentiableAt ℝ F x)
    (v w : Point) :
    g x v w = k (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have h₁ := (g x v).hasFDerivAt.comp x a.log_deriv
  have h₂ := (k (F x) (fderiv ℝ F x v)).hasFDerivAt.comp x
    (b.log_deriv.comp x hf.hasFDerivAt)
  have he : (g x v) ∘ initialLog V x =ᶠ[𝓝 x]
      (k (F x) (fderiv ℝ F x v)) ∘ (initialLog W (F x) ∘ F) := by
    filter_upwards [h.velocity a b hf v] with y hy
    simp only [Function.comp_apply]
    rw [a.regular.self_of_nhds.symm,b.regular.self_of_nhds.symm,hy]
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) w

theorem point_isometry (a : Model g U x V) (b : Model k T (F x) W)
    (h : Preserves g U k T F x) (h' : Preserves k T g U G (F x))
    (hl : G (F x) = x) (hr : F ∘ G =ᶠ[𝓝 (F x)] id) :
    ContDiffAt ℝ 2 F x ∧
      ∀ v w, g x v w = k (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have hg := h'.cont b (show Model g U (G (F x)) V by rwa [hl])
  have hf := h.c2 a b (G:=G) (by simpa only [hl] using hg.tendsto) hr
  exact ⟨hf,h.metric a b (hf.differentiableAt (by norm_num))⟩

end StationaryEnds.Comparison.LocalDistance
