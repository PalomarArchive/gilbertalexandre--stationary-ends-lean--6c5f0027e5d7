module

public import StationaryEnds.Completion.KelvinOrbit

/-! # The smooth Kelvin chart and its inverse at infinity

Both maps are defined on open sets containing full tails. The forward map
takes a punctured neighborhood onto the physical end. Its inverse sends
infinity to the missing point. Smoothness after analytic extension follows
from the second derivative equation for an isometry.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

theorem invert_nonzero {x : E3} (hx : x ≠ 0) : invert x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invert]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx)

theorem invert_involutive (x : E3) : invert (invert x) = x := by
  by_cases hx : x = 0
  · simp [hx,invert]
  rw [invert, norm_invert, inv_pow, inv_inv, invert]
  exact smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)) x

theorem invert_punctured : Tendsto invert infinity (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_invert]
    exact tendsto_inv_atTop_zero.comp (show Tendsto (fun y : E3 => ‖y‖) infinity atTop from
      tendsto_comap)
  · filter_upwards [ADM.eventually_gt 0] with y hy
    exact invert_nonzero (norm_pos_iff.mp hy)

variable {w Y : E3 → E3} {k : WithTop ℕ∞}

/-- On a small displacement chart, a physical point escaping to infinity
has a preimage escaping to infinity, uniformly in all directions. -/
theorem displaced_inverse_tendsto
    (d : ExteriorDiffeo 6 (displaced w))
    (h : Estimate cartesian 6 (-(1/2)) w) :
    Tendsto d.chart.symm infinity infinity := by
  rw [infinity, tendsto_comap_iff, Filter.tendsto_atTop]
  intro b
  have h₀ := h.tendsToZero (by norm_num)
  have h₁ := h.derivative.tendsToZero (by norm_num)
  obtain ⟨R,hR,he⟩ := ADM.eventually_iff.mp
    (h.smooth.and ((h₀.eventually (ball_mem_nhds _ zero_lt_one)).and
      (h₁.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)))))
  let r := max R (max b (d.radius + 2))
  have hr : R ≤ r := le_max_left _ _
  have hs : SmallDisplacement w 6 r := by
    refine ⟨lt_of_lt_of_le hR hr, by norm_num, fun x hx => (he x (hr.trans_lt hx)).1, ?_,?_⟩
    · intro x hx
      exact le_of_lt (by simpa [mem_ball] using (he x (hr.trans_lt hx)).2.1)
    · intro x hx
      exact le_of_lt (by simpa [mem_ball] using (he x (hr.trans_lt hx)).2.2)
  filter_upwards [ADM.eventually_gt (r+1)] with y hy
  obtain ⟨x,hx,hxy,_⟩ := hs.unique_preimage hy
  have hx' := d.cofinal x (lt_of_le_of_lt ((le_max_right b _).trans (le_max_right R _)) hx)
  have hin := d.chart.left_inv hx'
  rw [d.chart_eq,hxy] at hin
  change b ≤ ‖d.chart.symm y‖
  rw [hin]
  exact ((le_max_left _ _).trans (le_max_right R _)).trans hx.le

private theorem map_eq_of_partial_inverse {X Y : Type*} {f : X → Y} {g : Y → X}
    {l : Filter X} {m : Filter Y} (hf : Tendsto f l m) (hg : Tendsto g m l)
    (he : f ∘ g =ᶠ[m] id) : Filter.map f l = m := by
  apply le_antisymm hf
  calc
    m = Filter.map f (Filter.map g m) := by rw [Filter.map_map,Filter.map_congr he,Filter.map_id]
    _ ≤ Filter.map f l := Filter.map_mono hg

theorem invert_map : Filter.map invert (𝓝[≠] (0:E3)) = infinity :=
  map_eq_of_partial_inverse invert_tendsto invert_punctured
    (Eventually.of_forall invert_involutive)

theorem Straightens.map_invert {Γ : E3 → Acceleration} (h : Straightens 6 Γ w) :
    Filter.map (displaced w ∘ invert) (𝓝[≠] (0:E3)) = infinity := by
  obtain ⟨d⟩ := h.diffeo
  rw [← Filter.map_map,invert_map]
  apply map_eq_of_partial_inverse h.sends (displaced_inverse_tendsto d h.decay)
  filter_upwards [ADM.eventually_gt (d.radius+1)] with y hy
  have he := d.chart.right_inv (show y ∈ d.chart.target by rw [d.target]; exact hy)
  rw [d.chart_eq] at he
  exact he

/-- An actual differentiable chart onto an open subset containing a full
exterior. The two maps identify the entire end filters. -/
structure KelvinDiffeo (k : WithTop ℕ∞) (F : E3 → E3) where
  radius : ℝ
  positive : 0 < radius
  chart : OpenPartialHomeomorph E3 E3
  chart_eq : (chart : E3 → E3) = F
  source : chart.source = punct radius
  target : ∀ᶠ y in infinity, y ∈ chart.target
  smooth : ∀ x ∈ chart.source, ContDiffAt ℝ k F x
  smooth_inverse : ∀ y ∈ chart.target, ContDiffAt ℝ k chart.symm y
  forward : Filter.map F (𝓝[≠] 0) = infinity
  backward : Filter.map chart.symm infinity = 𝓝[≠] 0

theorem KelvinDiffeo.of_germs {F G : E3 → E3} (hk : k ≠ 0)
    (hf : Tendsto F (𝓝[≠] 0) infinity) (hg : Tendsto G infinity (𝓝[≠] 0))
    (hl : G ∘ F =ᶠ[𝓝[≠] 0] id) (hr : F ∘ G =ᶠ[infinity] id)
    (hs : ∀ᶠ x in 𝓝[≠] (0:E3), ContDiffAt ℝ k F x)
    (ht : ∀ᶠ y in infinity, DifferentiableAt ℝ G y) :
    Nonempty (KelvinDiffeo k F) := by
  have hgi : ∀ᶠ y in infinity, ContDiffAt ℝ k G y := by
    filter_upwards [hg.eventually hs, hg.eventually (punctured_local_eq hl),hr,ht] with y h he e hd
    have heq : F (G y) = y := e
    have hd' : DifferentiableAt ℝ G (F (G y)) := by rw [heq]; exact hd
    have hder : fderiv ℝ G (F (G y)) ∘L fderiv ℝ F (G y) = ContinuousLinearMap.id ℝ E3 := by
      rw [← fderiv_comp (G y) hd' (h.differentiableAt hk), he.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F (G y)) :=
      (show Function.LeftInverse (fderiv ℝ G (F (G y))) (fderiv ℝ F (G y)) from
        fun u => DFunLike.congr_fun hder u).injective
    have hs' := regular_left_inverse (g := G) h hk hinj he
    rw [heq] at hs'
    exact hs'
  obtain ⟨r,hr',he⟩ := Coupled.Punctured.punct_of_eventually
    (hl.and (hs.and (hf.eventually (hgi.and (ADM.eventually_local hr)))))
  let T := F '' (punct r)
  have hTG (y : E3) (hy : y ∈ T) : G y ∈ punct r ∧ F (G y) = y ∧
      ContDiffAt ℝ k G y ∧ ∀ᶠ z in 𝓝 y, F (G z) = z := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨heq,_,h₁,h₂⟩ := he x hx
    change G (F x) = x at heq
    rw [heq]
    exact ⟨hx,rfl,h₁,h₂⟩
  have ho : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨hy',_,hc,e⟩ := hTG y hy
    filter_upwards [hc.continuousAt.eventually ((isOpen_punct r).mem_nhds hy'),e] with z hz heq
    exact ⟨G z,hz,heq⟩
  let d : OpenPartialHomeomorph E3 E3 := {
    toFun := F
    invFun := G
    source := punct r
    target := T
    map_source' := fun x hx => ⟨x,hx,rfl⟩
    map_target' := fun y hy => (hTG y hy).1
    left_inv' := fun x hx => (he x hx).1
    right_inv' := fun y hy => (hTG y hy).2.1
    open_source := isOpen_punct r
    open_target := ho
    continuousOn_toFun := fun x hx => (he x hx).2.1.continuousAt.continuousWithinAt
    continuousOn_invFun := fun y hy => (hTG y hy).2.2.1.continuousAt.continuousWithinAt }
  refine ⟨r,hr',d,rfl,rfl,?_,fun x hx => (he x hx).2.1, fun y hy => (hTG y hy).2.2.1,
    map_eq_of_partial_inverse hf hg hr, map_eq_of_partial_inverse hg hf hl⟩
  filter_upwards [hg.eventually (Coupled.Punctured.eventually_punct hr'),hr] with y hy heq
  exact ⟨G y,hy,heq⟩

theorem KelvinDiffeo.inversion : Nonempty (KelvinDiffeo ∞ invert) := by
  apply KelvinDiffeo.of_germs (by simp) invert_tendsto invert_punctured
    (Eventually.of_forall invert_involutive) (Eventually.of_forall invert_involutive)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact invert_smooth hx
  · filter_upwards [ADM.eventually_gt 0] with y hy
    exact (invert_smooth (norm_pos_iff.mp hy)).differentiableAt (by simp)

theorem Straightens.kelvin_diffeo {Γ : E3 → Acceleration} (h : Straightens 6 Γ w)
    (hk : k ≠ 0)
    (hs : ∀ᶠ x in 𝓝[≠] (0:E3), ContDiffAt ℝ k (displaced w ∘ invert) x) :
    Nonempty (KelvinDiffeo k (displaced w ∘ invert)) := by
  obtain ⟨d⟩ := h.diffeo
  have ht := displaced_inverse_tendsto d h.decay
  refine KelvinDiffeo.of_germs hk (h.sends.comp invert_tendsto) (invert_punctured.comp ht)
    ?_ ?_ hs ?_
  · filter_upwards [invert_tendsto.eventually (ADM.eventually_gt (d.radius+2))] with x hx
    change invert (d.chart.symm (displaced w (invert x))) = x
    have he := d.chart.left_inv (d.cofinal _ hx)
    rw [d.chart_eq] at he
    rw [he,invert_involutive]
  · filter_upwards [ADM.eventually_gt (d.radius+1)] with y hy
    change displaced w (invert (invert (d.chart.symm y))) = y
    have he := d.chart.right_inv (show y ∈ d.chart.target by rw [d.target]; exact hy)
    rw [d.chart_eq] at he
    rw [invert_involutive,he]
  · filter_upwards [ADM.eventually_gt (d.radius+1),ht.eventually (ADM.eventually_gt 0)]
      with y hy hn
    exact ((invert_smooth (norm_pos_iff.mp hn)).differentiableAt (by simp)).comp y
      ((d.smooth_inverse y (by rw [d.target]; exact hy)).differentiableAt (by norm_num))

theorem Straightens.kelvin_c6 {Γ : E3 → Acceleration} (h : Straightens 6 Γ w) :
    Nonempty (KelvinDiffeo 6 (displaced w ∘ invert)) := by
  apply h.kelvin_diffeo (by norm_num)
  filter_upwards [invert_tendsto.eventually h.estimate_change.smooth,self_mem_nhdsWithin]
    with x he hx
  exact he.comp x ((invert_smooth hx).of_le (by simp))

namespace Coupled.Ernst

open Elliptic Punctured

variable {Q : MetricField} {U Z : Pair} {z : Coords} {R : ℝ}

theorem radialChange_upgrade (hb : KelvinBounds R (pulledG Q Y) U)
    (hz : coordMap z ∈ punct R)
    (hy : ContDiffAt ℝ 3 Y (invert (coordMap z)))
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pulledG Q Y x i j) (coordMap z))
    (hq : ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) (Y (invert (coordMap z))))
    (hp : ∀ᶠ x in 𝓝 (Y (invert (coordMap z))), (Q x).PosDef) :
    ContDiffAt ℝ ∞ (radialChange Y) z := by
  refine smooth_local_isometry ?_ ?_ ?_ ?_
    ((radialChange_smooth (coord_ne_zero hz) hy).of_le (by norm_num)) (pulledG_local hb hz hy)
  · intro i j
    change ContDiffAt ℝ ∞ (fun y => invSq y * pulledG Q Y (coordMap y) i j) z
    exact (analyticAt_invSq (coord_ne_zero hz)).contDiffAt.mul
      ((ha i j).contDiffAt.comp z coordMap.contDiff.contDiffAt)
  · intro i j
    rw [← radialChange_apply Y z] at hq
    exact (hq i j).comp _ coordMap.contDiff.contDiffAt
  · filter_upwards [coordMap.continuous.continuousAt.eventually ((isOpen_punct R).mem_nhds hz)]
      with y he
    exact (hb.positive _ he).smul (show 0 < invSq y by
      have h := sqR_pos (coord_ne_zero he)
      rw [invSq]; positivity)
  · rw [← radialChange_apply Y z] at hp
    exact coordMap.continuous.continuousAt.eventually hp

/-- Analyticity at the missing point upgrades both directions of the
outgoing chart to smoothness on an open punctured neighborhood. -/
theorem PhysicalEnd.smooth_chart (h : PhysicalEnd 7 Q Z)
    (hs : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (hw : Straightens 6 (exteriorConnection (physicalForm Q)) w)
    (hb : KelvinBounds R (pulledG Q (displaced w)) U)
    (ha : ∀ i j, AnalyticAt ℝ (fun x => pulledG Q (displaced w) x i j) 0) :
    Nonempty (KelvinDiffeo ∞ (displaced w ∘ invert)) := by
  apply hw.kelvin_diffeo (by simp)
  have hA : ∀ᶠ x in 𝓝 (0:R3), ∀ i j, AnalyticAt ℝ
      (fun y => pulledG Q (displaced w) y i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  have ht := hw.sends.comp invert_tendsto
  filter_upwards [ht.eventually hs,ht.eventually (ADM.eventually_local h.positive),
    hA.filter_mono nhdsWithin_le_nhds, invert_tendsto.eventually hw.estimate_change.smooth,
    eventually_punct hb.radius] with x hq hp he hy hx
  have hf := radialChange_upgrade (z:=vec x) hb hx (hy.of_le (by norm_num)) he hq hp
  have eq : displaced w ∘ invert = coordMap ∘ radialChange (displaced w) ∘ coordMap.symm := by
    ext y
    simp only [Function.comp_apply,radialChange_apply,coordMap.apply_symm_apply]
  rw [eq]
  exact coordMap.contDiff.contDiffAt.comp x (hf.comp x coordMap.symm.contDiff.contDiffAt)

end Coupled.Ernst

/-- The differential has the actual differential of the inverse as its
two-sided inverse at every chart point. -/
theorem KelvinDiffeo.nonsingular {F : E3 → E3} (d : KelvinDiffeo k F) (hk : k ≠ 0)
    {x : E3} (hx : x ∈ d.chart.source) :
    fderiv ℝ d.chart.symm (F x) ∘L fderiv ℝ F x = ContinuousLinearMap.id ℝ E3 ∧
    fderiv ℝ F x ∘L fderiv ℝ d.chart.symm (F x) = ContinuousLinearMap.id ℝ E3 := by
  have hleft : d.chart.symm ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [d.chart.open_source.mem_nhds hx] with y hy
    have he := d.chart.left_inv hy
    rw [d.chart_eq] at he
    exact he
  have hfx := d.chart.map_source hx
  rw [d.chart_eq] at hfx
  have hright : F ∘ d.chart.symm =ᶠ[𝓝 (F x)] id := by
    filter_upwards [d.chart.open_target.mem_nhds hfx] with y hy
    have he := d.chart.right_inv hy
    rw [d.chart_eq] at he
    exact he
  have hi : d.chart.symm (F x) = x := hleft.eq_of_nhds
  have hf := (d.smooth x hx).differentiableAt hk
  have hg := (d.smooth_inverse _ hfx).differentiableAt hk
  constructor
  · rw [← fderiv_comp x hg hf,hleft.fderiv_eq,fderiv_id]
  · have hf' : DifferentiableAt ℝ F (d.chart.symm (F x)) := by rw [hi]; exact hf
    have hd := fderiv_comp (F x) hf' hg
    rw [hi,hright.fderiv_eq,fderiv_id] at hd
    exact hd.symm

end StationaryEnds.Completion
