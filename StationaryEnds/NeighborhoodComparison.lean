module

public import StationaryEnds.FrameComparison
public import StationaryEnds.Completion.PhysicalOrbitCoordinates

/-!
# Smooth isometries on a fixed neighborhood of the completed point

Recentering the conformal equations at each nearby point gives a single
neighborhood on which all orders of regularity hold simultaneously.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM Punctured
open scoped ContDiff

noncomputable section

variable {q q' : Coefficients} {Ω Ω' : Coord → ℝ} {F : Coord → Coord} {κ : Coord → ℝ}

def centerMap (F : Coord → Coord) (x y : Coord) : Coord := F (x + y) - F x

lemma smooth_recenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : Coord → E} {x : Coord} (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => f (x+y)) 0 := by
  have hg : ContDiffAt ℝ n f (x+0) := by simpa using h
  exact hg.comp 0 (contDiffAt_const.add contDiffAt_id)

lemma undo_recenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : Coord → E} {x : Coord}
    (h : ContDiffAt ℝ n (fun y => f (x+y)) 0) :
    ContDiffAt ℝ n f x := by
  have hg : ContDiffAt ℝ n (fun y => f (x+y)) (x-x) := by simpa using h
  simpa [Function.comp_def] using hg.comp (f := fun z => z-x) x (contDiffAt_id.sub contDiffAt_const)

lemma centered_jacobian {x y : Coord} (h : DifferentiableAt ℝ F (x+y)) :
    jacMat (centerMap F x) y = jacMat F (x+y) := by
  have hd : HasFDerivAt (fun z => x+z) (ContinuousLinearMap.id ℝ Coord) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_add _
  have hc : HasFDerivAt (centerMap F x) (fderiv ℝ F (x+y)) y :=
    (h.hasFDerivAt.comp y hd).sub_const (F x)
  ext i j
  rw [jacMat_apply_eq hc.differentiableAt,jacMat_apply_eq h,hc.fderiv]

lemma centered_metric {x : Coord} (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hp : ∀ᶠ y in 𝓝 x, (q y).PosDef) :
    SmoothMetric (fun y => q (x+y)) (fun y => (q (x+y))⁻¹) := by
  have hh : ∀ᶠ y in 𝓝 (0:Coord), (q (x+y)).PosDef := by
    have ht : Tendsto (fun y : Coord => x+y) (𝓝 0) (𝓝 x) := by
      have hu : ContinuousAt (fun y : Coord => x+y) 0 := by fun_prop
      simpa using hu.tendsto
    exact ht.eventually hp
  exact ⟨fun i j => smooth_recenter (hs i j),fun i j =>
    smooth_recenter (Completion.Coupled.Ernst.contDiffAt_inv_entries hs
      hp.self_of_nhds.det_pos.ne' i j),hh.mono fun _ h =>
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    hh.mono fun y h => (show (q (x+y)).IsSymm by simpa using h.isHermitian)⟩

theorem conformal_smooth_at {x : Coord} {c : Coord → ℝ}
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hp : ∀ᶠ y in 𝓝 x, (q y).PosDef)
    (hs' : ∀ i j, ContDiffAt ℝ ∞ (fun y => q' y i j) (F x))
    (hp' : ∀ᶠ y in 𝓝 (F x), (q' y).PosDef)
    (hf : ContDiffAt ℝ 4 F x) (hc : ContDiffAt ℝ 1 c x) (hn : c x ≠ 0)
    (he : pullMetric F q' =ᶠ[𝓝 x] confMetric c q) :
    ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ c x := by
  have ht : Tendsto (fun y : Coord => x+y) (𝓝 0) (𝓝 x) := by
    have hu : ContinuousAt (fun y : Coord => x+y) 0 := by fun_prop
    simpa using hu.tendsto
  have hu : ContDiffAt ℝ 4 (centerMap F x) 0 :=
    (smooth_recenter hf).sub contDiffAt_const
  have h : ∀ᶠ y in 𝓝[≠] (0:Coord), ContDiffAt ℝ 4 (centerMap F x) y ∧
      pullMetric (centerMap F x) (fun z => q' (F x+z)) y =
      confMetric (fun t => c (x+t)) (fun z => q (x+z)) y := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu.eventually (by norm_num), ht.eventually he,
      ht.eventually (hf.eventually (by norm_num))] with y hy hxy hfy
    refine ⟨hy,?_⟩
    have hJ := centered_jacobian (x := x) (y := y) (hfy.differentiableAt (by norm_num))
    have ha : F x + centerMap F x y = F (x+y) := by simp [centerMap]
    dsimp only [pullMetric]
    rw [hJ,ha]
    exact hxy
  have hc' := smooth_recenter hc
  have hj := smooth_extension_of_pullback (centered_metric hs hp) (centered_metric hs' hp')
    (F := centerMap F x) (by simp [centerMap]) (by simpa using hn)
    (hu.of_le (by norm_num)) hc' h
  refine ⟨undo_recenter ?_, undo_recenter hj.2⟩
  simpa [centerMap] using hj.1.add (contDiffAt_const (c := F x))

/-- If the completed metrics are smooth on neighborhoods, the map and
its logarithmic multiplier are smooth on a common open neighborhood. -/
theorem SmoothExtension.near (h : SmoothExtension q Ω q' Ω' F κ)
    (hs : ∀ᶠ x in 𝓝 (0:Coord), ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hp : ∀ᶠ x in 𝓝 (0:Coord), (q x).PosDef)
    (hs' : ∀ᶠ x in 𝓝 (0:Coord), ∀ i j, ContDiffAt ℝ ∞ (fun y => q' y i j) x)
    (hp' : ∀ᶠ x in 𝓝 (0:Coord), (q' x).PosDef) :
    ∀ᶠ x in 𝓝 (0:Coord), ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ κ x := by
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h.vertex] using h.regular.continuousAt.tendsto
  have hr : ContDiffAt ℝ 4 F 0 := h.regular.of_le (by simp)
  have hk : ContDiffAt ℝ 1 κ 0 := h.scale.of_le (by simp)
  filter_upwards [hs,hp.eventually_nhds,ht.eventually hs',ht.eventually hp'.eventually_nhds,
    hr.eventually (by norm_num),hk.eventually (by norm_num),h.pull.eventually_nhds]
      with x hq hpos hq' hpos' hf hc he
  have h₁ : ContDiffAt ℝ 1 (fun y => Real.exp (2 * κ y)) x :=
    (contDiffAt_const.mul hc).exp
  have hz := conformal_smooth_at hq hpos hq' hpos' hf h₁ (Real.exp_pos _).ne' he
  refine ⟨hz.1,?_⟩
  have hl := (hz.2.log (Real.exp_pos _).ne').div_const (2:ℝ)
  simpa using hl

end

end StationaryEnds.Comparison
