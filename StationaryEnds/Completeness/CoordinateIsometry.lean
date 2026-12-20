module

public import StationaryEnds.Completeness.TubeMetric

/-!
# Distance under an interior change of coordinates

Short almost minimizing connectors remain in the coordinate region.
Push them through a local isometry, first in one direction and then
through the local inverse. This gives equality of distances near the
basepoint, for both endpoints varying.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Geometry

variable {g' : E3 → Bil3} {C' : MetricConnection g'} {f k : E3 → E3}

lemma inverse_pull (hf : LocalChart f v) (hk : LocalChart k (f v))
    (h₁ : k (f v) = v) (h₂ : f ∘ k =ᶠ[𝓝 (f v)] id)
    (hg : g =ᶠ[𝓝 v] pullForm g' f) : g' =ᶠ[𝓝 (f v)] pullForm g k := by
  have ht : Tendsto k (𝓝 (f v)) (𝓝 v) := by simpa only [h₁] using hk.at_point.continuousAt.tendsto
  filter_upwards [hk.smooth,ht.eventually hf.smooth,ht.eventually hg,
    eventually_eventually_nhds.mpr h₂] with z hks hfs he hh
  change f ∘ k =ᶠ[𝓝 z] id at hh
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hfs.differentiableAt (by simp)) (hks.differentiableAt (by simp)),fderiv_id] at hd
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  rw [pullForm_apply,he,pullForm_apply,show f (k z) = z from hh.self_of_nhds,
    show fderiv ℝ f (k z) (fderiv ℝ k z u) = u from DFunLike.congr_fun hd u,
    show fderiv ℝ f (k z) (fderiv ℝ k z w) = w from DFunLike.congr_fun hd w]

lemma map_arc (hq : IndexForm.Admissible a b q u)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f (q t)) :
    IndexForm.Admissible a b (f ∘ q) (fun t => fderiv ℝ f (q t) (u t)) := by
  refine ⟨fun t ht => ((hf t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hq.1 _ ht),?_⟩
  have hh : ContinuousOn (fderiv ℝ f ∘ q) (Icc a b) :=
    fun t ht => ((hf _ ht).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (hq.1 _ ht).continuousAt.continuousWithinAt
  exact hh.clm_apply hq.2

lemma map_length (hab : a ≤ b)
    (he : ∀ t ∈ Icc a b, g (q t) = pullForm g' f (q t)) :
    (∫ t in a..b, speed g q u t) =
      ∫ t in a..b, speed g' (f ∘ q) (fun t => fderiv ℝ f (q t) (u t)) t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  rw [speed,he _ ht]
  rfl

lemma model_transform_le (C : MetricConnection g) (C' : MetricConnection g')
    (hf : LocalChart f v) (he : g =ᶠ[𝓝 v] pullForm g' f) :
    ∃ U ∈ 𝓝 v, ∀ x ∈ U, ∀ y ∈ U, modelDist C' (f x) (f y) ≤ modelDist C x y := by
  obtain ⟨r,hr,h⟩ := model_ball C (hf.smooth.and he)
  have hp : modelDist C v v < r/4 := by simp [modelDist]; positivity
  refine ⟨_,(modelDist_left C v).continuousAt.eventually (gt_mem_nhds hp),?_⟩
  intro x hx y hy
  change modelDist C x v < r/4 at hx
  change modelDist C y v < r/4 at hy
  rw [modelDist_comm C y v] at hy
  have hxy : modelDist C x y < r/2 :=
    (dist_triangle (chart C x) (chart C v) (chart C y)).trans_lt
      (show modelDist C x v + modelDist C v y < r/2 by linarith)
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := min (r/2) (modelDist C x y + ε)
  have hd : modelDist C x y < d := lt_min hxy (lt_add_of_pos_right _ hε)
  obtain ⟨q,u,hq,h₀,h₁,hl⟩ := approximates C (chart C x) (chart C y) _ hd
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ f (q t) ∧ g (q t) = pullForm g' f (q t) := by
    have hp := (split_length (physical C) hq ht).trans_lt (hl.trans_le (min_le_left _ _))
    rw [h₀] at hp
    have ht : modelDist C (q t) x < r/2 := (le_add_of_nonneg_right dist_nonneg).trans_lt hp
    exact h _ ((dist_triangle (chart C (q t)) (chart C x) (chart C v)).trans_lt
      (show modelDist C (q t) x + modelDist C x v < r by linarith))
  have hh' := (physical C').segment_length zero_le_one
    (map_arc hq (fun _ ht => (hh _ ht).1))
  rw [dist_comm,Function.comp_apply,Function.comp_apply,(chart C).injective h₀,
    (chart C).injective h₁] at hh'
  exact hh'.trans ((map_length (q := q) (u := u) zero_le_one
    (fun _ ht => (hh _ ht).2)).symm.le.trans (hl.le.trans (min_le_right _ _)))

lemma model_transform (C : MetricConnection g) (C' : MetricConnection g')
    (hf : LocalChart f v) (he : g =ᶠ[𝓝 v] pullForm g' f) :
    ∃ U ∈ 𝓝 v, ∀ x ∈ U, ∀ y ∈ U, modelDist C x y = modelDist C' (f x) (f y) := by
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := hf.inverse
  obtain ⟨U,hU,hu⟩ := model_transform_le C C' hf he
  obtain ⟨V,hV,hv⟩ := model_transform_le C' C hk (inverse_pull hf hk h₁ h₃ he)
  refine ⟨_,inter_mem hU (inter_mem h₂ (hf.at_point.continuousAt hV)),?_⟩
  intro x hx y hy
  have h := hv _ hx.2.2 _ hy.2.2
  rw [show k (f x) = x from hx.2.1,show k (f y) = y from hy.2.1] at h
  exact le_antisymm h (hu _ hx.1 _ hy.1)

variable [T2Space X] [PreconnectedSpace X] {D : Core A}

lemma Matches.local_distance (h : Matches G F g v) (C : MetricConnection g)
    (hv : F v ∉ D.carrier) :
    ∃ U ∈ 𝓝 v, ∀ x ∈ U, ∀ y ∈ U, G.distance D (F x) (F y) = modelDist C x y := by
  obtain ⟨i,hi⟩ := A.cover _ h.chart.interior
  let e := A.patch i
  let f := e.symm ∘ F
  have hf := h.chart.in_chart hi
  obtain ⟨g',C',_,he⟩ := G.model (e.map_target hi)
  obtain ⟨U,hU,hu⟩ := Riemannian.local_model C' (e.map_target hi) he
    (D := D) (by rwa [e.right_inv hi])
  have he' : g =ᶠ[𝓝 v] pullForm g' f := by
    filter_upwards [h.patch hi,hf.at_point.continuousAt.eventually he] with z hz hz'
    refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
    rw [hz,pullForm_apply,pullForm_apply,show g' (f z) = G.form i (f z) from hz']
  obtain ⟨V,hV,hv⟩ := model_transform C C' hf he'
  refine ⟨_,inter_mem hV (inter_mem (hf.at_point.continuousAt hU)
    (h.chart.continuous (e.open_target.mem_nhds hi))),?_⟩
  intro x hx y hy
  have h₁ := (hu _ hx.2.1 _ hy.2.1).1
  change G.distance D (e (e.symm (F x))) (e (e.symm (F y))) = _ at h₁
  rw [e.right_inv hx.2.2,e.right_inv hy.2.2] at h₁
  exact h₁.trans (hv _ hx.1 _ hy.1).symm

end StationaryEnds.Completeness.Full
