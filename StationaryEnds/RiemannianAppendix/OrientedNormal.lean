module

public import StationaryEnds.RiemannianAppendix.FlatNormalCoordinates

/-!
# Choice of the oriented Euclidean development

Fix one regular realization of the physical chart as an orientation
reference. Changing the sign of a whole frame in dimension three
selects the desired orientation for the flat normal coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open MetricConnection

namespace FlatNormal

variable {g : E3 → Bil3} {C : MetricConnection g} {x : E3}
    {V R : E3 → E3} {ρ : E3 → ℝ} {K : Set E3}

lemma det_positive_or_negative {L : Frame} (h : Function.Injective L) : L.det ≠ 0 := by
  have hu := (LinearMap.isUnit_iff_ker_eq_bot L.toLinearMap).mpr (LinearMap.ker_eq_bot.mpr h)
  exact (hu.map LinearMap.det).ne_zero

lemma frame_neg_det (L : Frame) : (-L).det = -L.det := by
  change LinearMap.det (-L.toLinearMap) = -LinearMap.det L.toLinearMap
  rw [← neg_one_smul ℝ L.toLinearMap,LinearMap.det_smul]
  norm_num [finrank_euclideanSpace]

lemma oriented (C : MetricConnection g) (hr : RegularAt R x) :
    ∃ B : Frame, OrthonormalAt (g x) B ∧ 0 < ((fderiv ℝ R x).comp B).det := by
  obtain ⟨B,hB⟩ := C.exists_orthonormal x
  have hi : Function.Injective B.toLinearMap :=
    LinearMap.injective_iff_surjective.mpr (frame_onto hB)
  have hd := det_positive_or_negative
    (L := (fderiv ℝ R x).comp B) (hr.2.comp (show Function.Injective B from hi))
  rcases lt_or_gt_of_ne hd with h|h
  · refine ⟨-B,?_,?_⟩
    · unfold OrthonormalAt
      ext a b
      simp only [ContinuousLinearMap.bilinearComp_apply,neg_apply,map_neg,neg_neg,
        frame_pairing hB,flatMetric_apply]
    · rw [ContinuousLinearMap.comp_neg,frame_neg_det]
      exact neg_pos.mpr h
  · exact ⟨B,hB,h⟩

lemma coordinate_germ (E : C.Endpoint) (hr : RegularAt R x)
    (h : ∀ᶠ y in 𝓝 x, flatAt C V ρ y) :
    ∃ (v : E3) (F : E3 → E3), F v = x ∧ ∀ᶠ y in 𝓝 v, RegularAt F y ∧
      ρ (F y) = ‖y‖ ∧ OrthonormalAt (g (F y)) (fderiv ℝ F y) ∧
      0 < (fderiv ℝ (R ∘ F) y).det := by
  obtain ⟨B,hB,ho⟩ := oriented C hr
  let A := exponential E B hB
  have he : A.F 0 = x := A.base
  have hd : fderiv ℝ A.F 0 = B := E.derivative_exp x B
  obtain ⟨v,hv⟩ := frame_onto A.ortho (V (A.F 0))
  let T := fun y : E3 => y - v
  let F := A.F ∘ T
  have h₀ : T v = 0 := sub_self _
  have hvx : F v = x := by rw [show F v = A.F (T v) from rfl,h₀,he]
  have ht : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hs : ContDiff ℝ ∞ F := A.smooth.comp ht
  have ht' (y : E3) : HasFDerivAt T (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const v
  have hf (y : E3) : fderiv ℝ F y = fderiv ℝ A.F (T y) := by
    rw [show F = A.F ∘ T from rfl,fderiv_comp _ (A.smooth.differentiable (by simp) _)
      (ht' y).differentiableAt,(ht' y).fderiv]
    rfl
  have hp : 0 < (fderiv ℝ (R ∘ F) v).det := by
    rw [fderiv_comp _ (hvx.symm ▸ hr.1.differentiableAt (by simp))
      (hs.differentiable (by simp) _),hf,h₀,hd,hvx]
    exact ho
  have hs' := (show ContDiffAt ℝ ∞ R (F v) from hvx.symm ▸ hr.1).comp v hs.contDiffAt
  have hd' := ContinuousLinearMap.continuous_det.continuousAt.comp
    (hs'.continuousAt_fderiv (by simp))
  have hτ : Tendsto T (𝓝 v) (𝓝 0) := h₀ ▸ ht.continuous.tendsto v
  refine ⟨v,F,hvx,?_⟩
  filter_upwards [hτ.eventually (adapted A h v hv),hd'.eventually (lt_mem_nhds hp)]
    with y hy hpos
  have hw : OrthonormalAt (g (F y)) (fderiv ℝ F y) := by
    rw [hf]
    exact ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => hy.2 a b
  exact ⟨⟨hs.contDiffAt,LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F y).toLinearMap) |>.mpr (frame_onto hw)⟩,
    hy.1.trans (by simp [T]),hw,hpos⟩

theorem coordinates (E : C.Endpoint) (hr : RegularAt R x)
    (h : ∀ᶠ y in 𝓝 x, flatAt C V ρ y) (hk : K ∈ 𝓝 x) :
    ∃ O : OpenPartialHomeomorph E3 E3, x ∈ O.target ∧ O.target ⊆ K ∧
      ∀ y ∈ O.source, RegularAt O y ∧ ρ (O y) = ‖y‖ ∧
        OrthonormalAt (g (O y)) (fderiv ℝ O y) ∧
        0 < (fderiv ℝ (R ∘ O) y).det := by
  obtain ⟨v,F,hv,hF⟩ := coordinate_germ E hr h
  have hs := hF.self_of_nhds.1
  obtain ⟨L,hL⟩ := hs.isomorphism
  let O := hs.1.toOpenPartialHomeomorph F hL (by simp)
  have hvo : v ∈ O.source := hs.1.mem_toOpenPartialHomeomorph_source hL (by simp)
  obtain ⟨U,hU,ho,hv'⟩ := _root_.mem_nhds_iff.mp (hF.and (hs.1.continuousAt.eventually
    (eventually_mem_set.mpr (show K ∈ 𝓝 (F v) by rwa [hv]))))
  let B := O.restrOpen U ho
  have hb : v ∈ B.source := ⟨hvo,hv'⟩
  refine ⟨B,?_,?_,fun y hy => (hU hy.2).1⟩
  · exact (show B v = x from hv) ▸ B.map_source hb
  · intro y hy
    have h' : B (B.symm y) ∈ K := (hU (B.map_target hy).2).2
    rwa [B.right_inv hy] at h'

end FlatNormal

end StationaryEnds.RiemannianAppendix.Blowdown
