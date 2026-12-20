module

public import StationaryEnds.Completion.InverseJets

/-! # Recovering all rescaled derivatives of the global metric

The annular coordinates are glued in the forward direction. To estimate
the physical coefficients in the resulting chart one has to differentiate
the inverse map. We work on the local models of the aligned chain, then
remove their varying scale factors.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric RiemannianAppendix ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- Retain the exact relation between the global chart and the aligned
annular coordinate function. -/
structure GluedChart {g : E3 → Bil3} (B : AlignedChain g) where
  coords : AsymptoticCoordinates g B.A.r
  glued : (coords.e : E3 → E3) = B.atlas.glued
  bound : ∀ x ∈ coords.e.source, ‖coords.e x‖ ≤ 2 * B.A.r x

namespace GluedChart

variable {g : E3 → Bil3} {B : AlignedChain g} (C : GluedChart B)

noncomputable def index (y : E3) : ℕ := B.atlas.bandIndex (C.coords.e.symm y)
noncomputable def scale (y : E3) : ℝ := B.A.S (C.index y)
noncomputable def center (y : E3) : E3 := (C.scale y)⁻¹ • y
noncomputable def back (j : ℕ) (u : E3) : E3 :=
  (B.A.e j).F.symm (C.coords.e.symm (B.A.S j • u))
noncomputable def coeff (y : E3) : Bil3 := scaledPullback g 1 C.coords.e.symm y

theorem target : ∀ᶠ y in infinity, y ∈ C.coords.e.target := by
  rw [C.coords.target]
  exact ADM.eventually_gt _

theorem distance : ∀ᶠ y in infinity, ‖y‖ ≤ 2 * B.A.r (C.coords.e.symm y) := by
  filter_upwards [C.target] with y hy
  have h := C.bound _ (C.coords.e.map_target hy)
  rwa [C.coords.e.right_inv hy] at h

theorem index_limit : Tendsto C.index infinity atTop := by
  rw [Filter.tendsto_atTop]
  intro j
  filter_upwards [C.distance, ADM.eventually_gt (5 * B.A.S j)] with y hy h
  apply le_of_lt
  exact B.atlas.bandIndex_gt _ (show 5/2 * B.A.S j ≤ B.A.r _ by linarith)

theorem band :
    ∀ᶠ y in infinity, B.A.r (C.coords.e.symm y) / B.A.S (C.index y) ∈ Ico (5/4:ℝ) (5/2) := by
  filter_upwards [C.distance, ADM.eventually_gt (5/2 * B.A.S₀)] with y hy h
  refine ⟨(le_div_iff₀ (B.A.S_pos _)).mpr ?_,(div_lt_iff₀ (B.A.S_pos _)).mpr ?_⟩
  · exact B.atlas.le_of_bandIndex _ (show 5/4 * B.A.S₀ ≤ B.A.r _ by linarith)
  · exact B.atlas.lt_bandIndex _

theorem norm_bound : ∀ᶠ y in infinity, ‖y‖ ≤ 5 * C.scale y := by
  filter_upwards [C.distance,C.band] with y hy hb
  have h := (div_lt_iff₀ (B.A.S_pos _)).mp hb.2
  unfold scale
  linarith

theorem scale_pos (y : E3) : 0 < C.scale y := B.A.S_pos _

theorem center_eq (y : E3) : B.A.S (C.index y) • C.center y = y :=
  smul_inv_smul₀ (C.scale_pos y).ne' _

theorem back_center (y : E3) :
    C.back (C.index y) (C.center y) = (B.A.e (C.index y)).F.symm (C.coords.e.symm y) := by
  rw [back, C.center_eq]

variable {j : ℕ} {z : E3}

def WithinModel (j : ℕ) (z : E3) : Prop :=
  B.A.S j • z ∈ C.coords.e.target ∧ C.coords.e.symm (B.A.S j • z) ∈ (B.A.e j).F.target

theorem within_model :
    ∀ᶠ y in infinity, C.WithinModel (C.index y) (C.center y) := by
  filter_upwards [C.target,C.band] with y hy hb
  rw [WithinModel,C.center_eq]
  exact ⟨hy,(model_point (B:=B) hb.1 hb.2).1⟩

theorem model_neighborhood (h : C.WithinModel j z) : ∀ᶠ w in 𝓝 z, C.WithinModel j w := by
  have hc := (C.coords.inverse _ h.1).continuousAt
  have hs : ContinuousAt (fun u : E3 => B.A.S j • u) z := continuousAt_id.const_smul (B.A.S j)
  exact (hs.eventually (C.coords.e.open_target.mem_nhds h.1)).and
    ((hc.comp hs).eventually ((B.A.e j).F.open_target.mem_nhds h.2))

theorem model_inverse (h : C.WithinModel j z) :
    (B.A.e j).F (C.back j z) = C.coords.e.symm (B.A.S j • z) :=
  (B.A.e j).F.right_inv h.2

theorem forward_eq (h : C.WithinModel j z) :
    alignedModel B j (C.back j z) = z := by
  rw [alignedModel,C.model_inverse h,← C.glued,C.coords.e.right_inv h.1,
    inv_smul_smul₀ (B.A.S_pos j).ne']

theorem back_smooth (h : C.WithinModel j z) : ContDiffAt ℝ ∞ (C.back j) z :=
  ((B.smooth.charts j).inverse _ h.2).comp z
    ((C.coords.inverse _ h.1).comp z (contDiffAt_id.const_smul (B.A.S j)))

theorem forward_smooth (h : C.WithinModel j z) :
    ContDiffAt ℝ ∞ (alignedModel B j) (C.back j z) := by
  have h₁ := (B.smooth.charts j).forward _ ((B.A.e j).F.map_target h.2)
  have h₂ : (B.A.e j).F (C.back j z) ∈ C.coords.e.source := by
    rw [C.model_inverse h]
    exact C.coords.e.map_target h.1
  have hd := (C.coords.smooth _ h₂).comp (C.back j z) h₁
  rw [C.glued] at hd
  exact hd.const_smul (B.A.S j)⁻¹

theorem back_eq (h : C.WithinModel j z) :
    C.back j ∘ alignedModel B j =ᶠ[𝓝 (C.back j z)] id := by
  have hx : C.back j z ∈ (B.A.e j).F.source := (B.A.e j).F.map_target h.2
  have h₁ := (B.smooth.charts j).forward _ hx
  have h₂ : (B.A.e j).F (C.back j z) ∈ C.coords.e.source := by
    rw [C.model_inverse h]
    exact C.coords.e.map_target h.1
  filter_upwards [(B.A.e j).F.open_source.mem_nhds hx,
    h₁.continuousAt.eventually (C.coords.e.open_source.mem_nhds h₂)] with u hu hu'
  rw [Function.comp_apply,back,alignedModel,smul_inv_smul₀ (B.A.S_pos j).ne',← C.glued,
    C.coords.e.left_inv hu',(B.A.e j).F.left_inv hu,id_eq]

theorem inverse_family (h : AnnularControl g B.A) (hg : ContDiff ℝ ∞ g) :
    InverseFamily infinity C.center (fun y => alignedModel B (C.index y))
      (fun y => C.back (C.index y)) (fun y => B.Q (C.index y)) := by
  constructor
  · apply Rate.of_bound (C:=3) (by norm_num)
    filter_upwards [C.band] with y hy
    rw [C.back_center]
    exact (model_point (B:=B) hy.1 hy.2).2.2.le
  · intro n
    exact (h.aligned (B:=B) hg C.index_limit C.band n).change_point
      (Eventually.of_forall fun y => (C.back_center y).symm)
  · filter_upwards [C.within_model] with y hy
    filter_upwards [C.model_neighborhood hy] with u hu
    exact ⟨(C.back_smooth hu).differentiableAt (by simp),
      (C.forward_smooth hu).differentiableAt (by simp),C.back_eq hu,C.forward_eq hu⟩

theorem coefficient_model (h : C.WithinModel j z) :
    pullForm (modelMetric g B.A j) (C.back j) z = C.coeff (B.A.S j • z) := by
  let L : SpatialEnd := B.A.S j • ContinuousLinearMap.id ℝ E3
  have hd := ((C.coords.inverse _ h.1).differentiableAt (by simp)).hasFDerivAt.comp z
    L.hasFDerivAt
  have he : (B.A.e j).F ∘ C.back j =ᶠ[𝓝 z] C.coords.e.symm ∘ L :=
    (C.model_neighborhood h).mono fun _ hz => C.model_inverse hz
  have hf : DifferentiableAt ℝ (B.A.e j).F (C.back j z) :=
    ((B.smooth.charts j).forward _ ((B.A.e j).F.map_target h.2)).differentiableAt (by simp)
  have hk := (hd.congr_of_eventuallyEq he).fderiv
  rw [fderiv_comp z hf ((C.back_smooth h).differentiableAt (by simp))] at hk
  have hv (v : E3) : fderiv ℝ (B.A.e j).F (C.back j z) (fderiv ℝ (C.back j) z v) =
      B.A.S j • fderiv ℝ C.coords.e.symm (B.A.S j • z) v := by
    rw [← ContinuousLinearMap.comp_apply,hk,ContinuousLinearMap.comp_apply]
    exact map_smul (fderiv ℝ C.coords.e.symm (B.A.S j • z)) (B.A.S j) v
  ext v w
  have hs := (B.A.S_pos j).ne'
  rw [pullForm_apply,modelMetric,scaledPullback_apply,C.model_inverse h,hv,hv,coeff,scaledPullback_apply]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

theorem scaled_jet (h : AnnularControl g B.A) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    Jet infinity C.center n true (fun y u => C.coeff (C.scale y • u) - flatForm) := by
  have hu : ∀ᶠ y in infinity,
      ‖C.back (C.index y) (C.center y)‖ ∈ Ioo (1/8:ℝ) 16 := by
    filter_upwards [C.band] with y hy
    rw [C.back_center]
    obtain ⟨_,h₁,h₂⟩ := model_point (B:=B) hy.1 hy.2
    exact ⟨by linarith,by linarith⟩
  have hj := h.model hg C.index_limit hu n
  have hi := C.inverse_family h hg
  apply (hi.pullback (g:=fun y => modelMetric g B.A (C.index y)) hj).congr
  filter_upwards [C.within_model] with y hy
  filter_upwards [C.model_neighborhood hy] with u hu
  rw [C.coefficient_model hu]
  rfl

end GluedChart

/-- The dilation identity applies without any extension of the chart
through the inner boundary. -/
theorem derivative_dilation {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E3 → Y) (m : ℕ) {s : ℝ} (hs : s ≠ 0) (u : E3) :
    iteratedFDeriv ℝ m (fun v => f (s • v)) u =
      s ^ m • iteratedFDeriv ℝ m f (s • u) := by
  let D : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.equivOfInverse
    (s • ContinuousLinearMap.id ℝ E3) (s⁻¹ • ContinuousLinearMap.id ℝ E3)
    (fun v => inv_smul_smul₀ hs v) (fun v => smul_inv_smul₀ hs v)
  have h := D.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (D u)) m
  rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ m (f ∘ D) u = _
  rw [h]
  ext v
  have e := (iteratedFDeriv ℝ m f (s • u)).map_smul_univ (fun _ => s) v
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
  exact e

/-- The entire family of scaled derivatives, using the physical radius. -/
def FlatAtInfinity (g : E3 → Bil3) : Prop :=
  ∀ m : ℕ, Tendsto (fun y => ‖y‖ ^ m *
    ‖iteratedFDeriv ℝ m (fun z => g z - flatForm) y‖) infinity (𝓝 0)

theorem GluedChart.flat {g : E3 → Bil3} {B : AlignedChain g} (C : GluedChart B)
    (h : AnnularControl g B.A) (hg : ContDiff ℝ ∞ g) : FlatAtInfinity C.coeff := by
  intro m
  have hs := ((C.scaled_jet h hg m).iterated m le_rfl).small rfl
  have ht : Tendsto (fun y => C.scale y ^ m *
      ‖iteratedFDeriv ℝ m (fun z => C.coeff z - flatForm) y‖) infinity (𝓝 0) := by
    have hd := hs.norm
    rw [norm_zero] at hd
    apply hd.congr'
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [derivative_dilation (fun z => C.coeff z - flatForm) m (C.scale_pos y).ne',
      norm_smul,Real.norm_of_nonneg (pow_nonneg (C.scale_pos y).le _), GluedChart.center,
      smul_inv_smul₀ (C.scale_pos y).ne']
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    _ (by simpa using ht.const_mul ((5:ℝ)^m))
  filter_upwards [C.norm_bound] with y hy
  rw [← mul_assoc,← mul_pow]
  gcongr

end StationaryEnds.Completion
