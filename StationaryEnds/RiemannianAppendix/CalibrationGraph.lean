module

public import StationaryEnds.RiemannianAppendix.CalibrationKernel

/-!
# Moving kernels with continuous endpoint data

Push the lifted disk measure to the graph of the two scalar data.
Differentiation in the center is then a compact parametric integral.
No derivative of either endpoint datum enters the estimate.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

open Kernel

abbrev Packed := E3 × ℝ × ℝ

variable {s : Set E3} {t A : Set Packed} {ν : Measure Packed} {k : ℕ}

theorem differentiate {F : E3 × Packed → ℝ} (hs : IsOpen s) (ht : IsOpen t)
    (hA : IsCompact A) (ha : A ⊆ t) (hν : ν A < ⊤)
    (hf : ContDiffOn ℝ ∞ F (s ×ˢ t))
    (hb : ∀ j ≤ k, ∀ x ∈ s, ∀ z ∈ A, ‖iteratedFDeriv ℝ j F (x,z)‖ ≤ D) :
    let f := fun x => ∫ z in A, F (x,z) ∂ν
    ContDiffOn ℝ ∞ f s ∧ ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ ≤ D * ν.real A := by
  let p := ftaylorSeriesWithin ℝ F (s ×ˢ t)
  have hop := hs.prod ht
  have hp : HasFTaylorSeriesUpToOn k F p (s ×ˢ A) :=
    ((hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).ftaylorSeriesWithin
      hop.uniqueDiffOn).mono (prod_mono_right ha)
  have h' (x) (hx : x ∈ s) (z) (hz : z ∈ A) (j : ℕ) (hj : (j : WithTop ℕ∞) ≤ k) :
      ‖p (x,z) j‖ ≤ D := by
    change ‖iteratedFDerivWithin ℝ j F (s ×ˢ t) (x,z)‖ ≤ D
    rw [iteratedFDerivWithin_of_isOpen j hop (show (x,z) ∈ s ×ˢ t from ⟨hx,ha hz⟩)]
    exact hb j (by exact_mod_cast hj) x hx z hz
  have hts := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (C := fun _ => D)
    (F := fun x z => F (x,z)) hs hA.isSeparable hA.measurableSet hν.ne hp h'
  refine ⟨ContDiffOn.parametric_integral (f := fun x z => F (x,z)) hs hA
    Subset.rfl (hf.mono (prod_mono_right ha)) hν.ne, ?_⟩
  intro j hj x hx
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [← iteratedFDerivWithin_of_isOpen j hs hx,
    ← hts.eq_iteratedFDerivWithin_of_uniqueDiffOn hj' hs.uniqueDiffOn hx]
  refine norm_setIntegral_le_of_norm_le_const hν (fun z hz => ?_)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have h := h' x hx z hz j hj'
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E3 Packed)

theorem graph_integral {u : E3 → Packed} {F : E3 × Packed → ℝ}
    (hu : ContinuousOn u Kernel.region)
    (hs : IsOpen s) (ht : IsOpen t) (ha : MapsTo u Kernel.region t)
    (hf : ContDiffOn ℝ ∞ F (s ×ˢ t))
    (hb : ∀ x ∈ s, ∀ z ∈ Kernel.region, JetAt k D F (x,u z))
    {f : E3 → ℝ} (he : ∀ x ∈ s, f x = ∫ z in Kernel.region, F (x,u z))
    (x : E3) (hx : x ∈ s) :
    JetAt k (D * volume.real Kernel.region) f x := by
  let ν := (volume.restrict Kernel.region).map u
  let A := u '' Kernel.region
  have hA : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn hu
  have hv : AEMeasurable u (volume.restrict Kernel.region) :=
    (hu.aestronglyMeasurable measurableSet_closedBall).aemeasurable
  have hm : ν A = volume Kernel.region := by
    unfold ν
    rw [Measure.map_apply_of_aemeasurable hv hA.measurableSet,
      Measure.restrict_apply' measurableSet_closedBall, inter_eq_right.mpr (subset_preimage_image u _)]
  have hn : ν.restrict A = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_map_iff hv hA.measurableSet).mpr
      ((ae_restrict_mem measurableSet_closedBall).mono fun z hz => mem_image_of_mem u hz)
  have hv' : ν A < ⊤ := by rw [hm]; exact measure_closedBall_lt_top
  obtain ⟨hc,hj⟩ := differentiate (F := F) (k := k) (D := D)
    hs ht hA ha.image_subset hv' hf (fun j hj x hx z hz => by
      obtain ⟨y,hy,rfl⟩ := hz
      exact (hb x hx y hy).bound j hj)
  have hcon : f =ᶠ[𝓝 x] (fun y => ∫ z in A, F (y,z) ∂ν) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have hd : ContinuousOn (fun z => F (y,z)) A :=
      hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => ⟨hy,ha.image_subset h⟩)
    have hs' := hd.aestronglyMeasurable (μ := ν) hA.measurableSet
    rw [hn] at hs'
    rw [he y hy,hn,integral_map hv hs']
  refine JetAt.congr ?_ hcon
  refine ⟨hc.contDiffAt (hs.mem_nhds hx),fun j hj' => ?_⟩
  simpa only [Measure.real_def,hm] using hj j hj' x hx

/-- Drop the scalar data when evaluating the logarithm. -/
def forget : (E3 × Packed) →L[ℝ] E3 × E3 :=
  (ContinuousLinearMap.fst ℝ E3 Packed).prod
    ((ContinuousLinearMap.fst ℝ E3 (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ E3 Packed))

theorem forget_norm : ‖forget‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  change ‖(p.1,p.2.1)‖ ≤ ‖p‖
  simp only [Prod.norm_def]
  exact max_le_max le_rfl (le_max_left _ _)

def box (D : ℝ) : Set (ℝ × ℝ) := Icc (1/2) 2 ×ˢ Icc (-D) D

def rangeBox (D : ℝ) : Set (E3 × Packed) :=
  closedBall 0 (5/2) ×ˢ Kernel.region ×ˢ box D

theorem box_compact (D : ℝ) : IsCompact (box D) := isCompact_Icc.prod isCompact_Icc

theorem rangeBox_compact (D : ℝ) : IsCompact (rangeBox D) :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (box_compact D))

def entries (F : E3 × E3 → Sample) (x : E3 × Packed) :=
  (F (forget x), x.2.2)

def render (he : 0 < ε) (p : Sample × ℝ × ℝ) :=
  p.2.2 * (cutoff he (p.1.1 p.1.2.1 p.1.2.1 / p.2.1^2) *
    density p.1.1 * p.1.2.2.det)

theorem render_smooth (he : 0 < ε) (p : Sample × ℝ × ℝ)
    (hp : 0 < (gram p.1.1).det) (hu : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (render he) p := by
  have hd : ContDiffAt ℝ ∞ (fun p : Sample × ℝ × ℝ => density p.1.1) p :=
    ((gram_smooth.comp contDiff_fst.fst).contDiffAt).sqrt hp.ne'
  have hv : ContDiff ℝ ∞ (fun p : Sample × ℝ × ℝ => p.1.2.2.det) :=
    frame_smooth.comp contDiff_fst.snd.snd
  have hc : ContDiffAt ℝ ∞ (fun p : Sample × ℝ × ℝ =>
      p.1.1 p.1.2.1 p.1.2.1 / p.2.1^2) p :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun p : Sample × ℝ × ℝ =>
      p.1.1 p.1.2.1 p.1.2.1) p).div (by fun_prop) (pow_pos hu 2).ne'
  have h : ContDiff ℝ ∞ (cutoff he) := (cutoff he).contDiff
  exact contDiffAt_snd.snd.mul (((h.contDiffAt.comp p hc).mul hd).mul hv.contDiffAt)

theorem uniform_render (he : 0 < ε) {c : ℝ} (hc : 0 < c) (k : ℕ) (D L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : E3 × E3 → Sample) (p : E3 × Packed),
      JetAt k D F (forget p) → c ≤ (gram (F (forget p)).1).det →
      p ∈ rangeBox L → JetAt k M (render he ∘ entries F) p := by
  obtain ⟨B,hB,hp⟩ := JetAt.compact (f := fun x : E3 × Packed => x.2.2)
    (rangeBox_compact L) (fun _ _ => by fun_prop) k
  obtain ⟨M,hM,h⟩ := JetAt.compose_compact (E := E3 × Packed)
    ((compact_sample c D).prod (box_compact L)) (b := render he)
    (fun p hp => render_smooth he p (hc.trans_le hp.1.2)
      ((by norm_num : (0:ℝ)<1/2).trans_le hp.2.1.1)) k (hB.trans (le_max_left B D))
  refine ⟨M,hM,fun F p hf hD hL => h (entries F) p ?_ ⟨⟨hf.value,hD⟩,hL.2.2⟩⟩
  exact ((JetAt.precomp forget forget_norm hf).mono le_rfl (le_max_right _ _)).pair
    ((hp _ hL).mono le_rfl (le_max_left _ _))

theorem kernel_jets (he : 0 < ε) {c : ℝ} (hc : 0 < c) (k : ℕ) (D L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {g : E3 → Bil3} {C : MetricConnection g} {P : Endpoint C}
      {R δ : ℝ} {ψ : E3 → E3} {A : Transition P R δ ψ}, A.Control k c D →
      ∀ {b : E3 → ℝ × ℝ}, ContinuousOn b Kernel.region → MapsTo b Kernel.region (box L) →
      ∀ {f : E3 → ℝ}, (∀ x ∈ centers,
        f x = ∫ z in Kernel.region, render he (A.parameters (x,z),b z)) →
      JetAt k M f 0 := by
  obtain ⟨M,hM,hu⟩ := uniform_render he hc k D L
  refine ⟨M*volume.real Kernel.region,by positivity,?_⟩
  intro g C P R δ ψ A ha b hb hL f hf
  let u := fun z => (z,b z)
  let t := domain ×ˢ (Ioi (0:ℝ)) ×ˢ (univ : Set ℝ)
  have ht : MapsTo u Kernel.region t := fun z hz =>
    ⟨region_sub hz, ((by norm_num : (0:ℝ)<1/2).trans_le (hL hz).1.1),mem_univ _⟩
  refine graph_integral (F := render he ∘ entries A.parameters)
    (continuousOn_id.prodMk hb) isOpen_ball
    (isOpen_ball.prod (isOpen_Ioi.prod isOpen_univ)) ht ?_ ?_ hf _
    (mem_ball_self (by norm_num))
  · intro p hp
    have hn : forget p ∈ centers ×ˢ domain := ⟨hp.1,hp.2.1⟩
    have hq := (ha.parameters_jet hn).smooth.comp p forget.contDiff.contDiffAt
    exact ((render_smooth he (entries A.parameters p)
      (hc.trans_le (ha.determinant _ hp.1)) hp.2.2.1).comp p
      (hq.prodMk (by fun_prop : ContDiffAt ℝ ∞ (fun y : E3 × Packed => y.2.2) p))).contDiffWithinAt
  · intro x hx z hz
    exact hu _ _ (ha.parameters_jet ⟨hx,region_sub hz⟩) (ha.determinant _ hx)
      ⟨ball_subset_closedBall hx,hz,hL hz⟩
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
