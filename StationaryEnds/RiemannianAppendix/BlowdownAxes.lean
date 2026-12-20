module

public import StationaryEnds.RiemannianAppendix.BlowdownPolarDifferential

/-!
# Metric convergence up to the polar axes

A uniform bound for one metric derivative precludes any additional
defect at singular azimuthal parameters. Thus the computation on the
regular polar chart suffices for the full annulus.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def regularPoints : Set E3 :=
  {x | ∃ t ∈ band, ∃ θ ∈ Ioo 0 π, ∃ φ ∈ azimuths, x = sph t θ φ}

lemma regular_dense : model ⊆ closure regularPoints := by
  intro x hx
  have ht : ‖x‖ ∈ band := hx
  obtain ⟨θ,hθ,φ,hφ,he⟩ := spherical_representation x (band_pos ht)
  have hc : Continuous (fun a : ℝ => sph ‖x‖ a φ) :=
    continuous_iff_continuousAt.mpr fun a =>
      (hasDerivAt_sph_theta (R := ‖x‖) a φ).continuousAt
  have hs : (Ioo 0 π) ⊆ (fun a : ℝ => sph ‖x‖ a φ) ⁻¹' closure regularPoints :=
    fun a ha => subset_closure ⟨‖x‖,ht,a,ha,φ,hφ,rfl⟩
  have hh := closure_minimal hs (isClosed_closure.preimage hc)
  rw [closure_Ioo pi_pos.ne] at hh
  exact he.symm ▸ (show sph ‖x‖ θ φ ∈ closure regularPoints from hh hθ)

theorem small_by_density {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E3 → F} {x : E3} {A : Set E3} (hx : x ∈ closure A)
    (hb : BoundedJets f x)
    (ha : ∀ y ∈ A, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ‖f n y‖ ≤ ε)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ‖f n x‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := hb.bound 1
  have hc := zero_lt_one.trans_le hC
  have hf : ∀ᶠ p in around x, DifferentiableAt ℝ (f p.1) p.2 ∧
      ‖fderiv ℝ (f p.1) p.2‖ ≤ C := by
    filter_upwards [hb.smooth,h] with p hp hq
    exact ⟨hp.differentiableAt (by simp),by
      rw [← norm_iteratedFDeriv_one]
      exact hq _ le_rfl⟩
  obtain ⟨r,hr,hk⟩ := around_ball (P := fun n y =>
    DifferentiableAt ℝ (f n) y ∧ ‖fderiv ℝ (f n) y‖ ≤ C) hf
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min hr (div_pos (half_pos he) hc))
  rw [lt_min_iff] at hxy
  have hy' : y ∈ closedBall x r := mem_closedBall.mpr (by rw [dist_comm]; exact hxy.1.le)
  filter_upwards [hk,ha _ hy _ (half_pos he)] with n hn hz
  have hv := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hu => (hn _ hu).1) (fun _ hu => (hn _ hu).2) hy' (mem_closedBall_self hr.le)
  rw [← dist_eq_norm x y] at hv
  linarith [norm_le_norm_sub_add (f n x) (f n y),(lt_div_iff₀ hc).mp hxy.2]

lemma form_continuous (L : E3 →L[ℝ] E3) :
    Continuous (fun M : Bil3 => M.bilinearComp L L) := by
  let rev : Bil3 ≃ₗᵢ[ℝ] Bil3 := ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ
  have hc : Continuous (fun M : Bil3 => M.comp L) :=
    continuous_id.clm_comp continuous_const
  exact rev.continuous.comp (hc.comp (rev.continuous.comp hc))

lemma pullback_limit {S : ℕ → ℝ} {g : E3 → Bil3} {F G : ℕ → E3 → E3}
    {x : E3} {a : E3 → E3} {H : E3 → Bil3}
    (P : Parametrization g S G H) (h₀ : a x = 0) (ha : DifferentiableAt ℝ a x)
    (he : ∀ n, F n =ᶠ[𝓝 x] G n ∘ a) :
    Tendsto (fun n => scaledPullback g (S n) (F n) x) atTop
      (𝓝 ((H 0).bilinearComp (fderiv ℝ a x) (fderiv ℝ a x))) := by
  have h₁ := P.metric.tendsto_at (mem_of_mem_nhds P.center)
  have hc := (form_continuous (fderiv ℝ a x)).continuousAt.tendsto.comp h₁
  refine hc.congr' ?_
  filter_upwards [P.maps] with n hn
  have hd : DifferentiableAt ℝ (G n) (a x) :=
    (hn _ (h₀.symm ▸ mem_of_mem_nhds P.center)).differentiableAt (by simp)
  have h := compose_identity g (s := S n) hd ha
  rw [composeForm,h₀] at h
  exact h.symm.trans (by rw [scaledPullback,scaledPullback,(he n).eq_of_nhds,(he n).fderiv_eq])

lemma symmetric_limit {B : ℕ → Bil3} {A : Bil3} (h : Tendsto B atTop (𝓝 A))
    (hs : ∀ n v w, B n v w = B n w v)
    (hn : ∀ v, A v v = ‖v‖^2) : A = flatMetric := by
  have hc (v w : E3) : Continuous (fun H : Bil3 => H v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have he (v w : E3) : A v w = A w v :=
    tendsto_nhds_unique_of_eventuallyEq (((hc v w).tendsto _).comp h)
      (((hc w v).tendsto _).comp h) (Eventually.of_forall fun n => hs n v w)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have h₁ := hn (v+w)
  simp only [map_add,add_apply,hn,he w v,norm_add_sq_real] at h₁
  change A v w = flatMetric v w
  rw [flatMetric_apply]
  linarith

lemma norm_difference {B : ℕ → Bil3} (h : Tendsto B atTop (𝓝 flatMetric))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ‖B n - flatMetric‖ ≤ ε := by
  have hh {E : Type} [NormedAddCommGroup E] {f : ℕ → E} {x : E}
      (hf : Tendsto f atTop (𝓝 x)) : ∀ᶠ n in atTop, ‖f n - x‖ ≤ ε := by
    filter_upwards [hf.eventually (closedBall_mem_nhds _ he)] with n hn
    simpa only [mem_closedBall,dist_eq_norm] using hn
  exact hh (E := Bil3) h

end StationaryEnds.RiemannianAppendix.Blowdown
