module

public import StationaryEnds.RiemannianAppendix.BlowdownDiskRadius

/-!
# Volume densities in moving parallelepipeds

An affine change of variables in each converging chart gives the
volume density of an arbitrary invertible linear image of the
reference slab at a moving physical center.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

def aff (x : E3) (A : E3 ≃L[ℝ] E3) (y : E3) := x + A y

def cell (x : E3) (A : E3 ≃L[ℝ] E3) (d : ℝ) := aff x A '' slab d

def region (i : Fin D.m) (x : E3) (A : E3 ≃L[ℝ] E3) (q : ℝ × ℕ) :=
  (Φ ∘ D.F q.2 i) '' cell x A q.1

variable {x : E3} {A : E3 ≃L[ℝ] E3} {i : Fin D.m}

lemma aff_zero : aff x A 0 = x := by simp [aff]

lemma aff_smooth : ContDiff ℝ ∞ (aff x A) := contDiff_const.add A.contDiff

lemma aff_deriv (y : E3) : fderiv ℝ (aff x A) y = A.toContinuousLinearMap :=
  (A.hasFDerivAt.const_add x).fderiv

lemma aff_injective : Function.Injective (aff x A) :=
  fun _ _ h => A.injective (add_left_cancel h)

lemma compact_cell (x : E3) (A : E3 ≃L[ℝ] E3) (d : ℝ) : IsCompact (cell x A d) :=
  (compact_slab _).image aff_smooth.continuous

def bilinear (A : E3 ≃L[ℝ] E3) : Bil3 →L[ℝ] Bil3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B : Bil3 => B.bilinearComp A.toContinuousLinearMap A.toContinuousLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def affine_chart (i : Fin D.m) (hx : x ∈ ball 0 8) (A : E3 ≃L[ℝ] E3) :
    Parametrization g S (fun n => D.F n i ∘ aff x A) (bilinear A ∘ D.H i ∘ aff x A) where
  K := aff x A ⁻¹' (D.chart i).K
  center := by
    apply aff_smooth.continuous.continuousAt.preimage_mem_nhds
    rw [aff_zero,D.domain]
    exact mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  inj := by
    filter_upwards [(D.chart i).inj] with n hn
    exact fun _ hu _ hv he => aff_injective (hn hu hv he)
  maps := by
    filter_upwards [(D.chart i).maps] with n hn u hu
    exact (hn _ hu).comp u aff_smooth.contDiffAt
  metric := by
    have hh := (bilinear A).uniformContinuous.comp_tendstoUniformlyOn
      ((D.chart i).metric.comp (aff x A))
    intro V hV
    filter_upwards [(D.chart i).maps,hh V hV] with n hn hv u hu
    have ha : DifferentiableAt ℝ (aff x A) u := aff_smooth.differentiable (by simp) _
    rw [compose_identity g ((hn _ hu).differentiableAt (by simp)) ha,
      composeForm, aff_deriv]
    exact hv _ hu

lemma region_growth [MeasurableSpace X] {μ : Measure X}
    (hp : Physical μ Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hx : x ∈ ball 0 8) (A : E3 ≃L[ℝ] E3) :
    Growth μ S (D.region i x A)
      (2 * π * (|A.toContinuousLinearMap.det| * density (D.H i x))) := by
  have h := (D.affine_chart i hx A).local_growth hp hS
  have hh : density (bilinear A (D.H i x)) = |A.toContinuousLinearMap.det| * density (D.H i x) := by
    simpa only [one_pow,inv_one,one_smul,one_mul] using!
      density_pull (D.H i x) one_pos A.toContinuousLinearMap
  simp only [Function.comp_apply,aff_zero,hh] at h
  unfold region
  simpa only [cell,Set.image_image,Function.comp_def] using h

lemma small_cell (A : E3 ≃L[ℝ] E3) {V : Set E3} (hV : V ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), cell x A r ⊆ V := by
  have hh : aff x A ⁻¹' V ∈ 𝓝 (0:E3) := aff_smooth.continuous.continuousAt.preimage_mem_nhds
    (by rwa [aff_zero])
  filter_upwards [eventually_curry_iff.mp (slab_subset hh)] with r hr
  exact image_subset_iff.mpr hr.exists.choose_spec

lemma in_window (hS : Tendsto S atTop atTop) (i : Fin D.m) (r₀ : ℝ)
    {R : ℝ} (hR : 32 ≤ R) :
    ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 8, Φ (D.F n i y) ∈ window o r₀ (R * S n) := by
  have ht := (tendsto_const_nhds (x:=r₀)).div_atTop hS
  filter_upwards [hS.eventually (eventually_gt_atTop 0),
    Metric.tendstoUniformlyOn_iff.mp (D.uniform_radius hS i) _ (by norm_num : (0:ℝ)<1/100),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0))] with n hs hh hu hl y hy
  have hd := hh y hy
  rw [Real.dist_eq,abs_lt] at hd
  obtain ⟨ha,hb⟩ := D.interior_band hS i hy
  have he : dist (Φ (D.F n i y)) o / S n < (r₀ / S n) + R := by linarith
  have he' : r₀ / S n < dist (Φ (D.F n i y)) o / S n := by linarith
  rw [div_lt_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne'] at he
  rw [div_lt_div_iff_of_pos_right hs] at he'
  exact ⟨mem_ball.mpr he,fun h => he'.not_ge (mem_closedBall.mp h)⟩

lemma region_window [MeasurableSpace X] [BorelSpace X]
    (hS : Tendsto S atTop atTop) (i : Fin D.m) (r₀ : ℝ)
    (hx : x ∈ ball 0 8) (A : E3 ≃L[ℝ] E3)
    {R : ℝ} (hR : 32 ≤ R) :
    ∀ᶠ q in mesh, MeasurableSet (D.region i x A q) ∧
      D.region i x A q ⊆ window o r₀ (R * S q.2) := by
  apply eventually_curry_iff.mpr
  filter_upwards [small_cell A (isOpen_ball.mem_nhds hx)] with d hd
  filter_upwards [D.in_window hS i r₀ hR,(D.chart i).maps] with n hn hm
  refine ⟨?_,?_⟩
  · have hc : ContinuousOn (Φ ∘ D.F n i) (cell x A d) := Φ.continuous.comp_continuousOn
      (fun y hy => (hm y (by rw [D.domain]; exact ball_subset_closedBall (hd hy))).continuousAt.continuousWithinAt)
    exact ((compact_cell x A d).image_of_continuousOn hc).measurableSet
  · rintro _ ⟨y,hy,rfl⟩
    exact hn y (ball_subset_closedBall (hd hy))

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
