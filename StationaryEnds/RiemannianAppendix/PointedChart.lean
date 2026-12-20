module

public import StationaryEnds.RiemannianAppendix.ChartVolume

/-!
# Compatible exterior coordinates at every positive scale

The source radii of the rescaled charts tend to zero and the targets
remain the same physical end. The pointed maps agree with those
diffeomorphisms on their full domains.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Completion
open scoped ContDiff

namespace FlatExterior

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o)

/-- The map sending scaled model coordinates to physical coordinates. -/
def points (S : ℝ) (u : E3) := B.toSpace (S • u)

/-- Physical coordinates to scaled model coordinates. -/
def coords (S : ℝ) (x : E3) := S⁻¹ • B.toModel x

@[simp]
theorem points_base (S : ℝ) : Φ (B.points S 0) = o := by
  simp [points]

@[simp]
theorem coords_base (S : ℝ) : B.coords S (Φ.symm o) = 0 := by
  simp [coords]

variable {S : ℝ}

theorem coords_points (hS : 0 < S) (u : E3) :
    dist (B.coords S (B.points S u)) u ≤ 2*B.R/S := by
  calc
    _ = dist (S⁻¹ • B.toModel (B.toSpace (S • u))) (S⁻¹ • (S • u)) := by
      rw [inv_smul_smul₀ hS.ne']
      rfl
    _ ≤ _ := by
      rw [dist_eq_norm,← smul_sub,norm_smul_of_nonneg (by positivity),← dist_eq_norm,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (B.model_space_error _) hS.le

theorem points_coords (hS : 0 < S) (x : E3) :
    dist (Φ (B.points S (B.coords S x))) (Φ x) / S ≤ 3*B.R/S := by
  unfold points coords
  rw [smul_inv_smul₀ hS.ne']
  exact div_le_div_of_nonneg_right (B.space_model_error _) hS.le

def dilation (hS : 0 < S) : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.equivOfInverse
  (S • ContinuousLinearMap.id ℝ E3) (S⁻¹ • ContinuousLinearMap.id ℝ E3)
  (fun v => inv_smul_smul₀ hS.ne' v) (fun v => smul_inv_smul₀ hS.ne' v)

def rescaled (hS : 0 < S) : OpenPartialHomeomorph E3 E3 :=
  (dilation hS).toHomeomorph.toOpenPartialHomeomorph.trans B.e.symm

theorem rescaled_source (hS : 0 < S) :
    (B.rescaled hS).source = {u | 2*B.R/S < ‖u‖} := by
  rw [rescaled,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter]
  ext u
  change S • u ∈ B.e.target ↔ 2*B.R/S < ‖u‖
  rw [B.target,mem_ofPred,norm_smul_of_nonneg hS.le,div_lt_iff₀ hS,mul_comm S]

theorem rescaled_target (hS : 0 < S) : (B.rescaled hS).target = B.e.source := by
  rw [rescaled,OpenPartialHomeomorph.trans_target,Homeomorph.toOpenPartialHomeomorph_target,
    preimage_univ,inter_univ]
  rfl

theorem rescaled_points (hS : 0 < S) (u : E3) (hu : u ∈ (B.rescaled hS).source) :
    B.points S u = B.rescaled hS u := B.space_on hu.2

theorem rescaled_coords (hS : 0 < S) (x : E3) (hx : x ∈ (B.rescaled hS).target) :
    B.coords S x = (B.rescaled hS).symm x := by
  rw [B.rescaled_target hS] at hx
  unfold coords
  rw [B.model_on hx]
  rfl

theorem points_smooth (hS : 0 < S) (u : E3) (hu : u ∈ (B.rescaled hS).source) :
    ContDiffAt ℝ ∞ (B.points S) u := by
  have he := (B.inverse _ (show S • u ∈ B.e.target from hu.2)).comp u
    (show ContDiffAt ℝ ∞ (fun z : E3 => S • z) u by fun_prop)
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [(B.rescaled hS).open_source.mem_nhds hu] with z hz
  exact B.rescaled_points hS z hz

theorem coords_smooth (hS : 0 < S) (x : E3) (hx : x ∈ (B.rescaled hS).target) :
    ContDiffAt ℝ ∞ (B.coords S) x := by
  rw [B.rescaled_target hS] at hx
  have he : ContDiffAt ℝ ∞ (fun z => S⁻¹ • B.e z) x :=
    (B.smooth _ hx).const_smul S⁻¹
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [B.model_near hx] with z hz
  exact congrArg (S⁻¹ • ·) hz

theorem metric_dilation (hS : 0 < S) (u : E3) :
    scaledPullback g S (B.points S) u = scaledPullback g 1 B.toSpace (S • u) := by
  have hd := (dilation hS).comp_right_fderiv (f := B.toSpace) (x := u)
  change fderiv ℝ (B.points S) u = _ at hd
  ext v w
  rw [scaledPullback_apply,scaledPullback_apply,hd]
  change (S^2)⁻¹ * g (B.toSpace (S • u)) (fderiv ℝ B.toSpace (S • u) (S • v))
    (fderiv ℝ B.toSpace (S • u) (S • w)) = _
  simp only [map_smul,smul_apply,smul_eq_mul,one_pow,inv_one,one_mul]
  field_simp

theorem space_jets : FlatAtInfinity (scaledPullback g 1 B.toSpace) := by
  intro m
  refine (B.jets m).congr' ?_
  filter_upwards [B.target_tail] with u hu
  have he : (fun z => scaledPullback g 1 B.toSpace z - flatForm) =ᶠ[𝓝 u]
      (fun z => scaledPullback g 1 B.e.symm z - flatForm) := by
    filter_upwards [B.e.open_target.mem_nhds hu] with z hz
    rw [scaledPullback,scaledPullback,B.space_on hz,(B.space_near hz).fderiv_eq]
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]

theorem scaled_derivative {a : ℝ} (ha : 0 < a) (m : ℕ) :
    TendstoUniformlyOn (fun S => iteratedFDeriv ℝ m
      (fun u => scaledPullback g S (B.points S) u - flatMetric))
      (fun _ => 0) atTop {u | a ≤ ‖u‖} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have h₁ := pow_pos ha m
  have h := (B.space_jets m).eventually (gt_mem_nhds (mul_pos h₁ hε))
  rw [ADM.infinity,eventually_comap,eventually_atTop] at h
  obtain ⟨T,hT⟩ := h
  filter_upwards [eventually_ge_atTop (T/a),eventually_gt_atTop 0] with S hT' hS u hu
  let F := fun z => scaledPullback g 1 B.toSpace z - flatMetric
  have hs : T ≤ ‖S • u‖ := by
    rw [norm_smul_of_nonneg hS.le]
    exact ((div_le_iff₀ ha).mp hT').trans (mul_le_mul_of_nonneg_left hu hS.le)
  have hb : ‖S • u‖^m * ‖iteratedFDeriv ℝ m F (S • u)‖ < a^m * ε := hT _ hs _ rfl
  have he : (fun z => scaledPullback g S (B.points S) z - flatMetric) =
      (fun z => F (S • z)) := funext fun z => by rw [B.metric_dilation hS]
  rw [dist_zero_left,he,derivative_dilation F m hS.ne',norm_smul,
    Real.norm_of_nonneg (pow_nonneg hS.le m)]
  apply lt_of_mul_lt_mul_left _ h₁.le
  refine lt_of_le_of_lt ?_ hb
  rw [← mul_assoc,← mul_pow,norm_smul_of_nonneg hS.le,mul_comm a]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hu hS.le) _) (norm_nonneg _)

theorem exhausted {a : ℝ} (ha : 0 < a) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, {u | a ≤ ‖u‖} ⊆ (B.rescaled hS).source := by
  filter_upwards [eventually_gt_atTop (2*B.R/a)] with S hs hS
  rw [B.rescaled_source hS]
  intro u hu
  exact lt_of_lt_of_le ((div_lt_iff₀ hS).mpr (by
    rw [mul_comm a]
    exact (div_lt_iff₀ ha).mp hs)) hu

end FlatExterior

end StationaryEnds.RiemannianAppendix
