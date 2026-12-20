module

public import StationaryEnds.RiemannianAppendix.BlowdownRotation

/-!
# Polar transition at any point of the round link

A polar exponential at one unit vector gives a nonsingular coordinate
map on a full three-dimensional disk, including either pole.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

def radius : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).comp split.toContinuousLinearMap

def angularPart : E3 →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp split.toContinuousLinearMap

def chart (x : Round) (u : E3) : E3 := (1 + radius u) • rotate x (angularPart u)

lemma chart_smooth (x : Round) (k : ℕ∞ω) : ContDiff ℝ k (chart x) :=
  (contDiff_const.add radius.contDiff).smul ((rotate_smooth x k).comp angularPart.contDiff)

lemma chart_zero (x : Round) : chart x 0 = x.val := by simp [chart,rotate_zero]

lemma decomposition (x : Round) (u : E3) :
    frameAt x u = radius u • x.val + tangent x (angularPart u) := by
  rw [← frame_pole x]
  change frameAt x u = (split u).1 • frameAt x pole + frameAt x (split.symm (0,(split u).2))
  rw [← map_smul,← map_add]
  congr 1
  apply split.injective
  simp [pole]

lemma chart_deriv (x : Round) :
    HasFDerivAt (chart x) (frameAt x).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
  have h : HasFDerivAt (rotate x) (tangent x) (angularPart 0) := by
    rw [map_zero]; exact rotate_deriv x
  have h₁ := radius.hasFDerivAt (x := 0) |>.const_add 1
  have h₂ := h.comp 0 angularPart.hasFDerivAt
  convert h₁.smul h₂ using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [decomposition,rotate_zero,add_comm]

lemma norm_chart (x : Round) {u : E3} (h : 0 < 1 + radius u) :
    ‖chart x u‖ = 1 + radius u := by
  rw [chart,norm_smul_of_nonneg h.le,rotate_unit,mul_one]

def invChart (x : Round) : E3 → E3 :=
  (chart_smooth x ω).contDiffAt.localInverse (chart_deriv x) (by simp)

lemma chart_left (x : Round) : ∀ᶠ u in 𝓝 (0:E3), invChart x (chart x u) = u :=
  ((chart_smooth x ω).contDiffAt.hasStrictFDerivAt (chart_deriv x)
    (by simp)).eventually_left_inverse

lemma inv_origin (x : Round) : invChart x x.val = 0 := by
  simpa only [chart_zero] using (chart_left x).self_of_nhds

lemma inv_smooth (x : Round) : ContDiffAt ℝ ω (invChart x) x.val := by
  rw [← chart_zero x]
  exact (chart_smooth x ω).contDiffAt.to_localInverse (chart_deriv x) (by simp)

lemma chart_right (x : Round) :
    ∀ᶠ z in 𝓝 x.val, chart x (invChart x z) = z ∧ 0 < 1 + radius (invChart x z) ∧
      ‖angularPart (invChart x z)‖ ≤ π := by
  have h : Tendsto (invChart x) (𝓝 x.val) (𝓝 0) :=
    (inv_origin x) ▸ (inv_smooth x).continuousAt.tendsto
  have hr : ∀ᶠ z in 𝓝 x.val, chart x (invChart x z) = z := by
    rw [← chart_zero x]
    exact ((chart_smooth x ω).contDiffAt.hasStrictFDerivAt (chart_deriv x)
      (by simp)).eventually_right_inverse
  filter_upwards [hr,(radius.continuous.continuousAt.tendsto.comp h).eventually
    (lt_mem_nhds (a := -1) (by simp)),
    (angularPart.continuous.continuousAt.tendsto.comp h).norm.eventually
    (ge_mem_nhds (a := π) (by simpa using pi_pos))] with z hz hv hw
  exact ⟨hz,by linarith [(show -1 < radius (invChart x z) from hv)],hw⟩

lemma disk_inverse (x : Round) :
    ∀ᶠ z in 𝓝 x, normalDisk x (angularPart (invChart x z.val)) = z ∧
      dist z x = ‖angularPart (invChart x z.val)‖ := by
  filter_upwards [continuous_val.continuousAt.tendsto.eventually (chart_right x)]
    with z hz
  obtain ⟨he,hp,hd⟩ := hz
  have he' := norm_chart x hp
  rw [he,z.unit] at he'
  rw [chart,← he',one_smul] at he
  have hv : normalDisk x (angularPart (invChart x z.val)) = z := Round.ext he
  exact ⟨hv,by simpa only [hv] using dist_disk x _ hd⟩

lemma disk_balls (x : Round) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), normalDisk x '' closedBall 0 d = closedBall x d := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (disk_inverse x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr pi_pos))]
    with d hd
  rw [lt_min_iff] at hd
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hw
    exact mem_closedBall.mpr ((dist_disk x w (hw.trans hd.2.le)).le.trans hw)
  · intro hz
    obtain ⟨hv,he⟩ := h (closedBall_subset_closedBall hd.1.le hz)
    refine ⟨_,?_,hv⟩
    rwa [mem_closedBall,dist_zero_right,← he,← mem_closedBall]

lemma development {z : E3} (hz : z ∈ model) :
    ∃ a : E3 → E3, a z = 0 ∧ (∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ a u) ∧
      ∀ᶠ u in 𝓝 z, (‖u‖,link.point u) = normalMap ‖z‖ (normalDisk (link.point z)) (a u) := by
  let x := link.point z
  let f := fun u : E3 => ‖z‖⁻¹ • u
  let a := invChart x ∘ f
  have h0 := band_pos hz
  have hc : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have he : f z = x.val := (point_val z h0).symm
  have hlim : Tendsto f (𝓝 z) (𝓝 x.val) := he ▸ hc.continuous.continuousAt.tendsto
  refine ⟨a,by rw [show a z = invChart x (f z) from rfl,he,inv_origin],?_,?_⟩
  · filter_upwards [hlim.eventually ((inv_smooth x).eventually (by simp))] with u hu
    exact (hu.of_le (show (∞:ℕ∞ω) ≤ ω by exact le_top)).comp u hc.contDiffAt
  filter_upwards [hlim.eventually (chart_right x)] with u hu
  have hv : (‖z‖ * (1+radius (a u))) • (normalDisk x (angularPart (a u))).val = u := by
    rw [mul_smul]
    change ‖z‖ • chart x (a u) = u
    rw [show chart x (a u) = f u from hu.1]
    exact smul_inv_smul₀ h0.ne' u
  have hp : 0 < ‖z‖ * (1+radius (a u)) := mul_pos h0 hu.2.1
  have hn := congrArg norm hv
  rw [norm_smul_of_nonneg hp.le,(normalDisk _ _).unit,mul_one] at hn
  have hq := point_smul (normalDisk x (angularPart (a u))) hp
  rw [hv] at hq
  exact Prod.ext hn.symm hq

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
