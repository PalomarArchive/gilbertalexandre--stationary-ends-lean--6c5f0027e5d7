module

public import StationaryEnds.RiemannianAppendix.BlowdownAssembly

/-!
# The round unit link with its intrinsic angular metric

The model uses the great-circle distance.
Concavity of sine gives the length estimate for latitude circles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open InnerProductGeometry

/-- The Euclidean unit link equipped with spherical distance. -/
@[ext]
structure Round where
  val : E3
  unit : ‖val‖ = 1

namespace Round

lemma ne (x : Round) : x.val ≠ 0 := norm_pos_iff.mp (by rw [x.unit]; exact one_pos)

instance : MetricSpace Round where
  dist x y := angle x.val y.val
  dist_self x := angle_self x.ne
  dist_comm x y := angle_comm x.val y.val
  dist_triangle x y z := angle_le_angle_add_angle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨_,r,hr,he⟩ := angle_eq_zero_iff.mp h
    have h1 := y.unit
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,x.unit,mul_one] at h1
    rw [h1,one_smul] at he
    exact Round.ext he.symm

instance : MeasurableSpace Round := borel _
instance : BorelSpace Round := ⟨rfl⟩

lemma dist_eq (x y : Round) : dist x y = arccos ⟪x.val,y.val⟫ := by
  change angle x.val y.val = _
  simp [angle,x.unit,y.unit]

lemma cos_dist (x y : Round) : cos (dist x y) = ⟪x.val,y.val⟫ := by
  change cos (angle x.val y.val) = _
  rw [cos_angle,x.unit,y.unit,one_mul,div_one]

private lemma cos_double (x : ℝ) : cos (2*x) = 1 - 2 * sin x ^ 2 := by
  rw [cos_two_mul']
  linear_combination sin_sq_add_cos_sq x

lemma chord_le (x y : Round) : dist x.val y.val ≤ dist x y := by
  rw [dist_eq_norm_sub]
  have h : 0 ≤ dist x y / 2 := by positivity
  have hsin : |sin (dist x y / 2)| ≤ dist x y / 2 :=
    Real.abs_sin_le_abs.trans (abs_of_nonneg h).le
  have he := cos_double (dist x y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero,cos_dist] at he
  have hn := norm_sub_sq_real x.val y.val
  rw [x.unit,y.unit] at hn
  have hs : sin (dist x y / 2)^2 ≤ (dist x y / 2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith [norm_nonneg (x.val - y.val),dist_nonneg (x:=x) (y:=y)]

lemma continuous_val : Continuous Round.val := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul] using chord_le x y

lemma tendsto_round {α : Type*} {l : Filter α} {f : α → Round} {x : Round}
    (h : Tendsto (fun a => (f a).val) l (𝓝 x.val)) : Tendsto f l (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq]
  have he : arccos ⟪x.val,x.val⟫ = 0 := (dist_eq x x).symm.trans (dist_self x)
  rw [← he]
  exact (continuous_arccos.tendsto _).comp (h.inner tendsto_const_nhds)

lemma continuous_round {α : Type*} [TopologicalSpace α] {f : α → Round}
    (h : Continuous (fun a => (f a).val)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_round h.continuousAt

def exp (θ φ : ℝ) : Round := ⟨sph 1 θ φ,norm_sph one_pos θ φ⟩

lemma continuous_exp (φ : ℝ) : Continuous (fun θ => exp θ φ) := by
  apply continuous_round
  change Continuous fun θ => sph 1 θ φ
  unfold sph sv
  fun_prop

lemma dist_north {θ : ℝ} (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    dist (exp θ φ) (exp 0 0) = θ := by
  rw [dist_eq]
  simpa [exp,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,sph,sv]
    using arccos_cos hθ.1 hθ.2

lemma cos_latitude (θ φ ψ : ℝ) :
    cos (dist (exp θ φ) (exp θ ψ)) =
      (sin θ)^2 * cos (φ-ψ) + (cos θ)^2 := by
  rw [cos_dist]
  simp [exp,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,sph,sv,cos_sub]
  ring

lemma dist_width {θ φ ψ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    dist (exp θ φ) (exp θ ψ) ≤ sin θ * |φ - ψ| := by
  let u := |φ - ψ| / 2
  have hu : u ∈ Icc 0 π := by
    refine ⟨by unfold u; positivity,?_⟩
    unfold u
    rw [div_le_iff₀ two_pos,abs_le]
    constructor <;> linarith [hφ.1,hφ.2,hψ.1,hψ.2]
  have ha := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs : sin θ * sin u ≤ sin (sin θ * u) := by
    simpa using strictConcaveOn_sin_Icc.concaveOn.2 hu
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ha.le (sub_nonneg.mpr (sin_le_one θ)) (by ring)
  have hs2 := pow_le_pow_left₀
    (mul_nonneg ha.le (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)) hs 2
  have hed : cos (φ - ψ) = 1 - 2 * sin u ^ 2 := by
    rw [← cos_double,show 2 * u = |φ - ψ| by unfold u; ring,cos_abs]
  have he : cos (sin θ * |φ - ψ|) ≤ cos (dist (exp θ φ) (exp θ ψ)) := by
    rw [cos_latitude,hed,show sin θ * |φ - ψ| = 2 * (sin θ * u) by unfold u; ring,cos_double]
    linear_combination 2 * hs2 - sin_sq_add_cos_sq θ
  exact le_of_not_gt fun h =>
    (cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (angle_le_pi (exp θ φ).val (exp θ ψ).val) h).not_ge he

/-- Polar data with meridians reaching their first cut at distance `π`. -/
def link : PolarLink Round (fun _ => 1) where
  north := exp 0 0
  exp := exp
  start := by intro φ; apply Round.ext; simp [exp,sph]
  cut := fun _ => π
  cut_cont := continuous_const
  cut_pos := fun _ => pi_pos
  J := fun _ => sin
  J' := fun _ => cos
  init := fun _ => ⟨sin_zero,cos_zero⟩
  pos := fun _ _ h h' => sin_pos_of_pos_of_lt_pi h h'
  jacobi := fun _ t _ _ => ⟨hasDerivAt_sin _,by simpa using hasDerivAt_cos t⟩
  genus := 0
  gauss_bonnet := by
    simp [integral_sin,intervalIntegral.integral_const]
    ring

theorem minimizing : link.Minimizing where
  radial := fun φ _ _ ht => dist_north ht φ
  exp_cont := fun φ _ => (continuous_exp φ).continuousOn
  direction := by
    intro t φ ψ hc hs
    apply Round.ext
    simp only [link,exp,sph,hc,hs]
  unique := by
    intro φ hφ ψ hψ t ht hπ _ he
    have h := sin_pos_of_pos_of_lt_pi ht (show t < π from hπ)
    have h₁ := congrArg (fun x : Round => x.val 0) he
    have h₂ := congrArg (fun x : Round => x.val 1) he
    simp only [link,exp,sph,sv_apply_zero,sv_apply_one,one_mul] at h₁ h₂
    exact ⟨mul_left_cancel₀ h.ne' h₁,mul_left_cancel₀ h.ne' h₂⟩
  onto := by
    intro y
    obtain ⟨θ,hθ,φ,hφ,he⟩ := spherical_representation y.val (by rw [y.unit]; exact one_pos)
    rw [y.unit] at he
    exact ⟨φ,hφ,θ,hθ,Round.ext he.symm⟩
  length := by
    intro t ht hπ B hB φ hφ ψ hψ
    exact (dist_width ⟨ht,hπ φ hφ⟩ hφ hψ).trans (mul_le_mul_of_nonneg_right (hB φ hφ)
      (abs_nonneg _))

lemma radial_point (x : E3) : ‖x‖ • (link.point x).val = x := by
  by_cases hx : x = 0
  · simp [hx]
  have hr := norm_pos_iff.mpr hx
  obtain ⟨θ,hθ,φ,hφ,he⟩ := spherical_representation x hr
  have hp := congrArg link.point he
  rw [minimizing.point_sph (fun _ => rfl) hr hθ hφ] at hp
  rw [hp]
  refine Eq.trans ?_ he.symm
  change ‖x‖ • sph 1 θ φ = sph ‖x‖ θ φ
  ext i
  fin_cases i <;> simp [sph,sv]

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
