module

public import StationaryEnds.RiemannianAppendix.BlowdownRound
public import StationaryEnds.RiemannianAppendix.BlowdownAngles

/-!
# A nondegenerate Einstein–Ernst model on the round cylinder

The volume is the image of Lebesgue measure on an open Euclidean
annulus. The limiting polar functions and the Jacobi fields here give
all the hypotheses used by the rigidity argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

lemma point_val (x : E3) (hx : 0 < ‖x‖) :
    (link.point x).val = ‖x‖⁻¹ • x := by
  have he := congrArg (fun z : E3 => ‖x‖⁻¹ • z) (radial_point x)
  simpa only [inv_smul_smul₀ hx.ne'] using he

lemma point_smul (x : Round) {t : ℝ} (ht : 0 < t) : link.point (t • x.val) = x := by
  have he : ‖t • x.val‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,x.unit,mul_one]
  apply Round.ext
  rw [point_val _ (by rwa [he]), he,inv_smul_smul₀ ht.ne']

lemma continuous_point {A : Type*} [TopologicalSpace A] {f : A → E3}
    (hf : Continuous f) (hp : ∀ a, 0 < ‖f a‖) :
    Continuous (fun a => link.point (f a)) := by
  apply continuous_round
  simp only [point_val _ (hp _)]
  exact (hf.norm.inv₀ (fun a => (hp a).ne')).smul hf

instance : CompactSpace Round := by
  let s : Set E3 := sphere 0 1
  let : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have h : Continuous (fun x : s => link.point x) := by
    apply continuous_point continuous_subtype_val
    intro x
    have hx : dist (x : E3) 0 = 1 := x.property
    rw [dist_zero_right] at hx
    rw [hx]
    exact one_pos
  apply isCompact_univ_iff.mp
  have he : Set.range (fun x : s => link.point x) = univ := by
    refine eq_univ_of_forall fun x => ?_
    refine ⟨⟨x.val,show dist x.val 0 = 1 by rw [dist_zero_right,x.unit]⟩,?_⟩
    simpa using point_smul x one_pos
  exact he ▸ isCompact_range h

def polar (x : model) : band × Round := (⟨‖(x:E3)‖,x.property⟩,link.point x)

lemma continuous_polar : Continuous polar :=
  (continuous_subtype_val.norm.subtype_mk _).prodMk
    (continuous_point continuous_subtype_val (fun x => band_pos x.property))

lemma surjective_polar : Function.Surjective polar := by
  rintro ⟨t,x⟩
  have ht := band_pos t.property
  have he : ‖(t:ℝ) • x.val‖ = (t:ℝ) := by rw [norm_smul_of_nonneg ht.le,x.unit,mul_one]
  have hx : (t:ℝ) • x.val ∈ model := show ‖(t:ℝ) • x.val‖ ∈ band by rw [he]; exact t.property
  exact ⟨⟨_,hx⟩,Prod.ext (Subtype.ext he) (point_smul x ht)⟩

def ν : Measure (band × Round) :=
  Measure.map polar ((volume : Measure E3).comap (Subtype.val : model → E3))

lemma open_pos : ν.IsOpenPosMeasure := by
  have := Measure.IsOpenPosMeasure.comap volume model_open.isOpenEmbedding_subtypeVal
  exact continuous_polar.isOpenPosMeasure_map surjective_polar

def ray : RadialJacobi where
  J t := t ^ 2
  a t := t⁻¹
  b _ := 0
  c t := t⁻¹
  κ₁ _ := 0
  κ₂ _ := 0
  positive _ ht := pow_pos (band_pos ht) 2
  area t ht := by
    have h := band_pos ht
    convert (hasDerivAt_id' t).pow 2 using 1
    field_simp
    ring
  riccati₁ t ht := by
    convert (hasDerivAt_id' t).inv (band_pos ht).ne' using 1
    field_simp
    ring
  riccati₂ t ht := by
    convert (hasDerivAt_id' t).inv (band_pos ht).ne' using 1
    field_simp
    ring
  ric _ _ := by norm_num

def cylinder : ErnstBand Round where
  ν := ν
  D _ := ray
  V _ _ := 1
  W _ _ := 0
  dV _ := 0
  dW _ := 0
  K _ := 1

theorem equations : cylinder.Equations where
  open_pos := open_pos
  positive _ := one_pos
  cv := continuous_const
  ce := by simp [cylinder]; exact continuous_const
  along t _ _ := ⟨hasDerivAt_const t 1,hasDerivAt_const t 0⟩
  radial _ _ := by simp [cylinder,ray,ErnstBand.ricci]
  weak := by
    intro χ _ _ _ ψ ψ' _ _
    have he : cylinder.testDensity χ ψ ψ' = fun _ => 0 := by
      funext p
      simp [ErnstBand.testDensity,cylinder]
    rw [he]
    simp
  gauss _ := by norm_num [cylinder,ray,ErnstBand.ricci]

lemma meridian {θ t : ℝ} (hθ : θ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) (φ : ℝ) :
    dist (exp t φ) (exp θ φ) = |t-θ| := by
  rw [dist_eq]
  have he : ⟪(exp t φ).val,(exp θ φ).val⟫ = cos |t-θ| := by
    rw [cos_abs,cos_sub]
    simp [exp,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,sph,sv]
    linear_combination sin t * sin θ * sin_sq_add_cos_sq φ
  rw [he,arccos_cos (abs_nonneg _) (abs_le.mpr (by
    constructor <;> linarith [hθ.1,hθ.2,ht.1,ht.2]))]

private lemma sinc_prod (t : ℝ) : t * sinc t = sin t := by
  by_cases h : t = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

lemma latitude {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    Tendsto (fun z : ℝ => dist (exp θ (φ+z)) (exp θ φ) / |z|) (𝓝[≠] 0)
      (𝓝 (sin θ)) := by
  let d (z : ℝ) := dist (exp θ (φ+z)) (exp θ φ)
  have hc : Continuous d := by
    apply Continuous.dist _ continuous_const
    apply continuous_round
    change Continuous fun z : ℝ => sph 1 θ (φ+z)
    unfold sph sv
    fun_prop
  have hlim : Tendsto (fun z => sin θ * sinc (|z|/2) / sinc (d z/2)) (𝓝[≠] 0)
      (𝓝 (sin θ)) := by
    have h0 : sinc (d 0 / 2) = 1 := by simp [d]
    have h : ContinuousAt (fun z => sin θ * sinc (|z|/2) / sinc (d z/2)) 0 := by
      fun_prop (disch := simp [h0])
    simpa only [abs_zero,zero_div,sinc_zero,mul_one,h0,div_one] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  apply hlim.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos),eventually_mem_nhdsWithin] with z hz hn
  change z ≠ 0 at hn
  have hd : d z ≤ π := by unfold d; rw [dist_eq]; exact arccos_le_pi _
  have hd' : 0 ≤ d z := dist_nonneg
  have hd'' : 0 < sinc (d z / 2) := sinc_pos (by rw [abs_of_nonneg (by positivity)]; linarith [pi_pos])
  have hs : sin (d z / 2) = sin θ * sin (|z| / 2) := by
    have hsq : sin (d z / 2)^2 = (sin θ * sin (|z| / 2))^2 := by
      rw [mul_pow,sin_sq_eq_half_sub,sin_sq_eq_half_sub (|z| / 2),
        mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,cos_abs]
      unfold d
      rw [cos_latitude,add_sub_cancel_left]
      linear_combination -(1/2) * sin_sq_add_cos_sq θ
    have hz' := abs_lt.mpr (show -π < z ∧ z < π from hz)
    exact (sq_eq_sq₀ (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]))
      (mul_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
        (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])))).mp hsq
  change _ = d z / |z|
  rw [div_eq_div_iff hd''.ne' (abs_ne_zero.mpr hn)]
  rw [← sinc_prod (d z / 2),← sinc_prod (|z| / 2)] at hs
  linarith

theorem arc : link.ArcLength where
  meridian φ _ _ hθ _ ht := meridian hθ ht φ
  azimuthal φ _ _ hθ := latitude hθ φ

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
