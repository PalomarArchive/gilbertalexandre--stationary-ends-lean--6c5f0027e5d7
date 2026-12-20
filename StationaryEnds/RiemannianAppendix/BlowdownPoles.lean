module

public import StationaryEnds.RiemannianAppendix.BlowdownCircle

/-!
# Initial directions at both endpoints of the meridians

Short minimizing segments from a pole are radial in centered normal
coordinates. The circumference estimate and the metric differential at
the center identify the entire circle of directions at each pole.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- Distance from the north pole, given distance from either pole. -/
def colatitude (south : Bool) (r : ℝ) : ℝ := if south then π-r else r

lemma colatitude_inv (s : Bool) (r : ℝ) : colatitude s (colatitude s r) = r := by
  cases s <;> simp [colatitude]

lemma colatitude_mem (s : Bool) {r : ℝ} (h : r ∈ Icc 0 π) :
    colatitude s r ∈ Icc 0 π := by
  cases s
  · exact h
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma colatitude_pos (s : Bool) {r : ℝ} (h : r ∈ Ioo 0 π) :
    colatitude s r ∈ Ioo 0 π := by
  cases s
  · exact h
  exact ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

lemma colatitude_sin (s : Bool) (r : ℝ) : sin (colatitude s r) = sin r := by
  cases s <;> simp [colatitude]

lemma colatitude_width (s : Bool) (r t : ℝ) :
    |colatitude s r-colatitude s t| = |r-t| := by
  cases s <;> simp [colatitude,abs_sub_comm]

variable {Y : Type*} [MetricSpace Y] {K : Y → ℝ}
  {L : PolarLink Y K} {e : Y → Plane → Y}

/-- The distance in normal coordinates has its Euclidean first variation.
Minimizing segments from the center are straight in those coordinates. -/
structure GeodesicDisk (e : Plane → Y) (y : Y) : Prop where
  segments : ∃ d > (0:ℝ), d < π ∧ ∀ γ : ℝ → Y, γ 0 = y →
    (∀ r ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (γ r) (γ t) = |r-t|) →
    ∃ v : Plane, ‖v‖ = 1 ∧ ∀ r ∈ Icc 0 d, γ r = e (r • v)
  initial : ∀ v w : Plane,
    Tendsto (fun r : ℝ => dist (e (r • v)) (e (r • w)) / r)
      (𝓝[>] 0) (𝓝 ‖v-w‖)

/-- Smoothness of the angular exponential, expressed in a normal chart
at its image. The last two slots are increments to colatitude and azimuth. -/
structure PolarAtlas (L : PolarLink Y K) (e : Y → Plane → Y) : Prop where
  normal : ∀ y, GeodesicDisk (e y) y
  smooth : ∀ θ φ : ℝ, ∃ c : E3 → Plane, c 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : E3), ContDiffAt ℝ ∞ c z ∧
      L.exp (θ + z 1) (φ + z 2) = e (L.exp θ φ) (c z)

def endPoint (L : PolarLink Y K) (s : Bool) := L.exp (colatitude s 0) 0

lemma exp_endpoint (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    (s : Bool) {φ : ℝ} (hφ : φ ∈ azimuths) :
    L.exp (colatitude s 0) φ = endPoint L s := by
  cases s
  · exact (L.start φ).trans (L.start 0).symm
  simpa only [endPoint,colatitude,ite_true,sub_zero] using
    hm.antipode hK hφ azimuth_zero

lemma meridian_dist (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (s : Bool) {φ r t : ℝ} (hφ : φ ∈ azimuths)
    (hr : r ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    dist (L.exp (colatitude s r) φ) (L.exp (colatitude s t) φ) = |r-t| := by
  rw [ha.meridian φ hφ _ (by rw [L.cut_eq_pi hK hφ]; exact colatitude_mem s ht)
    _ (by rw [L.cut_eq_pi hK hφ]; exact colatitude_mem s hr),colatitude_width]

lemma meridian_center (hm : L.Minimizing) (ha : L.ArcLength) (hK : ∀ y, K y = 1)
    (s : Bool) {φ θ : ℝ} (hφ : φ ∈ azimuths) (hθ : θ ∈ Icc 0 π) :
    dist (L.exp θ φ) (endPoint L s) = colatitude s θ := by
  have h := meridian_dist ha hK s hφ (colatitude_mem s hθ) (left_mem_Icc.mpr pi_pos.le)
  rwa [colatitude_inv,exp_endpoint hm hK _ hφ,sub_zero,
    abs_of_nonneg (colatitude_mem s hθ).1] at h

/-- The unit vectors selected by reversing the meridians at an endpoint. -/
structure Fan (L : PolarLink Y K) (e : Y → Plane → Y) (s : Bool) where
  d : ℝ
  pos : 0 < d
  small : d < π
  u : ℝ → Plane
  unit : ∀ φ ∈ azimuths, ‖u φ‖ = 1
  eqn : ∀ φ ∈ azimuths, ∀ r ∈ Icc 0 d,
    L.exp (colatitude s r) φ = e (endPoint L s) (r • u φ)

def PolarAtlas.fan (h : PolarAtlas L e) (hm : L.Minimizing) (ha : L.ArcLength)
    (hK : ∀ y, K y = 1) (s : Bool) : Fan L e s := by
  classical
  let g := (h.normal (endPoint L s)).segments
  let d := g.choose
  have hd : 0 < d := g.choose_spec.1
  have hd' : d < π := g.choose_spec.2.1
  have hh (φ : ℝ) (hφ : φ ∈ azimuths) := g.choose_spec.2.2
    (fun r => L.exp (colatitude s r) φ) (exp_endpoint hm hK s hφ)
    (fun _ hr _ ht => meridian_dist ha hK s hφ
      (Icc_subset_Icc le_rfl hd'.le hr) (Icc_subset_Icc le_rfl hd'.le ht))
  refine ⟨d,hd,hd',fun φ => if hφ : φ ∈ azimuths then (hh φ hφ).choose else 0,?_,?_⟩
  · intro φ hφ
    rw [dite_eq_left hφ]
    exact (hh φ hφ).choose_spec.1
  intro φ hφ r hr
  rw [dite_eq_left hφ]
  exact (hh φ hφ).choose_spec.2 r hr

namespace Fan

variable {s : Bool} (A : Fan L e s)

lemma chord (h : PolarAtlas L e) (hm : L.Minimizing) (hK : ∀ y, K y = 1)
    {φ ψ : ℝ} (hφ : φ ∈ azimuths) (hψ : ψ ∈ azimuths) :
    ‖A.u φ-A.u ψ‖ ≤ |φ-ψ| := by
  apply le_of_tendsto ((h.normal _).initial (A.u φ) (A.u ψ))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds A.pos)] with r hr hd
  change 0 < r at hr
  rw [← A.eqn _ hφ _ ⟨hr.le,hd.le⟩, ← A.eqn _ hψ _ ⟨hr.le,hd.le⟩,div_le_iff₀ hr,mul_comm]
  have hc := colatitude_pos s (show r ∈ Ioo 0 π from ⟨hr,hd.trans A.small⟩)
  have hl (a : ℝ) (ha : a ∈ azimuths) : colatitude s r < L.cut a := by
    rw [L.cut_eq_pi hK ha]; exact hc.2
  apply hm.length _ hc.1 hl r _ _ hφ _ hψ
  intro a ha
  rw [L.sine hK hc.1.le (hl _ ha),colatitude_sin]
  exact sin_le hr.le

theorem trace (h : PolarAtlas L e) (hm : L.Minimizing) (ha : L.ArcLength)
    (hK : ∀ y, K y = 1)
    (hin : ∃ r > 0, InjOn (e (endPoint L s)) (closedBall (0:Plane) r))
    (hd : ∀ᶠ w in 𝓝 (0:Plane), dist (e (endPoint L s) w) (endPoint L s) = ‖w‖) :
    CircleTrace A.u := by
  obtain ⟨r₀,hr₀,hi⟩ := hin
  obtain ⟨r₁,hr₁,he⟩ := nhds_basis_closedBall.mem_iff.mp hd
  let r := min A.d (min r₀ r₁)
  have hr : 0 < r := lt_min A.pos (lt_min hr₀ hr₁)
  have hrd : r ∈ Icc 0 A.d := ⟨hr.le,min_le_left _ _⟩
  have hh (v : Plane) (hv : ‖v‖ = 1) :
      r • v ∈ closedBall (0:Plane) r₀ ∧
      dist (e (endPoint L s) (r • v)) (endPoint L s) = r := by
    have hn : ‖r • v‖ = r := by rw [norm_smul_of_nonneg hr.le,hv,mul_one]
    have h₁ : r ≤ r₀ ∧ r ≤ r₁ := le_min_iff.mp (min_le_right _ _)
    refine ⟨by rw [mem_closedBall,dist_zero_right,hn]; exact h₁.1,
      (he (by rw [mem_closedBall,dist_zero_right,hn]; exact h₁.2)).trans hn⟩
  have cancel {x y : Plane} (hh : r • x = r • y) : x = y := by
    simpa only [inv_smul_smul₀ hr.ne'] using congrArg (fun w : Plane => r⁻¹ • w) hh
  refine ⟨A.unit,?_,fun _ hφ _ hψ => A.chord h hm hK hφ hψ,?_⟩
  · have hz : L.exp (colatitude s r) 0 = L.exp (colatitude s r) (2*π) :=
      hm.direction _ _ _ (by simp) (by simp)
    rw [A.eqn _ azimuth_zero _ hrd,A.eqn _ azimuth_full _ hrd] at hz
    have h₁ := hi (hh _ (A.unit _ azimuth_zero)).1 (hh _ (A.unit _ azimuth_full)).1 hz
    exact cancel h₁
  intro v hv
  obtain ⟨φ,hφ,θ,hθ,hf⟩ := hm.onto (e (endPoint L s) (r • v))
  rw [L.cut_eq_pi hK hφ] at hθ
  have h₁ := meridian_center hm ha hK s hφ hθ
  rw [hf,(hh _ hv).2] at h₁
  have ht : colatitude s r = θ := by rw [h₁,colatitude_inv]
  have hg := A.eqn _ hφ _ hrd
  rw [ht,hf] at hg
  have h₂ := hi (hh _ (A.unit _ hφ)).1 (hh _ hv).1 hg.symm
  exact ⟨φ,hφ,cancel h₂⟩

end Fan

end StationaryEnds.RiemannianAppendix.Blowdown
