module

public import StationaryEnds.MetricGradient

/-!
# The eikonal equation characterizes squared geodesic distance

The lower comparison integrates smooth regularizations √(F + ε) along paths.
For the reverse inequality we maximize d − λ√F over a compact sublevel set,
where d is intrinsic distance and λ > 1. Any maximizer away from the origin
can be improved by a short step along the descending metric gradient.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix Unrestricted

noncomputable section

variable {g H : Point → Mat} {K : Set Point} {x : Point} {F : Point → ℝ}

namespace Patch

theorem sqrt_le_distance (P : Patch g H K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ F y) (hz : F 0 = 0)
    (hn : ∀ y ∈ K, 0 ≤ F y) (he : ∀ y ∈ K, energy F H y = 4 * F y) (hx : x ∈ K) :
    √(F x) ≤ distance g K x := by
  have hreg (ε : ℝ) (hε : 0 < ε) : √(F x + ε) - √(F 0 + ε) ≤ distance g K x := by
    have hpos (y) (hy : y ∈ K) := add_pos_of_nonneg_of_pos (hn _ hy) hε
    refine P.sub_le_distance (f := fun y => √(F y + ε))
      (fun y hy => ((hf y hy).add_const ε).sqrt (hpos y hy).ne') ?_ hx
    intro y hy
    apply slope (P.positive y hy) (P.inv y hy) (P.symm y hy)
    rw [energy_sqrt ((hf y hy).add_const ε) (hpos y hy)]
    have h : energy (fun z => F z + ε) H y = energy F H y := by
      simp only [energy, pd, fderiv_add_const]
    rw [h, he y hy]
    exact (div_le_one (by linarith [hpos y hy])).mpr (by linarith)
  have hlim : Tendsto (fun ε => √(F x + ε) - √(F 0 + ε)) (𝓝[>] 0) (𝓝 (√(F x))) := by
    have h : Continuous (fun ε => √(F x + ε) - √(F 0 + ε)) := by fun_prop
    simpa [hz] using h.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε h => hreg ε h)

theorem distance_le_sqrt_aux (P : Patch g H K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ F y) (hz : F 0 = 0)
    (hp : ∀ y ∈ K, y ≠ 0 → 0 < F y) (he : ∀ y ∈ K, energy F H y = 4 * F y)
    (hx : x ∈ K) (hs : ∀ y ∈ K, √(F y) ≤ √(F x) → y ∈ interior K)
    {a : ℝ} (ha : 1 < a) : distance g K x ≤ a * √(F x) := by
  let f (y : Point) := a * √(F y)
  let A := K ∩ (fun y => √(F y)) ⁻¹' Iic (√(F x))
  have hc : ContinuousOn (fun y => √(F y)) K :=
    (show ContinuousOn F K from fun y hy => (hf _ hy).continuousAt.continuousWithinAt).sqrt
  have hA : IsCompact A :=
    P.compact.of_isClosed_subset (hc.preimage_isClosed_of_isClosed P.compact.isClosed
      isClosed_Iic) inter_subset_left
  have hxA : x ∈ A := ⟨hx, le_rfl⟩
  have hfc : ContinuousOn (fun y => distance g K y - f y) A :=
    (P.distance_continuous.sub (continuousOn_const.mul hc)).mono inter_subset_left
  obtain ⟨y, hy, hmax⟩ := hA.exists_isMaxOn ⟨x, hxA⟩ hfc
  by_cases hy0 : y = 0
  · have h := hmax hxA
    subst y
    simpa [f, P.distance_zero, hz] using h
  have hyK := hy.1
  have hp' := hp y hyK hy0
  have hd := (hf y hyK).sqrt hp'.ne'
  let u := fun z => √(F z)
  let v := -gradient u H y
  have hu : energy u H y = 1 := by
    rw [energy_sqrt (hf y hyK) hp', he y hyK, div_self (by positivity)]
  have hv : fderiv ℝ f y v + speed g y v < 0 := by
    change fderiv ℝ (fun z => a * u z) y (-gradient u H y) + speed g y (-gradient u H y) < 0
    rw [fderiv_const_mul hd, _root_.smul_apply, smul_eq_mul, d_grad,
      speed_grad_sq (P.inv y hyK), hu, Real.sqrt_one]
    linarith
  obtain ⟨z, hzK, _, hlt, hgt⟩ :=
    P.improve univ_mem (hs y hyK hy.2) (hd.const_mul a) hv
  have hzA : z ∈ A := ⟨hzK, (lt_of_mul_lt_mul_left hlt (by linarith : 0 ≤ a)).le.trans hy.2⟩
  exact (hgt.not_ge (hmax hzA)).elim

private theorem sublevel (P : Patch g H K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ F y) (hz : F 0 = 0)
    (hp : ∀ y ∈ K, y ≠ 0 → 0 < F y) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ y ∈ K, √(F y) ≤ √(F x) → y ∈ interior K := by
  let A := K ∩ (interior K)ᶜ
  by_cases hA : A.Nonempty
  · have hk : IsCompact A := P.compact.inter_right isOpen_interior.isClosed_compl
    have hc : ContinuousOn (fun y => √(F y)) K :=
      (show ContinuousOn F K from fun y hy => (hf _ hy).continuousAt.continuousWithinAt).sqrt
    obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn hA (hc.mono inter_subset_left)
    have hy0 : y ≠ 0 := fun h => hy.2 (h.symm ▸ P.center)
    have hxy : √(F 0) < √(F y) := by
      rw [hz, Real.sqrt_zero]
      exact Real.sqrt_pos.mpr (hp y hy.1 hy0)
    filter_upwards [(hf 0 P.zero).continuousAt.sqrt.eventually (gt_mem_nhds hxy)] with x hx
    intro z hz h
    by_contra hnot
    exact hx.not_ge ((hmin ⟨hz, hnot⟩).trans h)
  · exact Eventually.of_forall fun _ y hy _ => by
      by_contra hnot
      exact hA ⟨y, hy, hnot⟩

/-- On a neighbourhood of an isolated zero, the smooth squared-eikonal solution
is exactly the square of the infimum of the integrated path lengths. -/
theorem squared_distance (P : Patch g H K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ F y) (hz : F 0 = 0)
    (hp : ∀ y ∈ K, y ≠ 0 → 0 < F y) (he : ∀ y ∈ K, energy F H y = 4 * F y) :
    ∀ᶠ x in 𝓝 (0 : Point), F x = distance g K x ^ 2 := by
  have hn (y) (hy : y ∈ K) : 0 ≤ F y := by
    by_cases h : y = 0
    · simp [h, hz]
    · exact (hp y hy h).le
  filter_upwards [P.sublevel hf hz hp, mem_interior_iff_mem_nhds.mp P.center] with x hs hx
  have h : distance g K x ≤ √(F x) := by
    have ht : Tendsto (fun a : ℝ => a * √(F x)) (𝓝[>] 1) (𝓝 (√(F x))) := by
      have hc : Continuous (fun a : ℝ => a * √(F x)) := by fun_prop
      simpa using hc.continuousWithinAt (s := Ioi (1 : ℝ)) (x := 1) |>.tendsto
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ ha =>
      P.distance_le_sqrt_aux hf hz hp he hx hs ha)
  rw [le_antisymm h (P.sqrt_le_distance hf hz hn he hx), Real.sq_sqrt (hn x hx)]

/-- Conversely, any sufficiently regular squared-distance germ solves the eikonal equation. -/
theorem energy_of_distance (P : Patch g H K) (hf : AnalyticAt ℝ F 0)
    (hp : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < F x)
    (he : ∀ᶠ x in 𝓝 (0 : Point), F x = distance g K x ^ 2) :
    ∀ᶠ x in 𝓝[≠] (0 : Point), energy F H x = 4 * F x := by
  have he' : (fun y => √(F y)) =ᶠ[𝓝 0] distance g K := by
    filter_upwards [he, mem_interior_iff_mem_nhds.mp P.center] with y hy hyK
    rw [hy, Real.sqrt_sq (P.nonneg hyK)]
  have h' : ∀ᶠ x in 𝓝 (0 : Point), 0 < F x → x ≠ 0 → energy F H x = 4 * F x := by
    filter_upwards [hf.eventually_analyticAt, he'.eventually_nhds, isOpen_interior.mem_nhds P.center]
      with x hx hd hi
    intro hpos hn
    have hc : ContDiffAt ℝ 2 (fun y => √(F y)) x := hx.contDiffAt.sqrt hpos.ne'
    have hh := le_antisymm (P.distance_energy_le hi (hc.differentiableAt (by norm_num)) hd)
      (P.le_distance_energy hi hn hc hd)
    rw [energy_sqrt hx.differentiableAt hpos] at hh
    exact (div_eq_one_iff_eq (by positivity)).mp hh
  filter_upwards [hp, eventually_mem_nhdsWithin, h'.filter_mono nhdsWithin_le_nhds] with x h hx hx'
  exact hx' h hx

end Patch

/-- Every sufficiently small closed chart ball has the stated local squared distance.
This germ condition makes the definition independent of the region's radius. -/
def SquaredDistance (g : Point → Mat) (F : Point → ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (0 : Point),
    F x = distance g (Metric.closedBall 0 r) x ^ 2

theorem eventually_closed_ball {P : Point → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Point) r, P x := by
  obtain ⟨ε, hε, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [(ge_mem_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr
  exact fun _ hx => hs (Metric.closedBall_subset_closedBall hr hx)

theorem patches (h0 : g 0 = 1) (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hH : ∀ i j, AnalyticAt ℝ (fun x => H x i j) 0)
    (hI : ∀ᶠ x in 𝓝 (0 : Point), g x * H x = 1 ∧ (g x)ᵀ = g x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Patch g H (Metric.closedBall 0 r) := by
  have hA : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, AnalyticAt ℝ (fun y => H y i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hH i j).eventually_analyticAt
  filter_upwards [eventually_mem_nhdsWithin, exists_region h0 hg,
    eventually_closed_ball (hI.and hA)] with r hr hR hs
  exact ⟨hR, isCompact_closedBall _ _, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr),
    fun x hx => (hs x hx).1.1, fun x hx => (hs x hx).1.2,
    fun i j x hx => ((hs x hx).2 i j).continuousAt.continuousWithinAt⟩

/-- For an analytic nonnegative germ with isolated zero the two formulations of the
radius problem are equivalent. The PDE is required only off the origin. -/
theorem squared_distance_iff (h0 : g 0 = 1) (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hH : ∀ i j, AnalyticAt ℝ (fun x => H x i j) 0)
    (hI : ∀ᶠ x in 𝓝 (0 : Point), g x * H x = 1 ∧ (g x)ᵀ = g x)
    (hf : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : ∀ i, pd i F 0 = 0)
    (hp : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < F x) :
    SquaredDistance g F ↔ ∀ᶠ x in 𝓝 (0 : Point), energy F H x = 4 * F x := by
  constructor
  · intro he
    obtain ⟨r, hP, h⟩ := ((patches h0 hg hH hI).and he).exists
    filter_upwards [eventually_nhdsWithin_iff.mp (hP.energy_of_distance hf hp h)] with x hx
    by_cases hx0 : x = 0
    · subst x; simp [energy, hd, hz]
    · exact hx hx0
  · intro he
    have h := eventually_closed_ball ((hf.eventually_analyticAt.and he).and
      (eventually_nhdsWithin_iff.mp hp))
    filter_upwards [patches h0 hg hH hI, h] with r hP hr
    exact hP.squared_distance (fun y hy => (hr y hy).1.1.differentiableAt) hz
      (fun y hy => (hr y hy).2) (fun y hy => (hr y hy).1.2)

variable {Ω Q κ M J : Point → ℝ} {B : Point → Point}

def scale (κ : Point → ℝ) (x : Point) : ℝ := Real.exp (2 * κ x)

def defining (Ω κ : Point → ℝ) (x : Point) : ℝ := Real.exp (κ x) * Ω x

/-- Geometric radius condition with the covector prescribed in the initial frame. -/
def Radius (g : Point → Mat) (Ω : Point → ℝ) (v : Point) (κ : Point → ℝ) : Prop :=
  AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ (∀ y, fderiv ℝ κ 0 y = ∑ i, v i * y i) ∧
  SquaredDistance (confMetric (scale κ) g) (defining Ω κ)

theorem squared_distance_iff_eikonal
    (h0 : g 0 = 1) (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hH : ∀ i j, AnalyticAt ℝ (fun x => H x i j) 0)
    (hI : ∀ᶠ x in 𝓝 (0 : Point), g x * H x = 1 ∧ (g x)ᵀ = g x)
    (hf : AnalyticAt ℝ Ω 0) (hz : Ω 0 = 0) (hd : ∀ i, pd i Ω 0 = 0)
    (hp : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x)
    (hk : AnalyticAt ℝ κ 0) (hk0 : κ 0 = 0) :
    SquaredDistance (confMetric (scale κ) g) (defining Ω κ) ↔
    ∀ᶠ x in 𝓝 (0 : Point), EikonalAt Ω H κ x := by
  have hc : AnalyticAt ℝ (scale κ) 0 := (analyticAt_const.mul hk).rexp
  have he : AnalyticAt ℝ (fun x => Real.exp (κ x)) 0 := hk.rexp
  have hn (x) : scale κ x ≠ 0 := (Real.exp_pos _).ne'
  have hf' : AnalyticAt ℝ (defining Ω κ) 0 := he.mul hf
  have h0' : confMetric (scale κ) g 0 = 1 := by simp [confMetric, scale, h0, hk0]
  have hg' (i j) : AnalyticAt ℝ (fun x => confMetric (scale κ) g x i j) 0 :=
    hc.mul (hg i j)
  have hh' (i j) : AnalyticAt ℝ (fun x => confInv (scale κ) H x i j) 0 :=
    (hc.inv (hn 0)).mul (hH i j)
  have hi' : ∀ᶠ x in 𝓝 (0 : Point),
      confMetric (scale κ) g x * confInv (scale κ) H x = 1 ∧
      (confMetric (scale κ) g x)ᵀ = confMetric (scale κ) g x := by
    filter_upwards [hI] with x hx
    simp [confMetric, confInv, smul_smul,
      hx.1, hx.2, hn x]
  have hd' (i) : pd i (defining Ω κ) 0 = 0 := by
    unfold defining
    rw [pd_mul he.differentiableAt hf.differentiableAt, hz, hd]
    ring
  have hp' : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < defining Ω κ x :=
    hp.mono fun _ hx => mul_pos (Real.exp_pos _) hx
  rw [squared_distance_iff h0' hg' hh' hi' hf' (by simp [defining, hz]) hd' hp']
  refine eventually_congr ?_
  filter_upwards [hf'.eventually_analyticAt] with x hx
  change energy (defining Ω κ) (confInv (scale κ) H) x = 4 * defining Ω κ x ↔
    ∑ i, ∑ j, (Real.exp (-(2 * κ x)) * H x i j) *
      (pdiff (defining Ω κ) x i * pdiff (defining Ω κ) x j) = 4 * defining Ω κ x
  simp only [energy, confInv, Matrix.smul_apply, smul_eq_mul, scale, Real.exp_neg,
    pdiff_eq_pd_of_differentiableAt hx.differentiableAt]

theorem NormalData.radius (D : NormalData Ω Q B H)
    (h0 : g 0 = 1) (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hI : ∀ᶠ x in 𝓝 (0 : Point), g x * H x = 1 ∧ (g x)ᵀ = g x)
    (hz : Ω 0 = 0) (hd : ∀ i, pd i Ω 0 = 0)
    (hp : ∀ᶠ x in 𝓝[≠] (0 : Point), 0 < Ω x) (v : Point) :
    ∃ κ, Radius g Ω v κ ∧ ∀ w, Radius g Ω v w → w =ᶠ[𝓝 0] κ := by
  obtain ⟨κ, ha, h, hder, he, hu⟩ := D.eikonal_germ hp v
  refine ⟨κ, ⟨ha, h, hder, (squared_distance_iff_eikonal h0 hg D.hH hI D.hΩ hz hd hp ha h).mpr he⟩, ?_⟩
  rintro w ⟨hw, hw0, hwD, hwE⟩
  exact hu w hw hw0 hwD ((squared_distance_iff_eikonal h0 hg D.hH hI D.hΩ hz hd hp hw hw0).mp hwE)

/-- Lemma 6 in any chart orthonormal at the added point. The radius is distance for the
rescaled metric, and uniqueness is among all analytic germs with this property. -/
theorem Completion.radius (D : Completion Ω M J g) (v : Point) :
    ∃ κ, Radius g Ω v κ ∧ ∀ w, Radius g Ω v w → w =ᶠ[𝓝 0] κ :=
  D.source.normal_data.radius D.base D.metric (D.c3.inv.and D.symm) D.value D.grad D.pos v

/-- A concrete curved instance of the distance theorem, for arbitrarily large covectors. -/
theorem schwarzschild_radius (v : Point) :
    ∃ κ, Radius (schwG (1 / 10)) radS v κ ∧
      ∀ w, Radius (schwG (1 / 10)) radS v w → w =ᶠ[𝓝 0] κ := by
  refine schwarzschild_normal.radius ?_ ?_ ?_ (by simp [radS]) ?_
    (eventually_mem_nhdsWithin.mono fun _ h => radS_pos h) v
  · ext i j
    simp [schwG_apply]
  · intro i j
    simp only [schwG_apply]
    fun_prop
  · have hc : Continuous fun x : Point => (1 / 10 : ℝ) ^ 2 * radS x := by
      simp only [radS, dotProduct]
      fun_prop
    exact (hc.continuousAt.eventually_ne (show (1 / 10 : ℝ) ^ 2 * radS 0 ≠ 1 by simp [radS])).mono
      fun x hx => ⟨schwG_mul_inv hx, schwG_transpose _ _⟩
  · exact pd_of_hasFDerivAt hasFDerivAt_radS_zero

end

end StationaryEnds.Eikonal
