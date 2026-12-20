module

public import StationaryEnds.RiemannianAppendix.AnnularCoverageAndChart

/-!
# Propagation of the annular charts of Proposition 17

This file uses genuine open annular embeddings. Their images need not contain
entire distance spheres. We first propagate membership along connected shells
in the model coordinates. Local finiteness and the single end of `ℝ³` then
give coverage of the exterior. In particular, the bands and their overlaps
are conclusions, with no connectedness condition on metric spheres.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology

/-- Connectedness of a spherical shell is needed only in the Euclidean
parameter domain and in the original topology of the end. -/
theorem preconnected_norm_shell {I : Set ℝ} (hI : IsPreconnected I) (hp : I ⊆ Ioi 0) :
    IsPreconnected {x : E3 | ‖x‖ ∈ I} := by
  have hdim : 1 < Module.rank ℝ E3 :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hs := (isConnected_sphere hdim (0 : E3) (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected
  have hset : {x : E3 | ‖x‖ ∈ I} =
      (fun p : ℝ × E3 => p.1 • p.2) '' (I ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · intro hx
      have hx0 : 0 < ‖x‖ := hp hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [mem_sphere_iff_norm, norm_smul, hx0.ne']
      · exact smul_inv_smul₀ hx0.ne' _
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have ht0 : 0 < t := hp ht
      have hu1 : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
      change ‖t • u‖ ∈ I
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu1, mul_one]
  rw [hset]
  exact (hI.prod hs).image _ (by fun_prop)

/-- One chart centered on a rescaled annulus. The source may be larger than
the model annulus. -/
structure ShellChart where
  F : OpenPartialHomeomorph E3 E3
  source : ∀ u : E3, 1 / 8 < ‖u‖ → ‖u‖ < 16 → u ∈ F.source

namespace ShellChart

def core (e : ShellChart) : Set E3 := e.F '' {u : E3 | ‖u‖ ∈ Ioo (1/4 : ℝ) 4}

def closedCore (e : ShellChart) : Set E3 := e.F '' {u : E3 | ‖u‖ ∈ Icc (1/4 : ℝ) 4}

/-- Radial accuracy of a chart, in units of the physical radius. -/
def Radial (e : ShellChart) (r : E3 → ℝ) (s ε : ℝ) : Prop :=
  ∀ x ∈ e.F.target, |‖e.F.symm x‖ - r x / s| ≤ ε

variable (e : ShellChart)

theorem model_sub : {u : E3 | ‖u‖ ∈ Icc (1/4 : ℝ) 4} ⊆ e.F.source := by
  intro u hu
  obtain ⟨hu1, hu2⟩ := hu
  exact e.source u (by linarith) (by linarith)

theorem core_open : IsOpen e.core :=
  e.F.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_norm)
    (fun _ hu => e.model_sub (Ioo_subset_Icc_self hu))

theorem closedCore_closed : IsClosed e.closedCore := by
  have h : IsCompact {u : E3 | ‖u‖ ∈ Icc (1/4 : ℝ) 4} := by
    simpa [closedAnnulus, dist_zero_right, Set.mem_Icc] using
      (isCompact_closedAnnulus (0 : E3) (1/4) 4)
  exact (h.image_of_continuousOn (e.F.continuousOn.mono e.model_sub)).isClosed

theorem closure_sub : closure e.core ⊆ e.closedCore :=
  closure_minimal (image_mono fun _ hu => Ioo_subset_Icc_self hu) e.closedCore_closed

theorem mem_closedCore {x : E3} :
    x ∈ e.closedCore ↔ x ∈ e.F.target ∧ ‖e.F.symm x‖ ∈ Icc (1/4 : ℝ) 4 := by
  rw [closedCore, e.F.image_eq_target_inter_inv_preimage e.model_sub]
  rfl

theorem mem_core {x : E3} :
    x ∈ e.core ↔ x ∈ e.F.target ∧ ‖e.F.symm x‖ ∈ Ioo (1/4 : ℝ) 4 := by
  rw [core, e.F.image_eq_target_inter_inv_preimage (fun _ hu => e.model_sub (Ioo_subset_Icc_self hu))]
  rfl

theorem core_sub : e.core ⊆ e.closedCore := subset_closure.trans e.closure_sub

variable {e : ShellChart} {r : E3 → ℝ} {s ε : ℝ}

theorem Radial.in_core (h : e.Radial r s ε) (hs : 0 < s) (hε : ε ≤ 1 / 1000)
    {x : E3} (hx : x ∈ e.F.target) (hlo : 29 / 100 * s ≤ r x) (hhi : r x ≤ 31 / 10 * s) :
    x ∈ e.core := by
  refine e.mem_core.mpr ⟨hx, ?_⟩
  obtain ⟨h1,h2⟩ := abs_le.mp (h x hx)
  rw [← le_div_iff₀ hs] at hlo
  rw [← div_le_iff₀ hs] at hhi
  exact ⟨by linarith, by linarith⟩

theorem Radial.closed_bounds (h : e.Radial r s ε) (hs : 0 < s) (hε : ε ≤ 1 / 1000)
    {x : E3} (hx : x ∈ e.closedCore) : 24 / 100 * s ≤ r x ∧ r x ≤ 41 / 10 * s := by
  obtain ⟨hxt,hlo,hhi⟩ := e.mem_closedCore.mp hx
  obtain ⟨h1,h2⟩ := abs_le.mp (h x hxt)
  rw [← le_div_iff₀ hs, ← div_le_iff₀ hs]
  exact ⟨by linarith, by linarith⟩

/-- A connected region meeting one open core cannot leave it while all its
radii stay away from the two boundary spheres. -/
theorem Radial.trap (h : e.Radial r s ε) (hs : 0 < s) (hε : ε ≤ 1 / 1000)
    {U : Set E3} (hu : IsPreconnected U) (hstart : (U ∩ e.core).Nonempty)
    (hsafe : ∀ x ∈ U, 29 / 100 * s ≤ r x ∧ r x ≤ 31 / 10 * s) : U ⊆ e.core := by
  apply hu.subset_of_closure_inter_subset e.core_open hstart
  rintro x ⟨hx, hxu⟩
  exact h.in_core hs hε (e.mem_closedCore.mp (e.closure_sub hx)).1
    (hsafe x hxu).1 (hsafe x hxu).2

private theorem Radial.error (h : e.Radial r s ε) (hs : 0 < s) (hε : ε ≤ 1 / 1000)
    {u : E3} (hu : u ∈ e.F.source) :
    ‖u‖ * s - s / 1000 ≤ r (e.F u) ∧ r (e.F u) ≤ ‖u‖ * s + s / 1000 := by
  have he := abs_le.mp ((h (e.F u) (e.F.map_source hu)).trans hε)
  rw [e.F.left_inv hu] at he
  have h1 : ‖u‖ - 1 / 1000 ≤ r (e.F u) / s := by linarith
  have h2 : r (e.F u) / s ≤ ‖u‖ + 1 / 1000 := by linarith
  rw [le_div_iff₀ hs] at h1
  rw [div_le_iff₀ hs] at h2
  exact ⟨by linarith, by linarith⟩

/-- Transfer from an adjacent chart using only a single point in the overlap.
The connecting set consists of the Euclidean radii between the two points in
the first chart. -/
theorem Radial.transfer {e' : ShellChart} {s' ε' : ℝ}
    (h : e.Radial r s ε) (h' : e'.Radial r s' ε')
    (hs : 0 < s) (hs' : 0 < s') (hs₂ : s ≤ 2 * s')
    (hε : ε ≤ 1 / 1000) (hε' : ε' ≤ 1 / 1000)
    {x p : E3} (hx : x ∈ e.closedCore) (hp : p ∈ e.closedCore) (hp' : p ∈ e'.core)
    (hxr : 3 / 10 * s' ≤ r x ∧ r x ≤ 3 * s') (hpr : 3 / 10 * s' ≤ r p ∧ r p ≤ 3 * s') :
    x ∈ e'.core := by
  obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
  obtain ⟨v, ⟨hv1, hv2⟩, rfl⟩ := hp
  let I := Icc (min ‖u‖ ‖v‖) (max ‖u‖ ‖v‖)
  have hI : I ⊆ Icc (1/4 : ℝ) 4 := Icc_subset_Icc (le_min hu1 hv1) (max_le hu2 hv2)
  let K := {w : E3 | ‖w‖ ∈ I}
  have hK : K ⊆ e.F.source := fun _ hw => e.model_sub (hI hw)
  have hc : IsPreconnected K := preconnected_norm_shell isPreconnected_Icc
    (fun _ hw => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (hI hw).1)
  have hu : u ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have hv : v ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  have he1 := h.error hs hε (hK hu)
  have he2 := h.error hs hε (hK hv)
  refine h'.trap hs' hε' (hc.image e.F (e.F.continuousOn.mono hK))
    ⟨e.F v, mem_image_of_mem _ hv, hp'⟩ ?_ (mem_image_of_mem _ hu)
  rintro _ ⟨w, hw, rfl⟩
  have he := h.error hs hε (hK hw)
  obtain ⟨hl, hr⟩ := hw
  constructor
  · rcases min_le_iff.mp hl with hwu | hwv
    · linarith [mul_le_mul_of_nonneg_right hwu hs.le]
    · linarith [mul_le_mul_of_nonneg_right hwv hs.le]
  · rcases le_max_iff.mp hr with hwu | hwv
    · linarith [mul_le_mul_of_nonneg_right hwu hs.le]
    · linarith [mul_le_mul_of_nonneg_right hwv hs.le]

end ShellChart

/-- A chain of annular charts. Consecutive charts share one point at the
next radius, and the radial errors are small and tend to zero. -/
structure ShellChain where
  r : E3 → ℝ
  continuous_r : Continuous r
  proper_r : Tendsto r (cocompact E3) atTop
  S₀ : ℝ
  hS₀ : 0 < S₀
  e : ℕ → ShellChart
  ε : ℕ → ℝ
  small : ∀ j, ε j ≤ 1 / 1000
  nonneg : ∀ j, 0 ≤ ε j
  limit : Tendsto ε atTop (𝓝 0)
  radial : ∀ j, (e j).Radial r (2 ^ j * S₀) (ε j)
  bridge : ∀ j, ∃ p, p ∈ (e j).F.target ∧ p ∈ (e (j + 1)).F.target ∧ r p = 2 ^ (j + 1) * S₀

namespace ShellChain

variable (A : ShellChain)

def S (j : ℕ) : ℝ := 2 ^ j * A.S₀

theorem radial_at (j : ℕ) : (A.e j).Radial A.r (A.S j) (A.ε j) := A.radial j

theorem S_pos (j : ℕ) : 0 < A.S j := mul_pos (by positivity) A.hS₀

theorem S_succ (j : ℕ) : A.S (j + 1) = 2 * A.S j := by unfold S; ring

theorem S_tendsto : Tendsto A.S atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const A.hS₀

theorem S_mono : Monotone A.S := monotone_nat_of_le_succ fun j => by
  rw [A.S_succ]
  linarith [A.S_pos j]

theorem bridge_core (j : ℕ) :
    ∃ p, p ∈ (A.e j).core ∧ p ∈ (A.e (j + 1)).core ∧ A.r p = A.S (j + 1) := by
  obtain ⟨p, hp, hp', hr⟩ := A.bridge j
  change A.r p = A.S (j + 1) at hr
  refine ⟨p, ?_, ?_, hr⟩
  · have h := A.S_pos j
    rw [A.S_succ] at hr
    exact (A.radial_at j).in_core h (A.small j) hp (by linarith) (by linarith)
  · have h := A.S_pos (j + 1)
    exact (A.radial_at (j+1)).in_core h (A.small _) hp' (by linarith) (by linarith)

theorem next_core {j : ℕ} {x : E3} (hx : x ∈ (A.e j).closedCore)
    (hlo : 3 / 10 * A.S (j + 1) ≤ A.r x) : x ∈ (A.e (j + 1)).core := by
  obtain ⟨p, hp, hp', hr⟩ := A.bridge_core j
  have hS := A.S_pos j
  have ht := A.S_pos (j + 1)
  have hs := A.S_succ j
  have hu := ((A.radial_at j).closed_bounds hS (A.small j) hx).2
  exact (A.radial_at j).transfer (A.radial_at (j+1)) hS ht (by linarith)
    (A.small _) (A.small _) hx ((A.e j).core_sub hp) hp'
    ⟨hlo, by linarith⟩ ⟨by linarith, by linarith⟩

theorem prev_core {j : ℕ} {x : E3} (hx : x ∈ (A.e (j + 1)).closedCore)
    (hhi : A.r x ≤ 3 * A.S j) : x ∈ (A.e j).core := by
  obtain ⟨p, hp, hp', hr⟩ := A.bridge_core j
  have hS := A.S_pos j
  have ht := A.S_pos (j + 1)
  have hs := A.S_succ j
  have hl := ((A.radial_at (j+1)).closed_bounds ht (A.small _) hx).1
  exact (A.radial_at (j+1)).transfer (A.radial_at j) ht hS hs.le
    (A.small _) (A.small _) hx ((A.e (j+1)).core_sub hp') hp
    ⟨by linarith, hhi⟩ ⟨by linarith, by linarith⟩

theorem locallyFinite : LocallyFinite (fun j => (A.e j).core) := by
  intro x
  have he := A.S_tendsto.eventually (eventually_gt_atTop (5 * (A.r x + 1)))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨{y | A.r y < A.r x + 1},
    (isOpen_lt A.continuous_r continuous_const).mem_nhds (by simp), ?_⟩
  refine (Set.finite_Iio J).subset ?_
  rintro j ⟨y, hy, hyr⟩
  change A.r y < A.r x + 1 at hyr
  have hlo := ((A.radial_at j).closed_bounds (A.S_pos j) (A.small j) ((A.e j).core_sub hy)).1
  exact lt_of_not_ge fun h => by linarith [hJ j h, A.S_pos j]

def region : Set E3 := ⋃ j, (A.e j).core

theorem open_region : IsOpen A.region := isOpen_iUnion fun j => (A.e j).core_open

/-- Only the innermost boundary can contribute to the frontier. -/
theorem frontier_bound {x : E3} (hx : x ∈ closure A.region)
    (hlo : 3 / 10 * A.S 0 ≤ A.r x) : x ∈ A.region := by
  rw [region, A.locallyFinite.closure_iUnion] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hk := (A.e j).closure_sub hj
  have hs := A.S_pos j
  by_cases hl : 3 / 10 * A.S j ≤ A.r x
  · by_cases hu : A.r x ≤ 3 * A.S j
    · exact mem_iUnion.mpr ⟨j, (A.radial_at j).in_core hs (A.small j)
        ((A.e j).mem_closedCore.mp hk).1 (by linarith) (by linarith)⟩
    · exact mem_iUnion.mpr ⟨j + 1, A.next_core hk (by linarith [A.S_succ j])⟩
  · cases j with
    | zero => exact False.elim (hl hlo)
    | succ k => exact mem_iUnion.mpr ⟨k, A.prev_core hk (by linarith [A.S_succ k])⟩

/-- The original space is topologically `ℝ³`, with no hypothesis on the
connectedness of the level sets of the proper exhaustion `r`. -/
theorem exterior_covered : ∃ R, ∀ x, R ≤ A.r x → x ∈ A.region := by
  obtain ⟨D, hD⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (A.proper_r.eventually (eventually_ge_atTop (3 / 10 * A.S 0))) 0
  let M := max 1 D
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) M).bddAbove_image A.continuous_r.continuousOn
  have hout : ∀ x, B + 1 ≤ A.r x → ‖x‖ ∈ Ioi M := by
    intro x hx
    by_contra hc
    have hball : x ∈ Metric.closedBall (0 : E3) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact not_lt.mp hc
    have hb : A.r x ≤ B := hB (mem_image_of_mem _ hball)
    linarith
  have hcon := preconnected_norm_shell (I := Ioi M) isPreconnected_Ioi (Ioi_subset_Ioi hm.le)
  have hmeet : ({x : E3 | ‖x‖ ∈ Ioi M} ∩ A.region).Nonempty := by
    obtain ⟨j, hj⟩ := (A.S_tendsto.eventually (eventually_ge_atTop (B + 1))).exists
    obtain ⟨p, hp, _, hr⟩ := A.bridge_core j
    exact ⟨p, hout p (by linarith [A.S_mono (Nat.le_succ j)]), mem_iUnion.mpr ⟨j, hp⟩⟩
  refine ⟨B + 1, fun x hx => hcon.subset_of_closure_inter_subset A.open_region hmeet ?_ (hout x hx)⟩
  rintro y ⟨hy, hyr⟩
  apply A.frontier_bound hy
  apply hD
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact lt_of_le_of_lt (le_max_right _ _) hyr

/-- Membership propagates to any desired chart on a slightly smaller radial
range. This uses no bound on how far apart the two indices are. -/
theorem core_of_safe {x : E3} {j : ℕ} (hx : x ∈ A.region)
    (hl : 3 / 10 * A.S j ≤ A.r x) (hu : A.r x ≤ 3 * A.S j) : x ∈ (A.e j).core := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rcases le_total i j with hij | hji
  · clear hu
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ k hki ih =>
      have hlow : 3 / 10 * A.S k ≤ A.r x := by linarith [A.S_mono (Nat.le_succ k)]
      exact A.next_core ((A.e k).core_sub (ih hlow)) hl
  · induction i, hji using Nat.le_induction with
    | base => exact hi
    | succ k hjk ih =>
      apply ih
      exact A.prev_core ((A.e (k + 1)).core_sub hi) (by linarith [A.S_mono hjk])

/-- **Proposition 17(b), band and overlap conclusion.** The chart domains
cover the two required bands for every sufficiently large index. -/
theorem bands : ∀ᶠ j in atTop, ∀ x, 1 ≤ A.r x / A.S j → A.r x / A.S j ≤ 5 / 2 →
    x ∈ (A.e j).F.target ∧ (3 / 2 ≤ A.r x / A.S j → x ∈ (A.e (j+1)).F.target) := by
  obtain ⟨R, hR⟩ := A.exterior_covered
  filter_upwards [A.S_tendsto.eventually (eventually_ge_atTop R)] with j hj
  intro x hlo hhi
  have hs := A.S_pos j
  rw [le_div_iff₀ hs] at hlo
  rw [div_le_iff₀ hs] at hhi
  have hx := hR x (by linarith)
  refine ⟨((A.e j).mem_core.mp (A.core_of_safe hx (by linarith) (by linarith))).1, ?_⟩
  intro hl
  rw [le_div_iff₀ hs] at hl
  exact ((A.e (j+1)).mem_core.mp (A.core_of_safe hx (by linarith [A.S_succ j])
    (by linarith [A.S_succ j]))).1

end ShellChain

end StationaryEnds.RiemannianAppendix
