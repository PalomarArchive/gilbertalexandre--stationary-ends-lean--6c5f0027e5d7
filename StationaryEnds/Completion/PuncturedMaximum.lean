module

public import StationaryEnds.Completion.DilationNorm

/-!
# Punctured Dirichlet comparison

A logarithmic barrier is strictly superharmonic in three dimensions.
It compares solutions on each closed annulus and gives pointwise
convergence for bounded approximants whose Laplacians agree away from
a shrinking ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

/-- The punctured closed ball, including the outer sphere. -/
noncomputable def shell : Set R3 := closedBall (0:R3) 1 \ {0}

/-- Closed annulus, including both boundary spheres. -/
noncomputable def annulus (r : ℝ) : Set R3 := closedBall (0:R3) 1 \ ball 0 r

noncomputable def openAnnulus (r : ℝ) : Set R3 := B \ closedBall 0 r

theorem annulus_compact (r : ℝ) : IsCompact (annulus r) :=
  (isCompact_closedBall _ _).diff isOpen_ball

theorem annulus_open (r : ℝ) : IsOpen (openAnnulus r) :=
  isOpen_ball.sdiff isClosed_closedBall

variable {r ε : ℝ} {x : R3} {u v : Scalar}

theorem shell_of_annulus (hr : 0 < r) : annulus r ⊆ shell :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (h ▸ mem_ball_self hr)⟩

theorem closed_of_punct : punct 1 ⊆ shell :=
  fun _ hx => ⟨ball_subset_closedBall hx.1,hx.2⟩

theorem punct_of_open (hr : 0 < r) : openAnnulus r ⊆ punct 1 :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (h ▸ mem_closedBall_self hr.le)⟩

theorem closed_of_open (r : ℝ) : openAnnulus r ⊆ annulus r :=
  fun _ hx => ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩

theorem nonzero (hx : x ∈ shell) : x ≠ 0 := hx.2

theorem qpos (hx : x ∈ shell) : 0 < qs 0 x := by
  have hp := norm_pos_iff.mpr (nonzero hx)
  simpa [qs] using pow_pos hp 2

/-- A strictly superharmonic barrier. -/
noncomputable def barrier (ε : ℝ) (x : R3) : ℝ := -ε * Real.log (qs 0 x)

theorem barrier_regular (ε : ℝ) : ContDiffOn ℝ 2 (barrier ε) shell :=
  contDiffOn_const.mul
    (((contDiff_qs 0).of_le (by simp : (2:WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn.log
      fun _ hx => (qpos hx).ne')

theorem barrier_dd (ε : ℝ) (i : Fin 3) :
    EqOn (dd i (barrier ε)) (fun y => (-2*ε) * cproj i y * (qs 0 y)⁻¹) (punct 1) := by
  intro y hy
  have h := ((hasFDerivAt_qs 0 y).log (qpos (closed_of_punct hy)).ne').const_mul (-ε)
  unfold barrier
  rw [dd_of_hasFDerivAt h]
  simp [inner_ev_right]
  ring

theorem barrier_dd2 (ε : ℝ) (i : Fin 3) (hx : x ∈ punct 1) :
    dd i (dd i (barrier ε)) x = (-2*ε*(qs 0 x) + 4*ε*(x i)^2) / (qs 0 x)^2 := by
  have he := qpos (closed_of_punct hx)
  have h := (((cproj i).hasFDerivAt (x := x)).const_mul (-2*ε)).mul
    ((hasDerivAt_inv he.ne').comp_hasFDerivAt x (hasFDerivAt_qs 0 x))
  rw [dd_eqOn (isOpen_punct _) (barrier_dd ε i) i hx]
  refine (dd_of_hasFDerivAt h i).trans ?_
  have h1 : ev i i = 1 := by simp [ev]
  simp [inner_ev_right, cproj_apply, h1]
  field_simp
  ring

theorem barrier_neg (hε : 0 < ε) (hx : x ∈ punct 1) : lapl (barrier ε) x < 0 := by
  have he := qpos (closed_of_punct hx)
  have hs : ∑ i : Fin 3, (x i)^2 = qs 0 x := by
    simpa [qs] using (EuclideanSpace.real_norm_sq_eq x).symm
  have h1 : lapl (barrier ε) x = (-2*ε*(qs 0 x)) / (qs 0 x)^2 := by
    simp only [lapl, fun i => barrier_dd2 ε i hx, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hs]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  exact div_neg_of_neg_of_pos (by linarith [show 0 < 2*ε*qs 0 x by positivity])
    (by positivity)

theorem barrier_zero (ε : ℝ) (hx : x ∈ sphere (0:R3) 1) : barrier ε x = 0 := by
  simp [barrier, qs, mem_sphere_zero_iff_norm.mp hx]

theorem barrier_large (hε : 0 < ε) (M : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r ≤ s →
      ∀ x ∈ sphere (0:R3) r, M ≤ barrier ε x := by
  let s := Real.exp (-M / (2*ε))
  refine ⟨s,Real.exp_pos _,?_⟩
  intro r hr hrs x hx
  have h := Real.log_le_log hr hrs
  unfold s at h
  rw [Real.log_exp] at h
  rw [barrier, qs, mem_sphere_zero_iff_norm.mp hx, sq (0:ℝ), zero_mul, add_zero, Real.log_pow]
  push_cast
  linarith [(le_div_iff₀ (show 0 < 2*ε by positivity)).mp h]

theorem annulus_barrier (hε : 0 < ε) (hr : 0 < r)
    (hu : ContDiffOn ℝ 2 u (openAnnulus r)) (hc : ContinuousOn u (annulus r))
    (hΔ : ∀ x ∈ openAnnulus r, 0 ≤ lapl u x)
    (ho : ∀ x ∈ sphere (0:R3) 1, u x ≤ 0)
    (hi : ∀ x ∈ sphere (0:R3) r, u x ≤ barrier ε x)
    (hx : x ∈ annulus r) : u x ≤ barrier ε x := by
  have hb := (barrier_regular ε).mono (shell_of_annulus hr)
  obtain ⟨z,hz,hm⟩ := (annulus_compact r).exists_isMaxOn
    ⟨x,hx⟩ (hc.sub hb.continuousOn)
  have hm' : u x - barrier ε x ≤ u z - barrier ε z := hm hx
  have hl : r ≤ ‖z‖ := le_of_not_gt (fun ht => hz.2 (mem_ball_zero_iff.mpr ht))
  have hu' := mem_closedBall_zero_iff.mp hz.1
  rcases hl.eq_or_lt with he | hl
  · exact sub_nonpos.mp (hm'.trans (sub_nonpos.mpr (hi z (mem_sphere_zero_iff_norm.mpr he.symm))))
  rcases hu'.eq_or_lt with he | hu'
  · have ho' := mem_sphere_zero_iff_norm.mpr he
    rw [barrier_zero _ ho', sub_zero] at hm'
    exact sub_nonpos.mp (hm'.trans (ho _ ho'))
  have hz' : z ∈ openAnnulus r := ⟨mem_ball_zero_iff.mpr hu',
    fun h => hl.not_ge (mem_closedBall_zero_iff.mp h)⟩
  have hmax : IsLocalMax (fun x => u x - barrier ε x) z :=
    hm.isLocalMaxOn.isLocalMax (mem_of_superset ((annulus_open r).mem_nhds hz') (closed_of_open r))
  have hbr := hb.mono (closed_of_open r)
  have hn := lapl_nonpos_at_localMax (annulus_open r) (hu.sub hbr) hz' hmax
  rw [lapl_sub_two (annulus_open r) hu hbr hz'] at hn
  linarith [hΔ z hz', barrier_neg hε (punct_of_open hr hz')]

theorem annulus_abs (hε : 0 < ε) (hr : 0 < r)
    (hu : ContDiffOn ℝ 2 u (openAnnulus r)) (hv : ContDiffOn ℝ 2 v (openAnnulus r))
    (hc : ContinuousOn u (annulus r)) (hc' : ContinuousOn v (annulus r))
    (hΔ : EqOn (lapl u) (lapl v) (openAnnulus r))
    (ho : EqOn u v (sphere (0:R3) 1))
    (hi : ∀ x ∈ sphere (0:R3) r, |u x - v x| ≤ barrier ε x)
    (hx : x ∈ annulus r) : |u x - v x| ≤ barrier ε x := by
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact annulus_barrier hε hr (hv.sub hu) (hc'.sub hc)
      (fun _ hy => (lapl_sub_two (annulus_open r) hv hu hy).ge.trans'
        (sub_nonneg.mpr (hΔ hy).le))
      (fun _ hy => sub_nonpos.mpr (ho hy).ge)
      (fun y hy => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hi y hy)) hx
  exact annulus_barrier hε hr (hu.sub hv) (hc.sub hc')
    (fun _ hy => (lapl_sub_two (annulus_open r) hu hv hy).ge.trans'
      (sub_nonneg.mpr (hΔ hy).ge))
    (fun _ hy => sub_nonpos.mpr (ho hy).le)
    (fun y hy => (le_abs_self _).trans (hi y hy)) hx

/-- Outside every inner sphere the approximating function has the same
Laplacian. Only a uniform bound is needed on that sphere. -/
theorem approximation {v : ℝ → Scalar} {M : ℝ}
    (hu : ContDiffOn ℝ 2 u (punct 1)) (hc : ContinuousOn u shell)
    (hv : ∀ r : ℝ, 0 < r → r < 1 → ContDiffOn ℝ 2 (v r) B)
    (hc' : ∀ r : ℝ, 0 < r → r < 1 → ContinuousOn (v r) (closedBall 0 1))
    (hΔ : ∀ r : ℝ, 0 < r → r < 1 → EqOn (lapl u) (lapl (v r)) (openAnnulus r))
    (ho : ∀ r : ℝ, 0 < r → r < 1 → EqOn u (v r) (sphere 0 1))
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ y ∈ sphere (0:R3) r, |u y - v r y| ≤ M)
    (hx : x ∈ shell) : Tendsto (fun r => v r x) (𝓝[>] 0) (𝓝 (u x)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let η := ε / (|Real.log (qs 0 x)| + 1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : barrier η x < ε := by
    have he : η * (|Real.log (qs 0 x)| + 1) = ε := by unfold η; field_simp
    rw [barrier, neg_mul, ← mul_neg]
    exact (mul_lt_mul_of_pos_left
      ((neg_le_abs _).trans_lt (lt_add_one _)) hη).trans_eq he
  obtain ⟨s,hs,hb⟩ := barrier_large hη M
  have h0 := norm_pos_iff.mpr (nonzero hx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)] with r hr hrs hr1 hrx
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (annulus_abs hη hr (hu.mono (punct_of_open hr))
    ((hv r hr hr1).mono (fun _ hy => hy.1)) (hc.mono (shell_of_annulus hr))
    ((hc' r hr hr1).mono (fun _ hy => hy.1)) (hΔ r hr hr1) (ho r hr hr1)
    (fun y hy => (hi r hr hr1 y hy).trans (hb r hr (le_of_lt hrs) y hy)) ?_) hη'
  exact ⟨hx.1, fun h => (mem_ball_zero_iff.mp h).not_ge (le_of_lt hrx)⟩

theorem punctured_unique {M : ℝ}
    (hu : ContDiffOn ℝ 2 u (punct 1)) (hc : ContinuousOn u shell)
    (hv : ContDiffOn ℝ 2 v B) (hc' : ContinuousOn v (closedBall 0 1))
    (hΔ : EqOn (lapl u) (lapl v) (punct 1)) (ho : EqOn u v (sphere 0 1))
    (hi : ∀ y ∈ shell, |u y - v y| ≤ M) : EqOn u v shell := by
  intro x hx
  apply tendsto_nhds_unique _ (tendsto_const_nhds (f := 𝓝[>] (0:ℝ)))
  refine approximation (v := fun _ => v) (M := M) hu hc (fun _ _ _ => hv)
    (fun _ _ _ => hc') (fun _ hr _ => hΔ.mono (punct_of_open hr)) (fun _ _ _ => ho) ?_ hx
  intro r hr hr1 y hy
  have he := mem_sphere_zero_iff_norm.mp hy
  exact hi y ⟨mem_closedBall_zero_iff.mpr (he.le.trans hr1.le),norm_pos_iff.mp (hr.trans_eq he.symm)⟩

end Punctured

end StationaryEnds.Completion.Coupled
