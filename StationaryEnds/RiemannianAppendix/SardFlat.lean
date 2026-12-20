module

public import StationaryEnds.RiemannianAppendix.BoundedCocycle

/-!
# Critical values of a real function, flat stratum

Use the mean value theorem recursively on the Fréchet derivative.
At a point where the first `k` derivatives vanish this gives a local
order-`k` bound, with radius allowed to depend on the point. Splitting
by radius makes the function locally Hölder on each piece. The image
is null for `k` larger than the dimension.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Asymptotics


open scoped NNReal ENNReal ContDiff

namespace Cut.Sard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vanishing of the first `k` successive Fréchet derivatives at `x`. -/
def Flat (k : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) (x : E) : Prop :=
  match k with
  | 0 => True
  | n+1 => fderiv ℝ f x = 0 ∧ Flat n (fderiv ℝ f) x

theorem flat_estimate {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ k f x) (h : Flat k f x) :
    (fun y => f y - f x) =o[𝓝 x] fun y => ‖y - x‖ ^ k := by
  induction k generalizing F with
  | zero =>
    simp only [pow_zero]
    rw [isLittleO_one_iff]
    have ht := hf.continuousAt.tendsto.sub (tendsto_const_nhds (x := f x))
    simpa using ht
  | succ k ih =>
    rw [Flat] at h
    have ha := ih (f := fderiv ℝ f) (hf.fderiv_right (m := k) (by simp)) h.2
    simp only [h.1,sub_zero] at ha
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
    have he := (convex_ball x r).isLittleO_pow_succ (𝕜 := ℝ) (mem_ball_self hr)
      (f := f) (f' := fderiv ℝ f)
      (fun y hy => ((hr' hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (ha.mono nhdsWithin_le_nhds)
    rwa [nhdsWithin_eq_nhds.mpr (ball_mem_nhds x hr)] at he

theorem flat_radius {k : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ k f x) (h : Flat k f x) :
    ∃ n : ℕ, ∀ y, dist y x < 1 / (n+1:ℝ) → dist (f y) (f x) ≤ dist y x ^ k := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp ((flat_estimate hf h).def zero_lt_one)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  exact ⟨n,fun y hy => by simpa [dist_eq_norm] using hr' (hy.trans hn)⟩

/-- On the next stratum there is a scalar component of a derivative
that vanishes on the current flat set and has nonzero differential. -/
theorem regular_equation {k m : ℕ} {f : E → F} {x : E}
    (hm : 0 < m) (hf : ContDiffAt ℝ (m+(k+1) : ℕ) f x)
    (h : Flat (k+1) f x) (h' : ¬Flat (k+2) f x) :
    ∃ g : E → ℝ, ContDiffAt ℝ m g x ∧ fderiv ℝ g x ≠ 0 ∧ ∀ y, Flat (k+1) f y → g y = 0 := by
  induction k generalizing F with
  | zero =>
    rw [Flat] at h h'
    have hd : fderiv ℝ (fderiv ℝ f) x ≠ 0 := by
      intro he
      exact h' ⟨h.1,by rw [Flat]; exact ⟨he,by rw [Flat]; trivial⟩⟩
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hd
    change fderiv ℝ (fderiv ℝ f) x v ≠ 0 at hv
    obtain ⟨ℓ,-,he⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hv)
    have hc := hf.fderiv_right (m := m) (by simp)
    refine ⟨ℓ ∘ fderiv ℝ f,ℓ.contDiff.contDiffAt.comp _ hc,?_,?_⟩
    · have hdf := hc.differentiableAt (by exact_mod_cast hm.ne')
      rw [fderiv_comp _ ℓ.differentiableAt hdf,ℓ.fderiv]
      intro hz
      have h₁ := DFunLike.congr_fun hz v
      rw [ContinuousLinearMap.comp_apply,he,zero_apply] at h₁
      exact norm_ne_zero_iff.mpr hv h₁
    · intro y hy
      rw [Flat] at hy
      rw [Function.comp_apply,hy.1,map_zero]
  | succ k ih =>
    rw [Flat] at h h'
    obtain ⟨g,hg,hr,hz⟩ := ih (f := fderiv ℝ f)
      (hf.fderiv_right (m := (m+(k+1) : ℕ)) (by norm_num [add_assoc])) h.2
      (fun he => h' ⟨h.1,he⟩)
    exact ⟨g,hg,hr,fun y hy => hz y (by rw [Flat] at hy; exact hy.2)⟩


variable [FiniteDimensional ℝ E]

theorem null_of_local_bound {k : ℕ} (hk : Module.finrank ℝ E < k)
    {f : E → ℝ} {s : Set E} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ s, ∀ y, dist y x < r → dist (f y) (f x) ≤ dist y x ^ k) :
    volume (f '' s) = 0 := by
  have h₀ : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk
  have h₁ : 0 < (k : ℝ≥0) := by exact_mod_cast h₀
  have h₂ : dimH (f '' s) ≤ dimH s / (k : ℝ≥0) := by
    apply dimH_image_le_of_locally_holder_on h₁
    intro x _
    refine ⟨1,s ∩ ball x (r/2),inter_mem_nhdsWithin _ (ball_mem_nhds _ (half_pos hr)),?_⟩
    rintro y ⟨-,hy⟩ z ⟨hz',hz⟩
    have ht : dist y z < r := by
      rw [mem_ball] at hy hz
      linarith [dist_triangle_right y z x]
    simpa only [edist_dist,ENNReal.coe_one,one_mul,NNReal.coe_natCast,ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow dist_nonneg]
      using ENNReal.ofReal_le_ofReal (h z hz' y ht)
  have h₃ : dimH s < (k : ℝ≥0∞) := by
    refine (dimH_mono (subset_univ s)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast hk
  have h₄ : dimH (f '' s) < ((1:ℝ≥0):ℝ≥0∞) := by
    refine h₂.trans_lt ?_
    rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top)]
    simpa using h₃
  simpa using hausdorffMeasure_of_dimH_lt h₄

theorem flat_null {k : ℕ} (hk : Module.finrank ℝ E < k) {f : E → ℝ} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) (h : ∀ x ∈ s, Flat k f x) :
    volume (f '' s) = 0 := by
  let A := fun n : ℕ => {x | ∀ y, dist y x < 1 / (n+1:ℝ) → dist (f y) (f x) ≤ dist y x ^ k}
  have hA : s ⊆ ⋃ n, A n := fun x hx => mem_iUnion.mpr (flat_radius (hf x hx) (h x hx))
  refine measure_mono_null (image_mono hA) ?_
  rw [image_iUnion]
  exact measure_iUnion_null (fun n => null_of_local_bound hk (r := 1/(n+1:ℝ))
    (by positivity) (fun _ hx => hx))

end Cut.Sard

end StationaryEnds.RiemannianAppendix
