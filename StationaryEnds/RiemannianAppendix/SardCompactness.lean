module

public import StationaryEnds.RiemannianAppendix.ScalarSard

/-!
# Compactness of bounded normal lifts

Arzelà–Ascoli applies to a function and recursively to its derivative.
The derivative of the limit is identified on the interior by uniform
convergence of the derivatives. Retaining one spare derivative gives
a limit of the finite order needed for the scalar Sard theorem.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Module


open scoped NNReal

namespace Cut.Sard

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative bounds in a normal lift on the larger ball. -/
structure Bound (k : ℕ) (M : ℝ) (f : E → F) : Prop where
  smooth : ∀ x ∈ closedBall (0:E) 2, ContDiffAt ℝ k f x
  norm : ∀ j ≤ k, ∀ x ∈ closedBall (0:E) 2, ‖iteratedFDeriv ℝ j f x‖ ≤ M

namespace Bound

variable {k : ℕ} {M : ℝ} {f : E → F}

theorem value (h : Bound k M f) {x : E} (hx : x ∈ closedBall (0:E) 2) : ‖f x‖ ≤ M :=
  by simpa only [norm_iteratedFDeriv_zero] using h.norm 0 (Nat.zero_le _) _ hx

theorem next (h : Bound (k+1) M f) : Bound k M (fderiv ℝ f) := by
  refine ⟨fun x hx => (h.smooth x hx).fderiv_right (by simp),fun j hj x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.norm _ (Nat.succ_le_succ hj) x hx

theorem diff (h : Bound (k+1) M f) {x : E} (hx : x ∈ closedBall (0:E) 2) :
    DifferentiableAt ℝ f x := (h.smooth x hx).differentiableAt (by simp)

theorem lipschitz (h : Bound (k+1) M f) :
    LipschitzOnWith M.toNNReal f (closedBall (0:E) 2) :=
  (convex_closedBall (0:E) 2).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun _ hx => h.diff hx) (fun _ hx => by
      rw [← NNReal.coe_le_coe]
      exact (h.next.value hx).trans (Real.le_coe_toNNReal _))

end Bound

/-- Radial retraction, used to extend subsequential limits from the
closed ball while preserving their values on its interior. -/
def clip (x : E) : closedBall (0:E) 2 :=
  ⟨(2 / max 2 ‖x‖) • x,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)⟩

theorem clip_eq {x : E} (h : x ∈ closedBall (0:E) 2) : clip x = ⟨x,h⟩ := by
  apply Subtype.ext
  rw [mem_closedBall,dist_zero_right] at h
  simp [clip,max_eq_left h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem uniform_subsequence {f : ℕ → E → F} {g : E → F} {s : Set E} {φ : ℕ → ℕ}
    (h : TendstoUniformlyOn f g atTop s) (hp : StrictMono φ) :
    TendstoUniformlyOn (f ∘ φ) g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε => hp.tendsto_atTop.eventually (h ε hε)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {k : ℕ} {M : ℝ} {f : ℕ → E → F}

theorem compactness (h : ∀ i, Bound (k+1) M (f i)) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ Continuous g ∧
      TendstoUniformlyOn (f ∘ φ) g atTop (closedBall (0:E) 2) := by
  let K := closedBall (0:E) 2
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) 2)
  let u : ℕ → BoundedContinuousFunction K F := fun i =>
    BoundedContinuousFunction.mkOfCompact ⟨_,(h i).lipschitz.continuousOn.domRestrict⟩
  have hr : ∀ (a : BoundedContinuousFunction K F) (x : K), a ∈ range u → a x ∈ closedBall 0 M := by
    rintro _ x ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (h i).value x.property
  have hl : ∀ a : range u, LipschitzWith M.toNNReal (a.val : K → F) := by
    rintro ⟨_,i,rfl⟩
    exact fun x y => (h i).lipschitz x.property y.property
  have he := (LipschitzWith.uniformEquicontinuous _ _ hl).equicontinuous
  have hu := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 M) _ hr he
  obtain ⟨v,-,φ,hφ,hv⟩ := hu.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  have hc : Continuous (clip (E := E)) := by
    unfold clip
    fun_prop (disch := intros; positivity)
  refine ⟨φ,v ∘ clip,hφ,v.continuous.comp hc,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with i hi
  intro x hx
  rw [Function.comp_apply,clip_eq hx,dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x,hx⟩).trans_lt hi

/-- Convergence in `C¹` to a function smooth through order `k`
on the interior. The derivative clause is used when `k > 0`. -/
structure Limit (f : ℕ → E → F) (g : E → F) (k : ℕ) : Prop where
  smooth : ContDiffOn ℝ k g (ball 0 2)
  values : TendstoUniformlyOn f g atTop (ball 0 2)
  derivatives : 0 < k →
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ g) atTop (ball 0 2)

theorem subsequence (h : ∀ i, Bound (k+1) M (f i)) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ Limit (f ∘ φ) g k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨φ,g,hφ,hg,hv⟩ := compactness h
    refine ⟨φ,g,hφ,?_,hv.mono ball_subset_closedBall,by simp⟩
    simpa using hg.continuousOn (s := ball 0 2)
  | succ k ih =>
    obtain ⟨φ,g,hφ,-,hv⟩ := compactness h
    obtain ⟨ψ,G,hψ,hG⟩ := ih (f := fun i => fderiv ℝ (f (φ i))) (fun i => (h _).next)
    have h₁ : TendstoUniformlyOn (f ∘ (φ ∘ ψ)) g atTop (ball 0 2) :=
      (uniform_subsequence hv hψ).mono ball_subset_closedBall
    have h₂ : ∀ x ∈ ball (0:E) 2, HasFDerivAt g (G x) x := fun x hx =>
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hG.values
        (f := f ∘ (φ ∘ ψ))
        (fun i _ hy => ((h _).diff (ball_subset_closedBall hy)).hasFDerivAt)
        (fun _ hy => h₁.tendsto_at hy) hx
    have h₃ : EqOn (fderiv ℝ g) G (ball 0 2) := fun x hx => (h₂ x hx).fderiv
    refine ⟨φ ∘ ψ,g,hφ.comp hψ,?_,h₁,fun _ => hG.values.congr_right h₃.symm⟩
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx => (h₂ x hx).differentiableAt.differentiableWithinAt,by simp,
      hG.smooth.congr h₃⟩


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Limit.subseq {g : E → F} {φ : ℕ → ℕ} (h : Limit f g k) (hφ : StrictMono φ) :
    Limit (f ∘ φ) g k :=
  ⟨h.smooth,uniform_subsequence h.values hφ,fun hk =>
    uniform_subsequence (h.derivatives hk) hφ⟩

/-- Simultaneous convergence for a fixed finite number of lifts. -/
theorem finite_subsequence {ι : Type} [Fintype ι] {u : ℕ → ι → E → F}
    (h : ∀ r i, Bound (k+1) M (u r i)) :
    ∃ (φ : ℕ → ℕ) (g : ι → E → F), StrictMono φ ∧ ∀ i, Limit (fun r => u (φ r) i) (g i) k := by
  classical
  have hs (s : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ g, Limit (fun r => u (φ r) i) g k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨φ,hφ,hg⟩ := ih
      obtain ⟨ψ,g,hψ,hψg⟩ := subsequence (f := fun r => u (φ r) i) (fun r => h _ _)
      refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hj'
      · subst j
        exact ⟨g,hψg⟩
      obtain ⟨g',hg'⟩ := hg j hj'
      exact ⟨g',hg'.subseq hψ⟩
  obtain ⟨φ,hφ,hg⟩ := hs Finset.univ
  choose g h₁ using fun i => hg i (Finset.mem_univ _)
  exact ⟨φ,g,hφ,h₁⟩


end Cut.Sard

end StationaryEnds.RiemannianAppendix
