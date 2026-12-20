module

public import StationaryEnds.MomentPullback

/-!
# The normalization transports the geometric moments

For a fixed origin and frame the new radial fields have exactly the
moments of the original completion, in every rank. For a general origin
the full list is independent of all higher derivatives of the conformal
factor. The first nontrivial change is the centering transformation.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open Filter Topology CoordinateHansen Full4D Hansen Matrix
open scoped ContDiff

noncomputable section

variable {g : Point → Mat} {Ω κ φ M J : Point → ℝ}
  {F L : Point → Point} {v : Point} {n : ℕ}

def normalMoments (g : Point → Mat) (φ κ : Point → ℝ) (F : Point → Point) :=
  ghMoment (normalMetric g κ F) (inverse (normalMetric g κ F)) (normalPotential φ κ F)

theorem Radius.pd_origin (h : Radius g Ω v κ) (i : Fin 3) : pd i κ 0 = v i := by
  unfold pd
  rw [h.2.2.1]
  simp [Pi.single_apply]

theorem Radius.vector (h : Radius g Ω v κ) : originVector κ = WithLp.toLp 2 v := by
  ext i
  exact h.pd_origin i

/-- The analytic coordinate map in the normalization is a literal
pullback of the conformally transformed compact metric and potentials. -/
theorem Normalization.transport (N : Normalization g Ω v κ F L)
    (C : Chart Ω g) (hf : AnalyticAt ℝ φ 0) :
    Pullback (normalMetric g κ F) (inverse (normalMetric g κ F))
      (G g κ 1) (I g κ 1) (normalPotential φ κ F) (potential φ κ 1) F 0 := by
  have A := good C N.radius.1 hf 1
  have ht : AnalyticAt ℝ (potential φ κ 1) (F 0) := by
    rw [N.change.vertex]
    exact A.pot.slice
  have he : potential φ κ 1 ∘ F = normalPotential φ κ F := by
    funext x
    simp [potential, normalPotential]
  refine ⟨⟨N.chart.c3, N.chart.metric, N.chart.inv_an, he ▸ ht.comp N.change.analytic⟩,
    ?_, N.change.analytic, ?_, Filter.EventuallyEq.of_eq he⟩
  · rw [N.change.vertex]
    exact ⟨C.c3.conf (c_an A.k).slice.contDiffAt (c_ne _ _ _),
      fun i j => (A.data.metric i j).slice, fun i j => (A.data.inverse i j).slice, A.pot.slice⟩
  · have h : G g κ 1 = confMetric (scale κ) g := by
      funext x
      simp [G, c, scale, confMetric]
    rw [h]
    exact Filter.EventuallyEq.refl _ _

theorem Normalization.moments (N : Normalization g Ω v κ F L)
    (C : Chart Ω g) (hf : AnalyticAt ℝ φ 0) (n : ℕ) :
    normalMoments g φ κ F n = moment g κ φ n 1 :=
  (N.transport C hf).moments N.change.vertex N.change.jacobian n

theorem Normalization.fixed (N : Normalization g Ω 0 κ F L)
    (C : Chart Ω g) (hf : AnalyticAt ℝ φ 0) :
    normalMoments g φ κ F = ghMoment g (inverse g) φ := by
  funext n
  rw [N.moments C hf]
  exact fixed_origin C N.radius.1 N.radius.2.1 N.radius.pd_origin hf n 1

theorem Normalization.same_origin {κ' : Point → ℝ} {F' L' : Point → Point}
    (N : Normalization g Ω v κ F L) (N' : Normalization g Ω v κ' F' L')
    (C : Chart Ω g) (hf : AnalyticAt ℝ φ 0) :
    normalMoments g φ κ F = normalMoments g φ κ' F' := by
  have H (n : ℕ) (t : ℝ) : moment g κ φ n t = moment g κ' φ n t := by
    induction n generalizing t with
    | zero => rw [monopole g φ N.radius.2.1, monopole g φ N'.radius.2.1]
    | succ n ih =>
      have hd (y : ℝ) : HasDerivAt
          (fun s => moment g κ φ (n + 1) s - moment g κ' φ (n + 1) s) 0 y := by
        have h := (translation C N.radius.1 N.radius.2.1 hf n y).sub
          (translation C N'.radius.1 N'.radius.2.1 hf n y)
        rw [N.radius.vector, N'.radius.vector, ih, sub_self] at h
        exact h
      have h := const_moment hd t
      rw [moment_zero, moment_zero, sub_self] at h
      exact sub_eq_zero.mp h
  funext n
  rw [N.moments C hf, N'.moments C hf, H]

theorem Normalization.least (N : Normalization g Ω v κ F L)
    (C : Chart Ω g) (hf : AnalyticAt ℝ φ 0) (h0 : ∀ k < n, ghMoment g (inverse g) φ k = 0) :
    normalMoments g φ κ F n = ghMoment g (inverse g) φ n := by
  rw [N.moments C hf]
  exact first_rank C N.radius.1 N.radius.2.1 hf h0 1

theorem Normalization.shifted (N : Normalization g Ω v κ F L) (C : Completion Ω M J g)
    (h0 : ∀ k < n, ghMoment g (inverse g) M k = 0 ∧ ghMoment g (inverse g) J k = 0) :
    (castS n (normalMoments g M κ F (n + 1)), castS n (normalMoments g J κ F (n + 1))) =
      shiftedNext (ghMoment g (inverse g) M) (ghMoment g (inverse g) J) n (WithLp.toLp 2 v) := by
  rw [N.moments C.toChart C.mass, N.moments C.toChart C.current, ← N.radius.vector]
  exact shifted_pair C.toChart N.radius.1 N.radius.2.1 C.mass C.current h0

/-- Zero displacement transports the original list to a true radial solution. -/
theorem FullCompletion.marked_normalization (C : FullCompletion Ω M J g) :
    ∃ κ F L, Normalization g Ω 0 κ F L ∧
      normalMoments g M κ F = ghMoment g (inverse g) M ∧
      normalMoments g J κ F = ghMoment g (inverse g) J ∧
      ∃ r > 0, IsRadialEESolution r (normalMetric g κ F) (normalPotential M κ F)
        (normalPotential J κ F) := by
  obtain ⟨k, f, l, N, h⟩ := C.normal_solution 0
  exact ⟨k, f, l, N, N.fixed C.toChart C.mass, N.fixed C.toChart C.current, h⟩

def CenteredAt (g : Point → Mat) (M J : Point → ℝ) (n : ℕ) : Prop :=
  IsCentered (ghMoment g (inverse g) M) (ghMoment g (inverse g) J) n 0

theorem Normalization.centered_iff (N : Normalization g Ω v κ F L) (C : Completion Ω M J g)
    (h0 : ∀ k < n, ghMoment g (inverse g) M k = 0 ∧ ghMoment g (inverse g) J k = 0) :
    CenteredAt (normalMetric g κ F) (normalPotential M κ F) (normalPotential J κ F) n ↔
      IsCentered (ghMoment g (inverse g) M) (ghMoment g (inverse g) J) n (WithLp.toLp 2 v) := by
  have h : shiftedNext (normalMoments g M κ F) (normalMoments g J κ F) n 0 =
      shiftedNext (ghMoment g (inverse g) M) (ghMoment g (inverse g) J) n (WithLp.toLp 2 v) := by
    rw [← N.shifted C h0]
    simp [shiftedNext]
  change IsCentered (normalMoments g M κ F) (normalMoments g J κ F) n 0 ↔ _
  unfold IsCentered
  rw [h, N.least C.toChart C.mass (fun k hk => (h0 k hk).1),
    N.least C.toChart C.current (fun k hk => (h0 k hk).2)]

/-- The unique center is realized geometrically on the same end, with
no restriction on the rank of its first occupied moment. -/
theorem FullCompletion.center (C : FullCompletion Ω M J g)
    (hne : ∃ n, ghMoment g (inverse g) M n ≠ 0 ∨ ghMoment g (inverse g) J n ≠ 0) :
    ∃ n, (ghMoment g (inverse g) M n ≠ 0 ∨ ghMoment g (inverse g) J n ≠ 0) ∧
      (∀ k < n, ghMoment g (inverse g) M k = 0 ∧ ghMoment g (inverse g) J k = 0) ∧
      ∃! v : Point, ∃ κ F L, Normalization g Ω v κ F L ∧
        CenteredAt (normalMetric g κ F) (normalPotential M κ F) (normalPotential J κ F) n ∧
        ∃ r > 0, IsRadialEESolution r (normalMetric g κ F) (normalPotential M κ F)
          (normalPotential J κ F) := by
  obtain ⟨m, h, h0, -, u, hu, hu'⟩ := theorem1_origin_centering
    (fun _ => stfProj_mem _) (fun _ => stfProj_mem _) hne
  refine ⟨m, h, h0, WithLp.ofLp u, ?_, ?_⟩
  · obtain ⟨k, f, l, N, ha⟩ := C.normal_solution (WithLp.ofLp u)
    exact ⟨k, f, l, N, (N.centered_iff C.toCompletion h0).mpr hu, ha⟩
  · rintro w ⟨k, f, l, N, hc, -⟩
    exact congrArg WithLp.ofLp (hu' _ ((N.centered_iff C.toCompletion h0).mp hc))

end

end StationaryEnds.Eikonal
