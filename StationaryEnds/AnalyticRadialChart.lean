module

public import StationaryEnds.AnalyticLinearization
public import StationaryEnds.CompletionComparison
public import StationaryEnds.EikonalDistance

/-!
# The radial chart of an analytic squared-distance function

Linearizing half the gradient gives an analytic parametrization in which
the defining function is homogeneous of degree two. Its Hessian at zero
fixes the homogeneous polynomial. Differentiating the result yields
the exact radial gauge for the pullback metric.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix Unrestricted
open scoped ContDiff

noncomputable section

theorem homogeneous_one {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hd : ∀ i, pd i f 0 = 0) (he : eulerF f =ᶠ[𝓝 0] f) : f =ᶠ[𝓝 0] fun _ => 0 := by
  have h (k : ℕ) : IsO f (k + 2) := by
    induction k with
    | zero => exact isO_two_of_zero_jet hf h0 hd
    | succ k ih =>
      refine isO_succ_of_euler hf (by omega : 2 ≤ k + 2) ih ?_
      exact (isO_zero _).congr ((eulerF_congr he).mono fun _ hx => (sub_eq_zero.mpr hx).symm)
  exact eventuallyEq_zero_of_isO_all hf (fun n => (h n).mono (by omega))

theorem pd_euler {f : Point → ℝ} {x : Point} (hf : AnalyticAt ℝ f x) (i : Fin 3) :
    pd i (eulerF f) x = pd i f x + eulerF (pd i f) x := by
  have ht (j : Fin 3) (_ : j ∈ Finset.univ) :=
    (differentiableAt_coord j x).fun_mul (analyticAt_pd hf j).differentiableAt
  unfold eulerF
  rw [pd_sum _ ht]
  have h (j : Fin 3) : pd i (fun y => y j * pd j f y) x =
      (if j = i then pd j f x else 0) + x j * pd j (pd i f) x := by
    rw [pd_mul (differentiableAt_coord _ _) (analyticAt_pd hf j).differentiableAt, pd_coord,
      pd_comm hf.contDiffAt i j]
    simp
  simp [h, Finset.sum_add_distrib]

theorem homogeneous_two {f : Point → ℝ} (hf : AnalyticAt ℝ f 0)
    (hd : ∀ i, pd i f 0 = 0) (hh : ∀ i j, pd i (pd j f) 0 = 2 * (1 : Mat) i j)
    (he : eulerF f =ᶠ[𝓝 0] fun x => 2 * f x) : f =ᶠ[𝓝 0] radS := by
  have hg (i : Fin 3) : (fun x => pd i f x - 2 * x i) =ᶠ[𝓝 0] fun _ => 0 := by
    have hi := analyticAt_pd hf i
    have ha : AnalyticAt ℝ (fun x : Point => 2 * x i) 0 := by fun_prop
    refine homogeneous_one (hi.sub ha) (by simp [hd]) ?_ ?_
    · intro j
      rw [pd_sub hi.differentiableAt ha.differentiableAt, hh, Matrix.one_apply,
        pd_const_mul (differentiableAt_coord _ _), pd_coord]
      simp [eq_comm]
    · filter_upwards [he.eventuallyEq_nhds, hf.eventually_analyticAt, eulerF_sub_eventually hi ha]
        with x hx hfx hx'
      have hu := pd_congr hx i
      rw [pd_euler hfx, pd_const_mul hfx.differentiableAt] at hu
      have hv : eulerF (fun y => 2 * y i) x = 2 * x i := by
        simp [eulerF, pd_const_mul (differentiableAt_coord _ _), pd_coord]
        ring
      rw [hx', hv]
      linarith
  filter_upwards [he, eventually_all.mpr hg] with x hx hy
  have hl (i) : pd i f x = 2 * x i := sub_eq_zero.mp (hy i)
  rw [eulerF] at hx
  simp only [hl, mul_left_comm (x _) (2 : ℝ), ← Finset.mul_sum, ← sq] at hx
  rw [radS_eq_sum]
  linarith


variable {g : Point → Mat} {Ω M J κ : Point → ℝ} {G F : Point → Point}

theorem Chart.completed (h : Chart Ω g) : Comparison.Completed g (inverse g) Ω :=
  ⟨⟨fun i j => (h.metric i j).contDiffAt, fun i j => (h.inv_an i j).contDiffAt,
    h.c3.inv, h.symm⟩, h.base, h.an.contDiffAt, h.pos, h.value, h.grad, h.second⟩

theorem Chart.rescale (h : Chart Ω g) (hk : AnalyticAt ℝ κ 0) (h0 : κ 0 = 0) :
    Chart (defining Ω κ) (confMetric (scale κ) g) := by
  have hs : AnalyticAt ℝ (scale κ) 0 := (analyticAt_const.mul hk).rexp
  have he : AnalyticAt ℝ (fun x => Real.exp (κ x)) 0 := hk.rexp
  refine ⟨fun i j => hs.mul (h.metric i j), ?_, by simp [confMetric, scale, h0, h.base],
    he.mul h.an, h.pos.mono fun _ hx => mul_pos (Real.exp_pos _) hx,
    by simp [defining, h.value], ?_, ?_⟩
  · filter_upwards [h.symm] with x hx
    rw [confMetric, Matrix.transpose_smul, hx]
  · intro i
    unfold defining
    rw [pd_mul he.differentiableAt h.an.differentiableAt, h.value, h.grad]
    ring
  · intro i j
    unfold defining
    rw [h.completed.product_hessian he.contDiffAt, h0, Real.exp_zero, mul_one]

theorem jac_action {x : Point} (hd : DifferentiableAt ℝ G x) (v : Point) :
    jacMat G x *ᵥ v = fderiv ℝ G x v := by
  ext i
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp
    x hd.hasFDerivAt
  change _ = ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (fderiv ℝ G x)) v
  rw [← hp.fderiv, fderiv_apply_eq_sum_pd]
  change (∑ j, pd j (fun z => G z i) x * v j) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm (pd j (fun z => G z i) x) (v j)

theorem Change.jacobian (hg : Change G F) : jacMat G 0 = 1 := by
  ext i j
  rw [jacMat_apply_eq hg.analytic.differentiableAt, hg.frame.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

def radialField (g : Point → Mat) (Ω : Point → ℝ) (x : Point) : Point :=
  (1 / 2 : ℝ) • gradient Ω (inverse g) x

theorem Chart.linearization (h : Chart Ω g) :
    ∃ G F, Change G F ∧ ∀ᶠ x in 𝓝 0, fderiv ℝ G x x = radialField g Ω (G x) := by
  refine linearize (fun i => h.remainder_an i) ?_
  exact fun i => (vanishes_iff_isO (h.remainder_an i)).mpr (h.remainder_order i)

theorem Chart.defining_in_chart (h : Chart Ω g) (hs : SquaredDistance g Ω)
    (hg : Change G F)
    (he : ∀ᶠ x in 𝓝 0, fderiv ℝ G x x = radialField g Ω (G x)) :
    (fun x => Ω (G x)) =ᶠ[𝓝 0] radS := by
  have hΩ : AnalyticAt ℝ Ω (G 0) := by rw [hg.vertex]; exact h.an
  refine homogeneous_two (hΩ.comp hg.analytic) (fun i => ?_) (fun i j => ?_) ?_
  · change pd i (fun x => Ω (G x)) 0 = _
    rw [pd_comp hΩ.differentiableAt hg.analytic.differentiableAt]
    simp [hg.vertex, h.grad]
  · change pd i (pd j (fun x => Ω (G x))) 0 = _
    rw [h.completed.pull_hessian hg.analytic.contDiffAt hg.vertex, hg.jacobian,
      Matrix.transpose_one, Matrix.one_mul]
  · have hen := (squared_distance_iff h.base h.metric h.inv_an (h.c3.inv.and h.symm) h.an
      h.value h.grad h.pos).mp hs
    filter_upwards [hg.analytic.eventually_analyticAt, hg.tends.eventually h.an.eventually_analyticAt,
      he, hg.tends.eventually hen] with x hx hy he' hs'
    rw [eulerF_eq_fderiv, fderiv_fun_comp _ hy.differentiableAt hx.differentiableAt,
      ContinuousLinearMap.comp_apply, he', radialField, map_smul, smul_eq_mul, fderiv_dot,
      dotProduct_comm, ← energy_dot, hs']
    ring


theorem Chart.gauge_in_chart (h : Chart Ω g) (hs : SquaredDistance g Ω)
    (hg : Change G F)
    (he : ∀ᶠ x in 𝓝 0, fderiv ℝ G x x = radialField g Ω (G x)) :
    ∀ᶠ x in 𝓝 0, pullMetric G g x *ᵥ x = x := by
  have hr := h.defining_in_chart hs hg he
  filter_upwards [hg.analytic.eventually_analyticAt, hg.tends.eventually h.an.eventually_analyticAt,
    he, hg.tends.eventually h.c3.inv, hr.eventuallyEq_nhds] with x hx hy he' hi hs'
  rw [pullMetric, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jac_action hx.differentiableAt,
    he', radialField, gradient, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec,
    Matrix.mulVec_smul]
  ext i
  have hd := pd_congr hs' i
  rw [pd_comp hy.differentiableAt hx.differentiableAt,
    show radS = sqR from funext radS_eq_sqR, pd_sqR] at hd
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    covector] at hd ⊢
  linarith

theorem Chart.pull_analytic (h : Chart Ω g) (hg : Change G F) (i j : Fin 3) :
    AnalyticAt ℝ (fun x => pullMetric G g x i j) 0 := by
  have hJ (a b : Fin 3) : AnalyticAt ℝ (fun x => jacMat G x a b) 0 :=
    analyticAt_pd (ContDiffAt.analyticAt (contDiffAt_pi.mp hg.analytic.contDiffAt a)) b
  have hq (a b : Fin 3) : AnalyticAt ℝ (fun x => g (G x) a b) 0 :=
    AnalyticAt.comp (f := G) (g := fun y => g y a b)
      (by rw [hg.vertex]; exact h.metric a b) hg.analytic
  simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ =>
    (Finset.analyticAt_fun_sum _ fun b _ => (hJ b i).mul (hq b a)).mul (hJ a j)

theorem Chart.pull_chart (h : Chart Ω g) (hg : Change G F) : Chart radS (pullMetric G g) := by
  refine ⟨h.pull_analytic hg, ?_, ?_, analyticAt_radS,
    eventually_mem_nhdsWithin.mono fun _ hn => radS_pos hn, by simp [radS], ?_, ?_⟩
  · filter_upwards [hg.tends.eventually h.symm] with x hx
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hx,
      Matrix.mul_assoc]
  · rw [pullMetric, hg.vertex, h.base, hg.jacobian, Matrix.transpose_one, Matrix.one_mul,
      Matrix.one_mul]
  · intro i
    rw [show radS = sqR from funext radS_eq_sqR, pd_sqR]
    simp
  · intro i j
    rw [show radS = sqR from funext radS_eq_sqR, show pd j sqR = fun x => 2 * x j from
      funext fun x => pd_sqR x j, pd_const_mul (differentiableAt_coord j _), pd_coord]
    simp [Matrix.one_apply, eq_comm]


theorem Chart.first_zero_of_gauge (h : Chart Ω g)
    (hx : ∀ᶠ x in 𝓝 0, g x *ᵥ x = x) (a l i : Fin 3) : pd a (fun y => g y l i) 0 = 0 := by
  have hr (a l i : Fin 3) : pd i (fun y => g y l a) 0 = -pd a (fun y => g y l i) 0 := by
    have hev : (fun y => ∑ j, dMat g i y l j * y j) =ᶠ[𝓝 0]
        fun y => (if l = i then (1 : ℝ) else 0) - g y l i := by
      filter_upwards [hx.eventually_nhds, h.c3.eventually] with y hy hc
      exact gauge_pd hc.metricNear.diff hy i l
    have hd (j) : DifferentiableAt ℝ (fun y => dMat g i y l j) 0 :=
      (analyticAt_pd (h.metric l j) i).differentiableAt
    have he := pd_congr hev a
    rw [pd_sum (f := fun j y => dMat g i y l j * y j) _
        (fun j _ => (hd j).fun_mul (differentiableAt_coord j 0)),
      pd_sub (differentiableAt_const _) (h.metric l i).differentiableAt,
      pd_const_fun, zero_sub] at he
    simp only [pd_mul (hd _) (differentiableAt_coord _ _), pd_coord, Pi.zero_apply, mul_zero,
      zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    simpa [dMat] using he
  have hs (a l i : Fin 3) : pd a (fun y => g y l i) 0 = pd a (fun y => g y i l) 0 :=
    pd_congr (h.symm.mono fun _ hy => symm_apply_of_transpose hy l i) a
  linarith [hr a l i, hs i l a, hr l a i, hs l a i, hr a i l, hs a l i]

/-- The metric in the new compact chart, and a rescaled compact potential. -/
def normalMetric (g : Point → Mat) (κ : Point → ℝ) (G : Point → Point) :=
  pullMetric G (confMetric (scale κ) g)

def normalPotential (M κ : Point → ℝ) (G : Point → Point) (x : Point) :=
  Real.exp (-(κ (G x)) / 2) * M (G x)

structure Normalization (g : Point → Mat) (Ω : Point → ℝ) (v : Point)
    (κ : Point → ℝ) (G F : Point → Point) : Prop where
  radius : Radius g Ω v κ
  change : Change G F
  defining_eq : (fun x => defining Ω κ (G x)) =ᶠ[𝓝 0] radS
  chart : Chart radS (normalMetric g κ G)
  gauge : ∀ᶠ x in 𝓝 0, normalMetric g κ G x *ᵥ x = x

theorem Chart.normalize (h : Chart Ω g) {v : Point} (hr : Radius g Ω v κ) :
    ∃ G F, Normalization g Ω v κ G F := by
  have hs := h.rescale hr.1 hr.2.1
  obtain ⟨G, F, hg, he⟩ := hs.linearization
  exact ⟨G, F, hr, hg, hs.defining_in_chart hr.2.2.2 hg he, hs.pull_chart hg,
    hs.gauge_in_chart hr.2.2.2 hg he⟩

/-- Construct an actual analytic radial chart for every choice of origin and frame. -/
theorem Completion.normalization (h : Completion Ω M J g) (v : Point) :
    ∃ κ G F, Normalization g Ω v κ G F := by
  obtain ⟨κ, hr, -⟩ := h.radius v
  exact ⟨κ, h.toChart.normalize hr⟩

end

end StationaryEnds.Eikonal
