module

public import StationaryEnds.FourDRicci

/-!
# Flatness in stationary coordinates

The stationary connection for unit lapse and a closed shift is the
horizontal lift of the observer connection. This gives the full Riemann
tensor, including its time component, without requiring a global primitive
for the shift.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix

/-- Vanishing of the coordinate Riemann tensor with the actual inverse metric. -/
def FlatAt {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k l i j, riemann g (fun y => (g y)⁻¹) k l i j x = 0

section Coordinates

variable {n : ℕ} {g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem FlatAt.congr (hx : FlatAt g x) (he : g =ᶠ[𝓝 x] h) : FlatAt h x := by
  intro k l i j
  rw [← riemann_congr he (he.mono fun _ hz => congrArg Inv.inv hz)]
  exact hx k l i j

theorem FlatAt.pull {Φ : (Fin n → ℝ) → Fin n → ℝ} (hf : FlatAt g (Φ x))
    (hg : MetricC3 g (fun y => (g y)⁻¹) (Φ x)) (hh : MetricC3 h (fun y => (h y)⁻¹) x)
    (hΦ : ContDiffAt ℝ 3 Φ x) (he : pullMetric Φ g =ᶠ[𝓝 x] h) :
    FlatAt h x := by
  have hu : ∀ᶠ y in 𝓝 x, (h y)⁻¹ * pullMetric Φ g y = 1 := by
    filter_upwards [he, hh.inv] with y hy hz
    rw [hy]
    exact mul_eq_one_comm.mp hz
  have hm (i j : Fin n) :
      curvMat (chrArr g (fun y => (g y)⁻¹) (Φ x)) (dchrArr g (fun y => (g y)⁻¹) (Φ x)) i j = 0 := by
    ext k l
    rw [← riemAt_eq_curvMat, ← riemann_eq_riemAt, hf, Matrix.zero_apply]
  intro k l i j
  rw [← riemann_congr he (EventuallyEq.refl _ _), riemann_eq_riemAt, riemAt_eq_curvMat,
    curvMat_pull hg hΦ hh.metricNear.diffInv hu]
  simp only [hm, smul_zero, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

private theorem christoffel_unique (G : MetricC3 g h x) (i j : Fin n) (u : Fin n → ℝ)
    (he : ∀ m, (∑ k, u k * g x k m) = 1/2 * (pd i (fun y => g y m j) x +
      pd j (fun y => g y m i) x - pd m (fun y => g y i j) x)) (k : Fin n) :
    christoffel g h k i j x = u k := by
  have hu : (fun r => christoffel g h r i j x) ᵥ* g x = u ᵥ* g x := by
    funext m
    rw [Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, he]
    exact chrAt_lower (dg := fun a => dMat g a x) G.metricNear.inv_symm G.metricNear.inv_mul i j m
  have e := congrArg (fun v => v ᵥ* h x) hu
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, G.inv.self_of_nhds, Matrix.vecMul_one,
    Matrix.vecMul_one] at e
  exact congrFun e k

end Coordinates

section UnitLapse


private noncomputable def unitLift (q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (α : (Fin 3 → ℝ) → Fin 3 → ℝ) :=
  stat4 (fun _ => 1) α q

private noncomputable def timeLift (q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (α : (Fin 3 → ℝ) → Fin 3 → ℝ) (i j : Fin 3) (x : (Fin 3 → ℝ)) :=
  pd i (fun y => α y j) x - ∑ a, α x a * christoffel q (fun y => (q y)⁻¹) a i j x

variable {q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : (Fin 4 → ℝ)}

private theorem unitLift_c3 (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p)) :
    MetricC3 (unitLift q α) (fun z => (unitLift q α z)⁻¹) p := by
  have h := metricC3_stat4 (V := fun _ => 1) (p := p) contDiffAt_const one_ne_zero
    (contDiffAt_pi.mp hα) G
  have he : (fun z => (unitLift q α z)⁻¹) =ᶠ[𝓝 p]
      stat4Inv (fun _ => 1) α (fun y => (q y)⁻¹) := h.inv.mono fun _ hz => Matrix.inv_eq_right_inv hz
  exact ⟨h.smooth, fun i j => (h.smoothInv i j).congr_of_eventuallyEq
    (he.mono fun _ hz => congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hz),
    (he.and h.inv).mono (fun z hz => by
      change (unitLift q α z)⁻¹ = _ ∧ _ at hz
      rw [hz.1]; exact hz.2), h.symm⟩

private theorem unit_time_derivative (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p)) (i j : Fin 4) :
    pd 0 (fun r => unitLift q α r i j) p = 0 :=
  pd_spat_zero (f := fun z => stationaryMetric4D 1 (α z) (q z) i j)
    ((contDiffAt_stationaryMetric4D_entry (V := fun _ => 1) contDiffAt_const one_ne_zero
      (contDiffAt_pi.mp hα) G.smooth i j).differentiableAt (by norm_num))

private theorem unit_spacetime_derivative (q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (hα : ContDiffAt ℝ 3 α (spat p)) (i j : Fin 3) :
    pd i.succ (fun r => unitLift q α r 0 j.succ) p = -pd i (fun y => α y j) (spat p) ∧
    pd i.succ (fun r => unitLift q α r j.succ 0) p = -pd i (fun y => α y j) (spat p) := by
  have ha := (contDiffAt_pi.mp hα j).differentiableAt (by norm_num)
  simp only [unitLift, stat4, stationaryMetric4D_zero_succ, stationaryMetric4D_succ_zero, neg_mul,
    one_mul, pd_neg (hasFDerivAt_spat ha).differentiableAt, pd_spat_succ ha, and_self]

private theorem unit_spatial_derivative (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p)) (a i j : Fin 3) :
    pd a.succ (fun r => unitLift q α r i.succ j.succ) p =
      pd a (fun y => q y i j) (spat p) -
        (pd a (fun y => α y i) (spat p) * α (spat p) j +
          α (spat p) i * pd a (fun y => α y j) (spat p)) := by
  have ha (k : Fin 3) := (contDiffAt_pi.mp hα k).differentiableAt (by norm_num)
  have hq := G.metricNear.diff i j
  have hd := hq.fun_sub ((ha i).fun_mul (ha j))
  simp only [unitLift, stat4, stationaryMetric4D_succ_succ, inv_one, one_mul]
  rw [pd_spat_succ hd, pd_sub hq ((ha i).fun_mul (ha j)), pd_mul (ha i) (ha j)]

private theorem unit_connection_time (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p))
    (hc : ∀ i j, pd i (fun z => α z j) (spat p) = pd j (fun z => α z i) (spat p))
    (k i : Fin 4) :
    christoffel (unitLift q α) (fun z => (unitLift q α z)⁻¹) k 0 i p = 0 ∧
    christoffel (unitLift q α) (fun z => (unitLift q α z)⁻¹) k i 0 p = 0 := by
  have hl := unitLift_c3 G hα
  have e : christoffel (unitLift q α) (fun z => (unitLift q α z)⁻¹) k 0 i p = 0 := by
    apply christoffel_unique hl 0 i (fun _ => 0)
    intro m
    have h00 (a : Fin 4) : pd a (fun z => unitLift q α z 0 0) p = 0 :=
      pd_eventually_const (c := -1) (Eventually.of_forall fun _ => rfl) a
    rw [unit_time_derivative G hα]
    cases i using Fin.cases <;> cases m using Fin.cases
    · simp [h00]
    · simp [h00, unit_time_derivative G hα]
    · simp [h00, unit_time_derivative G hα]
    case succ.succ a b =>
      rw [(unit_spacetime_derivative q hα a b).2, (unit_spacetime_derivative q hα b a).1, hc a b]
      simp
  exact ⟨e, (hl.chrArr_symm k i 0).trans e⟩

private theorem unit_connection_space (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p))
    (hc : ∀ i j, pd i (fun z => α z j) (spat p) = pd j (fun z => α z i) (spat p))
    (i j : Fin 3) (k : Fin 4) :
    christoffel (unitLift q α) (fun z => (unitLift q α z)⁻¹) k i.succ j.succ p =
      Fin.cases (timeLift q α i j (spat p))
        (fun a => christoffel q (fun y => (q y)⁻¹) a i j (spat p)) k := by
  have hl := unitLift_c3 G hα
  apply christoffel_unique hl i.succ j.succ (fun l => Fin.cases (timeLift q α i j (spat p))
    (fun a => christoffel q (fun y => (q y)⁻¹) a i j (spat p)) l)
  intro m
  rw [Fin.sum_univ_succ]
  cases m using Fin.cases with
  | zero =>
    rw [(unit_spacetime_derivative q hα i j).1, (unit_spacetime_derivative q hα j i).1,
      unit_time_derivative G hα, hc j i]
    simp only [unitLift, stat4, stationaryMetric4D_zero_zero, stationaryMetric4D_succ_zero,
      Fin.cases_zero, Fin.cases_succ, timeLift, Fin.sum_univ_three]
    ring
  | succ l =>
    rw [unit_spatial_derivative G hα, unit_spatial_derivative G hα, unit_spatial_derivative G hα,
      hc j i, hc l i, hc l j]
    have he : ∑ a, christoffel q (fun y => (q y)⁻¹) a i j (spat p) * q (spat p) a l =
        1/2 * (pd i (fun y => q y l j) (spat p) + pd j (fun y => q y l i) (spat p) -
          pd l (fun y => q y i j) (spat p)) :=
      chrAt_lower (dg := fun a => dMat q a (spat p)) G.metricNear.inv_symm G.metricNear.inv_mul i j l
    simp only [unitLift, stat4, stationaryMetric4D_zero_succ, stationaryMetric4D_succ_succ,
      Fin.cases_zero, Fin.cases_succ, timeLift, Fin.sum_univ_three, inv_one] at he ⊢
    linear_combination he

private theorem diff_timeLift {x : Fin 3 → ℝ} (G : MetricC3 q (fun y => (q y)⁻¹) x)
    (hα : ContDiffAt ℝ 3 α x) (i j : Fin 3) : DifferentiableAt ℝ (timeLift q α i j) x := by
  have ha := contDiffAt_pi.mp hα
  unfold timeLift
  exact (differentiableAt_pd_of_c2 ((ha j).of_le (by norm_num)) i).fun_sub
    (DifferentiableAt.fun_sum fun a _ =>
      ((ha a).differentiableAt (by norm_num)).fun_mul (G.diff_christoffel a i j))

private theorem timeLift_curvature {x : Fin 3 → ℝ} (G : MetricC3 q (fun y => (q y)⁻¹) x)
    (hα : ContDiffAt ℝ 3 α x) (l i j : Fin 3) :
    pd i (timeLift q α j l) x - pd j (timeLift q α i l) x +
      (∑ a, timeLift q α i a x * christoffel q (fun y => (q y)⁻¹) a j l x) -
      (∑ a, timeLift q α j a x * christoffel q (fun y => (q y)⁻¹) a i l x) =
    -(∑ a, α x a * riemann q (fun y => (q y)⁻¹) a l i j x) := by
  let Γ := christoffel q (fun y => (q y)⁻¹)
  have ha (a : Fin 3) := (contDiffAt_pi.mp hα a).differentiableAt (by norm_num)
  have h₂ : ContDiffAt ℝ 2 (fun z => α z l) x := (contDiffAt_pi.mp hα l).of_le (by norm_num)
  have dp (a b : Fin 3) :
      pd a (timeLift q α b l) x = pd a (pd b (fun z => α z l)) x -
        ∑ k, (pd a (fun z => α z k) x * Γ k b l x + α x k * pd a (Γ k b l) x) := by
    have hd (k : Fin 3) := (ha k).fun_mul (G.diff_christoffel k b l)
    unfold timeLift
    rw [pd_sub (differentiableAt_pd_of_c2 h₂ b) (DifferentiableAt.fun_sum fun k _ => hd k),
      pd_sum _ fun k _ => hd k]
    congr 1
    exact Finset.sum_congr rfl fun k _ => pd_mul (ha k) (G.diff_christoffel k b l) a
  have hproduct (a b : Fin 3) :
      (∑ k, timeLift q α a k x * Γ k b l x) =
        (∑ k, pd a (fun z => α z k) x * Γ k b l x) -
        (∑ s, α x s * ∑ k, Γ s a k x * Γ k b l x) := by
    simp only [timeLift, Γ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [dp, dp, pd_comm h₂ i j, hproduct, hproduct]
  simp only [riemann_eq_riemAt, riemAt, dchrArr, chrArr, Γ, Finset.sum_add_distrib,
    mul_sub, mul_add, Finset.sum_sub_distrib]
  ring

private theorem unitLift_flat (G : MetricC3 q (fun y => (q y)⁻¹) (spat p))
    (hα : ContDiffAt ℝ 3 α (spat p))
    (hc : ∀ᶠ x in 𝓝 (spat p), ∀ i j, pd i (fun z => α z j) x = pd j (fun z => α z i) x)
    (hf : FlatAt q (spat p)) : FlatAt (unitLift q α) p := by
  let Γ := christoffel (unitLift q α) (fun z => (unitLift q α z)⁻¹)
  let C := christoffel q (fun z => (q z)⁻¹)
  have hev : ∀ᶠ r in 𝓝 p,
      (∀ k i, Γ k 0 i r = 0 ∧ Γ k i 0 r = 0) ∧
      (∀ i j, Γ 0 i.succ j.succ r = timeLift q α i j (spat r)) ∧
      ∀ a i j, Γ a.succ i.succ j.succ r = C a i j (spat r) := by
    filter_upwards [eventually_spat G.eventually, eventually_spat (hα.eventually (by simp)),
      eventually_spat hc] with r hg ha hd
    refine ⟨unit_connection_time hg ha hd, ?_, ?_⟩
    · intro i j
      rw [show Γ 0 i.succ j.succ r = _ from unit_connection_space hg ha hd i j 0]
      rfl
    · intro a i j
      rw [show Γ a.succ i.succ j.succ r = _ from unit_connection_space hg ha hd i j a.succ]
      rfl
  have h0 (k i : Fin 4) := (hev.self_of_nhds.1 k i).1
  have h1 (k i : Fin 4) := (hev.self_of_nhds.1 k i).2
  have d0 (a k i : Fin 4) : pd a (Γ k 0 i) p = 0 :=
    pd_eventually_const (hev.mono fun _ hz => (hz.1 k i).1) a
  have d1 (a k i : Fin 4) : pd a (Γ k i 0) p = 0 :=
    pd_eventually_const (hev.mono fun _ hz => (hz.1 k i).2) a
  have h2 (i j : Fin 3) : Γ 0 i.succ j.succ =ᶠ[𝓝 p] fun r => timeLift q α i j (spat r) :=
    hev.mono fun _ hz => hz.2.1 i j
  have h3 (k i j : Fin 3) : Γ k.succ i.succ j.succ =ᶠ[𝓝 p] fun r => C k i j (spat r) :=
    hev.mono fun _ hz => hz.2.2 k i j
  have dt (k i j : Fin 4) : pd 0 (Γ k i j) p = 0 := by
    cases i using Fin.cases with
    | zero => exact d0 _ _ _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact d1 _ _ _
      | succ j =>
        cases k using Fin.cases with
        | zero => rw [pd_congr (h2 i j), pd_spat_zero (diff_timeLift G hα i j)]
        | succ k => rw [pd_congr (h3 k i j), pd_spat_zero (G.diff_christoffel k i j)]
  intro k l i j
  change pd i (Γ k j l) p - pd j (Γ k i l) p +
    (∑ a, Γ k i a p * Γ a j l p) - (∑ a, Γ k j a p * Γ a i l p) = 0
  cases l using Fin.cases with
  | zero => simp [h1, d1]
  | succ l =>
    cases i using Fin.cases with
    | zero => simp [h0, d0, dt]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [h0, d0, dt]
      | succ j =>
        simp only [Fin.sum_univ_succ (n := 3)]
        simp only [h1, zero_mul, zero_add]
        cases k using Fin.cases with
        | zero =>
          rw [pd_congr (h2 j l), pd_congr (h2 i l), pd_spat_succ (diff_timeLift G hα j l),
            pd_spat_succ (diff_timeLift G hα i l)]
          simp only [hev.self_of_nhds.2.1, hev.self_of_nhds.2.2, C,
            timeLift_curvature G hα, hf _ l i j, mul_zero, Finset.sum_const_zero, neg_zero]
        | succ k =>
          rw [pd_congr (h3 k j l), pd_congr (h3 k i l), pd_spat_succ (G.diff_christoffel k j l),
            pd_spat_succ (G.diff_christoffel k i l)]
          simp only [hev.self_of_nhds.2.2]
          exact hf k l i j

/-- A unit stationary norm, closed shift and flat rest metric imply flatness
of the spacetime germ. The observer metric is the literal `q = V⁻¹ γ`. -/
theorem flatAt_stat4 {V : (Fin 3 → ℝ) → ℝ}
    {γ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hV : V =ᶠ[𝓝 (spat p)] fun _ => 1)
    (hα : ContDiffAt ℝ 3 α (spat p))
    (hc : ∀ᶠ x in 𝓝 (spat p), ∀ i j, pd i (fun z => α z j) x = pd j (fun z => α z i) x)
    (G : MetricC3 (fun z => (V z)⁻¹ • γ z) (fun z => ((V z)⁻¹ • γ z)⁻¹) (spat p))
    (hf : FlatAt (fun z => (V z)⁻¹ • γ z) (spat p)) :
    FlatAt (stat4 V α γ) p := by
  refine (unitLift_flat G hα hc hf).congr ?_
  filter_upwards [eventually_spat hV] with z hz
  simp only [unitLift, stat4, hz, inv_one, one_smul]

end UnitLapse

end StationaryEnds
