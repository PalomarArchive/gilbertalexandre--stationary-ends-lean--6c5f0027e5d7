module

public import StationaryEnds.Completion.HansenEstimates

/-!
# Curvature decay from the Hansen potentials

Tangency to the target hyperboloid gives a rational formula for the
stress. We estimate its Cartesian derivatives and recover every component
of the three-dimensional curvature from the mixed Schouten tensor.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix Bernstein
open ADM (infinity)
open scoped ContDiff

variable {Q : MetricField} {Z : Pair}


noncomputable def sheetD (Z : Pair) (x : R3) : ℝ :=
  1 + 4 * ((Z 0 x)^2 + (Z 1 x)^2)

noncomputable def sheetN (Z : Pair) (i : Fin 3) (x : R3) : ℝ :=
  Z 0 x * dd i (Z 0) x + Z 1 x * dd i (Z 1) x

theorem physicalY_norm (Z : Pair) (z : Coords) :
    minkowski21L (physicalY Z z) (physicalY Z z) = -1/4 := by
  rw [minkowski21L_apply,minkowski21,← sq,← sq,← sq,physicalY_sheet]
  exact ernst_hyperboloid _ _

theorem physicalY_tangent {x : R3} (h : DifferentiableAt ℝ (physicalY Z) (vec x))
    (i : Fin 3) : physicalY Z (vec x) 2 * pd i (physicalY Z) (vec x) 2 = sheetN Z i x := by
  have hb := fderiv_bil_apply minkowski21L h.hasFDerivAt h.hasFDerivAt (Pi.single i 1)
  rw [show (fun y => minkowski21L (physicalY Z y) (physicalY Z y)) =
    fun _ => -1/4 from funext (physicalY_norm Z),fderiv_const_apply,
    _root_.zero_apply,minkowski21L_symm (fderiv ℝ (physicalY Z) (vec x) _)] at hb
  have ht : minkowski21L (physicalY Z (vec x)) (pd i (physicalY Z) (vec x)) = 0 := by
    rw [pd]; linarith
  rw [minkowski21L_apply,minkowski21,pd_comp_component h i 0,
    pd_comp_component h i 1] at ht
  change Z 0 x * pd i (inCoords (Z 0)) (vec x) + Z 1 x * pd i (inCoords (Z 1)) (vec x) -
    physicalY Z (vec x) 2 * pd i (physicalY Z) (vec x) 2 = 0 at ht
  rw [pd_inCoords,pd_inCoords] at ht
  exact (sub_eq_zero.mp ht).symm

theorem physicalY_stress {x : R3} (h : DifferentiableAt ℝ (physicalY Z) (vec x)) (i j : Fin 3) :
    stressT minkowski21L (physicalY Z) i j (vec x) =
      2 * (dd i (Z 0) x * dd j (Z 0) x + dd i (Z 1) x * dd j (Z 1) x -
        (sheetD Z x)⁻¹ * (4 * (sheetN Z i x * sheetN Z j x))) := by
  have hp : 0 < sheetD Z x := by unfold sheetD; positivity
  have hχ : 4 * (physicalY Z (vec x) 2)^2 = sheetD Z x := by
    change 4 * (√(sheetD Z x)/2)^2 = sheetD Z x
    rw [div_pow,Real.sq_sqrt hp.le]
    ring
  have he : pd i (physicalY Z) (vec x) 2 * pd j (physicalY Z) (vec x) 2 =
      (sheetD Z x)⁻¹ * (4 * (sheetN Z i x * sheetN Z j x)) := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_inv_cancel_left₀ hp.ne',← physicalY_tangent h i,← physicalY_tangent h j,← hχ]
    ring
  rw [stressT,minkowski21L_apply,minkowski21,he,pd_comp_component h i 0,
    pd_comp_component h i 1,pd_comp_component h j 0,pd_comp_component h j 1]
  change 2 * (pd i (inCoords (Z 0)) (vec x) * pd j (inCoords (Z 0)) (vec x) +
    pd i (inCoords (Z 1)) (vec x) * pd j (inCoords (Z 1)) (vec x) - _) = _
  simp only [pd_inCoords]
  rfl

theorem FlatChart.improved_ricci {β : ℝ} (h : FlatChart Q) (hp : 0 < β)
    (hz : ∀ k, Growth cartesian (-β) (Z k))
    (hs : ∀ᶠ y in infinity, ∀ k, ContDiffAt ℝ ∞ (Z k) y)
    (ho : ∀ᶠ y in infinity, PhysicalOrbit Q Z (vec y))
    (i j : Fin 3) : Bernstein.Rate (2+2*β) (fun y =>
      ricci (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) i j (vec y)) := by
  have hr (k : Fin 2) : Bernstein.Rate β (Z k) := fun n => h.estimate_hansen hz hs ho n k
  have hw (k : Fin 2) : Bernstein.Rate 0 (Z k) :=
    fun n => (hr k n).weaken (by linarith)
  have hd : Bernstein.Rate 0 (sheetD Z) := by
    unfold sheetD
    simp only [sq]
    exact (Bernstein.Rate.const 1).add (((rate_zero_mul (hw 0) (hw 0)).add
      (rate_zero_mul (hw 1) (hw 1))).scale 4)
  have ht (k : Fin 2) : Tendsto (Z k) infinity (𝓝 0) :=
    (hz k).tendsToZero (neg_neg_of_pos hp)
  have hl : Tendsto (sheetD Z) infinity (𝓝 1) := by
    have he := tendsto_const_nhds (x := (1:ℝ)) |>.add
      (tendsto_const_nhds (x := (4:ℝ)) |>.mul (((ht 0).pow 2).add ((ht 1).pow 2)))
    unfold sheetD
    simpa using he
  have hn (a : Fin 3) : Bernstein.Rate (β+1) (sheetN Z a) :=
    (rate_zero_mul (hw 0) ((hr 0).der a)).add (rate_zero_mul (hw 1) ((hr 1).der a))
  rw [show 2+2*β = β+1+(β+1) by ring]
  refine ((((((hr 0).der i).mul ((hr 0).der j)).add
    (((hr 1).der i).mul ((hr 1).der j))).sub
      (rate_zero_mul (rate_inv hd hl) (((hn i).mul (hn j)).scale 4))).scale 2).congr ?_
  filter_upwards [hs,ho] with y hy hq
  have hc : DifferentiableAt ℝ (physicalY Z) (vec y) :=
    (physicalY_smooth (fun k => ((hy k).of_le (by norm_num :
      (2:WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (vec y) coordMap.contDiff.contDiffAt)).differentiableAt (by norm_num)
  rw [hq.ric,physicalY_stress hc]

abbrev Array4 := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

noncomputable def raised (G H : Coords → Mat3) (z : Coords) : Array4 :=
  fun k l i j => (curvMat (chrArr G H z) (dchrArr G H z) i j * H z) k l

theorem raised_ricci (G H : Coords → Mat3) (z : Coords) (l j : Fin 3) :
    mixRic (raised G H z) l j = ∑ b, ricci G H b j z * H z b l := by
  simp only [mixRic,raised,Matrix.mul_apply,ricci,riemann_eq_riemAt,
    riemAt_eq_curvMat,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem raised_weyl {G H : Coords → Mat3} {z : Coords} (h : MetricC3 G H z)
    (k l i j : Fin 3) :
    let P := mixSchouten (raised G H z)
    raised G H z k l i j =
      (if k = i then P l j else 0) + (if l = j then P k i else 0) -
      (if k = j then P l i else 0) - (if l = i then P k j else 0) := by
  apply weyl3_mixed
  · intro k l i j
    let A := curvMat (chrArr G H z) (dchrArr G H z) i j
    have hx : G z * A + Aᵀ * G z = 0 := h.pair_antisymm i j
    have he : A * H z + (A * H z)ᵀ = 0 := by
      calc
        _ = H z * (G z * A + Aᵀ * G z) * H z := by
          rw [Matrix.transpose_mul,h.metricNear.inv_symm,Matrix.mul_add,Matrix.add_mul,
            ← Matrix.mul_assoc (H z) (G z),h.metricNear.inv_mul,Matrix.one_mul,
            Matrix.mul_assoc (H z) (Aᵀ * G z),Matrix.mul_assoc Aᵀ (G z),
            h.metricNear.inv.self_of_nhds,Matrix.mul_one]
        _ = 0 := by rw [hx,Matrix.mul_zero,Matrix.zero_mul]
    exact congrFun (congrFun (eq_neg_of_add_eq_zero_right he) k) l
  · intro k l i j
    rw [raised,raised,curvMat_antisymm _ _ i j,Matrix.neg_mul,Matrix.neg_apply]

theorem raised_lower {G H : Coords → Mat3} {z : Coords} (h : MetricC3 G H z)
    (k l i j : Fin 3) :
    riemann G H k l i j z = ∑ b, raised G H z k b i j * G z b l := by
  rw [riemann_eq_riemAt,riemAt_eq_curvMat]
  unfold raised
  rw [← Matrix.mul_apply,Matrix.mul_assoc,h.metricNear.inv_mul,Matrix.mul_one]

theorem rate_ite {p : ℝ} {f : Scalar} (h : Bernstein.Rate p f)
    (P : Prop) [Decidable P] :
    Bernstein.Rate p (fun x => if P then f x else 0) := by
  by_cases hp : P
  · simpa only [hp,ite_true] using h
  simp only [hp,ite_false]
  exact fun n => Completion.Estimate.zero_fun _ _ _

theorem FlatChart.raised_rate {p : ℝ} (h : FlatChart Q)
    (hr : ∀ k l, Bernstein.Rate p (fun y =>
      ricci (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) k l (vec y)))
    (k l i j : Fin 3) : Bernstein.Rate p (fun y =>
      raised (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) (vec y) k l i j) := by
  let A := fun y => raised (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) (vec y)
  have hm (l j : Fin 3) : Bernstein.Rate p (fun y => mixRic (A y) l j) := by
    simp only [A,raised_ricci]
    apply Bernstein.Rate.sum
    intro b
    exact rate_mul_zero (hr b j) (h.inverse_rate b l)
  have ht : Bernstein.Rate p (fun y => mixScal (A y)) :=
    Bernstein.Rate.sum (g := fun b y => mixRic (A y) b b) (fun b => hm b b)
  have hs (l j : Fin 3) : Bernstein.Rate p (fun y => mixSchouten (A y) l j) := by
    apply (hm l j).sub
    apply rate_ite _ (l=j)
    exact (ht.scale (1/4)).congr (Eventually.of_forall fun _ => by ring)
  apply ((((rate_ite (hs l j) (k=i)).add (rate_ite (hs k i) (l=j))).sub
    (rate_ite (hs l i) (k=j))).sub (rate_ite (hs k j) (l=i))).congr
  filter_upwards [h.regular] with y hy
  exact (raised_weyl hy k l i j).symm

theorem FlatChart.improved_curvature {p : ℝ} (h : FlatChart Q)
    (hr : ∀ k l, Bernstein.Rate p (fun y =>
      ricci (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) k l (vec y)))
    (k l i j : Fin 3) :
    Bernstein.Rate p (metricCurvature Q (fun x => (Q x)⁻¹) k l i j) := by
  have hb := Bernstein.Rate.sum (g := fun b y =>
    raised (inCoords Q) (inCoords (fun x => (Q x)⁻¹)) (vec y) k b i j * Q y b l)
    (fun b => rate_mul_zero (h.raised_rate hr k b i j) (h.rate b l))
  apply hb.congr
  filter_upwards [h.regular] with y hy
  have he := raised_lower hy k l i j
  rw [riemann_inCoords] at he
  exact he.symm

/-- The three-dimensional curvature gains twice the decay rate of the
Hansen potentials relative to the natural curvature scale. -/
theorem FlatChart.estimate_curvature {β : ℝ} (h : FlatChart Q) (hp : 0 < β)
    (hz : ∀ k, Growth cartesian (-β) (Z k))
    (hs : ∀ᶠ y in infinity, ∀ k, ContDiffAt ℝ ∞ (Z k) y)
    (ho : ∀ᶠ y in infinity, PhysicalOrbit Q Z (vec y))
    (n : ℕ) (k l i j : Fin 3) :
    Completion.Estimate cartesian n (-2-2*β) (metricCurvature Q (fun y => (Q y)⁻¹) k l i j) := by
  rw [show -2-2*β = -(2+2*β) by ring]
  exact h.improved_curvature (h.improved_ricci hp hz hs ho) k l i j n

end Ernst

end StationaryEnds.Completion.Coupled
