module

public import StationaryEnds.RiemannianAppendix.MetricStretch

/-!
# Lipschitz constant of the level projection

Along every short trajectory, integrate the logarithmic derivative
of squared length. Orthogonal projection at the initial point is a
contraction. This yields one bound on all the level projections
independent of the size of an angular chart.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {L : ℝ} (F : GradientFlow C Φ T)
variable (hR : 0 < R) (hD : 0 < D) (hw : 0 < w) (hL : 0 < L)
variable (hb : T.Bounds C Φ L)

def stretchFactor (D w L : ℝ) := exp (rate D w L * width w)

theorem stretchFactor_ge (hw : 0 < w) (hL : 0 < L) (D : ℝ) : 1 ≤ stretchFactor D w L :=
  Real.one_le_exp_iff.mpr (mul_nonneg (rate_nonneg hL D w) (width_pos hw).le)

def project (x : E3) := F.Y.map (x,T.t - T.pull Φ x)

def foot (x : X) := F.toFlow.H (T.t - T.f o x) x

theorem project_apply (x : E3) : Φ (F.project x) = F.foot (Φ x) := by
  simp [foot,project,toFlow,H,RegularCut.pull]

theorem foot_continuous : Continuous F.foot :=
  F.toFlow.cont.comp ((continuous_const.sub T.cont).prodMk continuous_id)

include hw

theorem narrow_strip {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w) : x ∈ T.strip Φ := by
  exact hx.trans ((min_le_left _ _).trans (by linarith))

theorem narrow_flow {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w)
    {t : ℝ} (ht : |t| ≤ width w) : F.Y.map (x,t) ∈ T.strip Φ := by
  have he : F.toFlow.H t (Φ x) = Φ (F.Y.map (x,t)) := by
    simp [toFlow,H]
  change |T.f o (Φ (F.Y.map (x,t))) - T.t| ≤ w/20
  rw [← he,F.toFlow.level hw hx ht]
  change |T.f o (Φ x) - T.t| ≤ width w at hx
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2,show width w ≤ w/100 from min_le_left _ _]



theorem project_smooth {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w) :
    ContDiffAt ℝ ∞ F.project x :=
  F.Y.smooth.contDiffAt.comp x (contDiffAt_id.prodMk
    (contDiffAt_const.sub (F.regular _ (narrow_strip hw hx))))

theorem project_deriv {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w) (u : E3) :
    fderiv ℝ F.project x u = F.Y.spaceD x (T.t - T.pull Φ x)
      (u - fderiv ℝ (T.pull Φ) x u • C.normalized (T.pull Φ) x) := by
  have hs := narrow_strip hw hx
  have he := ((F.regular _ hs).differentiableAt (by simp)).hasFDerivAt
  have hp := (hasFDerivAt_id x).prodMk ((hasFDerivAt_const T.t x).sub he)
  have hh := (F.Y.smooth.differentiable (by simp) _).hasFDerivAt.comp x hp
  have hq := DFunLike.congr_fun hh.fderiv u
  change fderiv ℝ F.project x u = fderiv ℝ F.Y.map (x,T.t - T.pull Φ x)
    (u,(0 - fderiv ℝ (T.pull Φ) x u)) at hq
  rw [hq,F.Y.full,map_sub,map_smul,← (F.agree _ hs).self_of_nhds,F.Y.carry F.smooth,
    zero_sub,neg_smul,← sub_eq_add_neg]

include hR hD hL hb

theorem energy_bound {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w)
    (u : E3) {t : ℝ} (ht : |t| ≤ width w) :
    F.Y.energy g x u t ≤ stretchFactor D w L ^ 2 * g x u u := by
  by_cases hu : u = 0
  · simp [hu,Evolutions.FullFlow.energy]
  let I := Icc (-width w) (width w)
  let f := fun s => log (F.Y.energy g x u s)
  have hd (s : ℝ) : DifferentiableAt ℝ f s :=
    ((F.Y.energy_deriv F.smooth C x u s).log (F.Y.energy_pos F.smooth C x hu s).ne').differentiableAt
  have hg : ∀ s ∈ I, ‖deriv f s‖ ≤ 2 * rate D w L := by
    intro s hs
    have he := F.Y.energy_pos F.smooth C x hu s
    rw [Real.norm_eq_abs,((F.Y.energy_deriv F.smooth C x u s).log he.ne').deriv,
      abs_div,abs_of_pos he,div_le_iff₀ he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (F.stretch hR hD hw hL hb (F.narrow_flow hw hx (abs_le.mpr hs)) _) (by norm_num)
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (width_pos hw).le)
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hd s) hg h₀ (abs_le.mp ht)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hh
  have he : f t - f 0 ≤ 2 * rate D w L * width w :=
    (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left ht
      (mul_nonneg (by norm_num) (rate_nonneg hL D w))))
  have hb' := Real.exp_le_exp.mpr he
  unfold f at hb'
  rw [Real.exp_sub,Real.exp_log (F.Y.energy_pos F.smooth C x hu t),
    Real.exp_log (F.Y.energy_pos F.smooth C x hu 0),div_le_iff₀ (F.Y.energy_pos F.smooth C x hu 0),
    F.Y.initial_energy,mul_assoc,two_mul,Real.exp_add,← pow_two] at hb'
  exact hb'

theorem project_bound {x : E3} (hx : |T.pull Φ x - T.t| ≤ width w)
    (u : E3) : normAt g (F.project x,fderiv ℝ F.project x u) ≤
      stretchFactor D w L * normAt g (x,u) := by
  have hp := F.positive _ (narrow_strip hw hx)
  let t := T.t - T.pull Φ x
  have ht : |t| ≤ width w := by rw [show t = T.t - T.pull Φ x from rfl,abs_sub_comm]; exact hx
  have hh := F.energy_bound hR hD hw hL hb hx
    (u - fderiv ℝ (T.pull Φ) x u • C.normalized (T.pull Φ) x) ht
  have hk := hh.trans (mul_le_mul_of_nonneg_left (C.orthogonal_projection hp u)
    (sq_nonneg _))
  have hpos : 0 ≤ stretchFactor D w L := (zero_le_one.trans (stretchFactor_ge hw hL D))
  rw [F.project_deriv hw hx,normAt,normAt]
  have he := Real.sqrt_le_sqrt hk
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hpos] at he
  exact he

end Cut.GradientFlow

end StationaryEnds.RiemannianAppendix
