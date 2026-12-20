module

public import StationaryEnds.Completeness.AffineEquation

/-!
# Horizontal lifts of rest-space geodesics

On a horizontal velocity the squared time form has vanishing
position derivative. Its first variation in velocity also vanishes,
so the spatial Euler–Lagrange equation is the rest-space equation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


include S in
lemma Field.horizontal_derivative (x u w : Event) (hu : clock A x u = 0) :
    fderiv ℝ (metric g v A) x w u u = fderiv ℝ (rest g v) x.2 w.2 u.2 u.2 := by
  let q (t : ℝ) := x + t • w
  have hq : HasDerivAt q w 0 := by
    simpa [q] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hy : HasDerivAt (fun t => (q t).2) w.2 0 :=
    (snd ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt _ hq
  have ha := (S.shift.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hy
  have hc := (ha.clm_apply (hasDerivAt_const (0:ℝ) u.2)).const_add u.1
  have hn := (S.norm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hy
  have hr := (S.smooth_rest.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hy
  have hd := (hn.neg.mul (hc.mul hc)).add
    ((hr.clm_apply (hasDerivAt_const (0:ℝ) u.2)).clm_apply (hasDerivAt_const (0:ℝ) u.2))
  have hb := (S.smooth_metric.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hq
  have he := ((hb.clm_apply (hasDerivAt_const (0:ℝ) u)).clm_apply
    (hasDerivAt_const (0:ℝ) u)).unique hd
  rw [clock_apply] at hu
  simpa [q,hu] using he

def horizontal (A : Form) (q u : ℝ → E3) (t : ℝ) : Event :=
  (-A (q t) (u t),u t)

def lifted (τ : ℝ → ℝ) (q : ℝ → E3) (t : ℝ) : Event := (τ t,q t)

variable {τ : ℝ → ℝ} {q u : ℝ → E3} {t : ℝ}

lemma clock_horizontal (A : Form) (τ : ℝ → ℝ) (q u : ℝ → E3) (t : ℝ) :
    clock A (lifted τ q t) (horizontal A q u t) = 0 := neg_add_cancel _

lemma rest_pair (g : E3 → Bil3) (v : E3 → ℝ) (A : Form)
    (τ : ℝ → ℝ) (q u : ℝ → E3) (t : ℝ) (w : Event) :
    metric g v A (lifted τ q t) (horizontal A q u t) w =
      rest g v (q t) (u t) w.2 := by
  rw [metric_apply,clock_horizontal,zero_mul,mul_zero,zero_add]
  rfl

lemma rest_euler (C : MetricConnection g) (hq : HasDerivAt q (u t) t)
    (hu : HasDerivAt u (-(C.Γ (q t) (u t) (u t))) t) (w : E3) :
    HasDerivAt (fun s => g (q s) (u s) w) (fderiv ℝ g (q t) w (u t) (u t) / 2) t := by
  have hb := (C.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hq
  refine ((hb.clm_apply hu).clm_apply (hasDerivAt_const t w)).congr_deriv ?_
  simp only [Function.comp_apply,add_apply,map_zero,add_zero,map_neg,neg_apply]
  linarith [C.koszul (q t) (u t) (u t) w]

theorem Field.horizontal_affine (hq : HasDerivAt q (u t) t)
    (hu : HasDerivAt u (-(S.restConnection.Γ (q t) (u t) (u t))) t)
    (hτ : HasDerivAt τ (-A (q t) (u t)) t) :
    AffineAt (metric g v A) (lifted τ q) (horizontal A q u) t := by
  have ha := (S.shift.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hq
  refine ⟨hτ.prodMk hq,((ha.clm_apply hu).neg.prodMk hu).differentiableAt,fun w => ?_⟩
  simp only [rest_pair,S.horizontal_derivative _ _ _ (clock_horizontal _ _ _ _ _)]
  exact rest_euler S.restConnection hq hu w.2

end StationaryEnds.Completeness.Spacetime
