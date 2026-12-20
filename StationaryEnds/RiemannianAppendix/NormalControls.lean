module

public import StationaryEnds.RiemannianAppendix.LiftHessian
public import StationaryEnds.RiemannianAppendix.CurvatureTower

/-!
# Uniform bounds on the cut tensors

Only the zeroth curvature estimate is needed here. The metric gradient
and all six Hessian entries are bounded using the same normal lifts
used to find the regular level.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace
open Blowdown MetricConnection

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g} {r₀ : ℝ}

namespace MetricConnection

theorem abs_metric_le (C : MetricConnection g) (x u v : E3) :
    |g x u v| ≤ normAt g (x,u) * normAt g (x,v) := by
  obtain ⟨U,hU⟩ := C.exists_orthonormal x
  obtain ⟨u,rfl⟩ := frame_onto hU u
  obtain ⟨v,rfl⟩ := frame_onto hU v
  simp only [normAt,frame_pairing hU,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem norm_axis (f : E3 → ℝ) (x : E3) (i : Fin 3) : normAt g (x,C.axis f x i) = 1 := by
  simp [normAt,C.axis_pair]


def SectionBound (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X) (r₀ M : ℝ) :=
  ∀ f x, r₀ < dist (Φ x) o → |C.sectionCurvature f x| ≤ M / dist (Φ x) o ^ 2

theorem CurvatureTower.section_bound {B : CurvatureTower C} (h : B.Decay Φ o r₀) :
    ∃ M, 0 < M ∧ C.SectionBound Φ o r₀ M := by
  obtain ⟨M,hM,hl⟩ := h 0
  refine ⟨M,hM,fun f x hx => ?_⟩
  have he := hl x hx ![C.axis f x 0,C.axis f x 1,C.axis f x 1]
  rw [B.initial,Fin.prod_univ_three] at he
  change _ ≤ M / dist (Φ x) o ^ 2 * (normAt g (x,C.axis f x 0) *
    normAt g (x,C.axis f x 1) * normAt g (x,C.axis f x 1)) at he
  simp only [norm_axis,mul_one] at he
  unfold sectionCurvature
  refine (C.abs_metric_le _ _ _).trans ?_
  rw [norm_axis,mul_one]
  exact he

end MetricConnection

namespace Cut

variable [MeasurableSpace X]
variable {R a D w M : ℝ} {T : RegularCut o R a D w}

structure NormalAverage (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (A : Smoothing o R a D) : Prop extends SmoothAverage C Φ A where
  lift : ∀ p, R ≤ dist p o → dist p o < 2*R →
    ∃ E : C.Exponential Φ p, A.φ p = Φ ∘ Kernel.chart E a R

def tensorBound (a D M : ℝ) := max (D / (10*a)) (max M (D / (10*a^2)))

theorem tensorBound_pos (a D : ℝ) (hM : 0 < M) : 0 < tensorBound a D M :=
  lt_max_of_lt_right (lt_max_of_lt_left hM)

namespace NormalAverage

variable [BorelSpace X] (h : NormalAverage C Φ T.toSmoothing)
variable (hR : 0 < R) (hw : w ≤ 1) (ha : 0 < a)

include h hR hw ha

theorem derivatives {x : E3} (hx : x ∈ T.strip Φ) :
    T.q (Φ x) ≤ D / (10*a) ∧ ∀ i j, |T.metricHessian C Φ (Φ x) i j| ≤ D / (10*a^2) := by
  have h₀ := T.strip_annulus hR hw hx
  obtain ⟨A,hA⟩ := h.lift (Φ x) h₀.1.le h₀.2
  have hbase : A.F 0 = x := Φ.injective A.base
  have hf : ContDiffAt ℝ ∞ (T.pull Φ) (A.F 0) := by rw [hbase]; exact h.band_smooth hR hw hx
  have hh : Sard.Bound liftOrder D (Kernel.raised A a R (T.pull Φ)) := by
    have hb := T.smooth (Φ x) h₀.1.le h₀.2
    rw [hA] at hb
    exact hb
  constructor
  · rw [h.band_grad hR hw hx]
    simpa only [hbase] using Kernel.raised_grad_bound A hf hh ha
  · intro i j
    simpa only [RegularCut.metricHessian,Φ.symm_apply_apply,hbase] using
      Kernel.raised_hessian_bound A hf hh ha i j

theorem bounds (hr : r₀ < R) (hM : 0 < M) (hκ : C.SectionBound Φ o r₀ M) :
    T.Bounds C Φ (tensorBound a D M) := by
  refine ⟨fun _ hx => (h.derivatives hR hw ha hx).1.trans (le_max_left _ _),?_,
    fun _ hx i j => ((h.derivatives hR hw ha hx).2 i j).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  intro x hx
  have hd := (T.strip_annulus hR hw hx).1
  have hk := hκ (T.pull Φ) x (hr.trans hd)
  have hle : M / dist (Φ x) o ^ 2 ≤ M / R^2 :=
    div_le_div_of_nonneg_left hM.le (by positivity) (pow_le_pow_left₀ hR.le hd.le 2)
  rw [RegularCut.sectional,Φ.symm_apply_apply,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact ((le_div_iff₀ (by positivity)).mp (hk.trans hle)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

end NormalAverage

end Cut

end StationaryEnds.RiemannianAppendix
