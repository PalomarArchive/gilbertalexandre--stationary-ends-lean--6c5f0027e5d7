module

public import StationaryEnds.Completion.SurfaceMetricLayer
public import StationaryEnds.Completion.SurfacePoisson

/-!
# The weighted transition for a physical level

Inserting both density factors makes the approximate identity symmetric
with respect to the reference area. Intrinsic Stokes identifies its mass
with the column integral of the regular residual.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g} {σ : Measure S}
  {f ρ : E3 → ℝ} {B L : ℝ} {t : Time}

def weightedSource (g : E3 → Bil3) (ρ : E3 → ℝ) (t : ℝ) (x y : E3) :=
  ρ x * ρ y * metricSource g t x y

def weightedKernel (C : MetricConnection g) (f ρ : E3 → ℝ) (B : ℝ) (t : ℝ) (x y : E3) :=
  ρ x * ρ y * metricKernel C f B t x y

namespace MetricBalance

variable (W : MetricBalance C f S σ ρ)

include W in
theorem weight_cont : Continuous (fun x : S => ρ x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (W.density _ x.property).1.continuousAt.comp (x := x) continuousAt_subtype_val

include W in
theorem weight_tame (G : Bounded S (normal f) L) :
    Tame S (normal f) (fun _ x y => ρ x * ρ y) := by
  refine G.tame ?_
  intro t _ x hx y hy
  exact (((W.density _ hx).1).comp
    (f := fun p : ℝ × E3 × E3 => p.2.1) (t,x,y) (by fun_prop)).mul
      (((W.density _ hy).1).comp (f := fun p : ℝ × E3 × E3 => p.2.2) _ (by fun_prop))

end MetricBalance

theorem Joint.continuous {F : PairSpace → ℝ} (h : Joint S F) :
    Continuous (fun p : S × S => F (p.1,p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (h _ p.1.property _ p.2.property).continuousAt.comp
    (f := fun z : S × S => (z.1.val,z.2.val)) (x := p) (by fun_prop)

namespace MetricBalance

variable (W : MetricBalance C f S σ ρ) (G : Bounded S (normal f) L)
  (H : FluxBound S C f B)

include W H in
theorem measurable :
    Measurable (fun p : S × S => weightedKernel C f ρ B start p.1 p.2) := by
  have h₁ : Measurable (fun p : S × S => radialTrace C f p.1 p.2) :=
    H.level.trace_short.smooth.continuous.measurable
  have h₂ : Measurable (fun p : S × S => radialSquare C f p.1 p.2) :=
    H.level.square_joint.continuous.measurable
  have h₃ : Measurable (fun p : S × S => spanSq g p.1 p.2) :=
    (span_short C S).smooth.continuous.measurable
  have h₄ := (H.level.tail_joint (adjust_smooth (16*B))).continuous.measurable
  have h₅ := W.weight_cont.measurable
  exact ((h₅.comp measurable_fst).mul (h₅.comp measurable_snd)).mul
    (((h₁.div (h₃.add measurable_const)).sub
      (measurable_const.mul (h₂.div ((h₃.add measurable_const).pow_const (2:ℕ))))).sub h₄)

def residual : PositiveKernel S (normal f) where
  K := weightedKernel C f ρ B
  tame := (W.weight_tame G).mul (H.level.defect_tame (adjust_smooth _))
  swap := by
    have hf : Tame S (normal f) (fun _ x y => ρ y * ρ x) := by
      simpa only [mul_comm] using W.weight_tame G
    exact hf.mul (H.level.defect_swap (adjust_smooth _))
  measurable := W.measurable H
  nonneg _ hx _ hy := mul_nonneg
    (mul_nonneg (W.density _ hx).2.le (W.density _ hy).2.le) (H.nonneg hx hy)
  minor := by
    obtain ⟨r,hr,h⟩ := H.minor
    have := isCompact_iff_compactSpace.mp G.compact
    have := isConnected_iff_connectedSpace.mp G.connected
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty W.weight_cont.continuousOn
    have hp := (W.density _ z.property).2
    refine ⟨r,hr,ρ z * ρ z * (1/2),by positivity,fun x hx y hy hxy => ?_⟩
    exact mul_le_mul (mul_le_mul (hz (mem_univ (⟨x,hx⟩ : S))) (hz (mem_univ (⟨y,hy⟩ : S)))
      hp.le (W.density _ hx).2.le) (h x hx y hy hxy) (by norm_num)
      (mul_nonneg (W.density _ hx).2.le (W.density _ hy).2.le)

include W in
theorem source_cont (ht : 0 < t.val) (x : E3) :
    Continuous (fun y : S => weightedSource g ρ t x y) := by
  have hc : Continuous (fun y : S => spanSq g x y) := by
    simp_rw [spanSq_swap g x]
    exact (spanSq_smooth C x).continuous.comp continuous_subtype_val
  exact (continuous_const.mul W.weight_cont).mul
    (continuous_const.div ((hc.add continuous_const).pow 2)
      (fun y => pow_ne_zero _ (add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht).ne'))

include W G H in
theorem source_eq (ht : 0 < t.val) (x : S) :
    (∫ y : S, weightedSource g ρ t x y ∂σ) = (W.residual G H).column σ t x := by
  have := W.finite
  have hV := adjust_smooth (16*B)
  have ht' : t.val ∈ Ioc (0:ℝ) 1 := ⟨ht,t.property.2⟩
  have hi := compact_integrable (σ := σ) G.compact (W.source_cont ht x)
  have hj := compact_integrable (σ := σ) G.compact
    (joint_positive (W.residual G H).swap.toRegular ht' x)
  have he := W.trace (fun z => metricPotential g (adjust (16*B)) t z x)
    (fun _ _ => (metricPotential_smooth (C := C) hV ht _).contDiffAt.of_le (by simp))
  rw [PositiveKernel.column_eq,← sub_eq_zero,← integral_sub hi hj]
  have hz := congrArg (ρ x * ·) he
  rw [← integral_const_mul,mul_zero] at hz
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) hz
  dsimp only
  rw [H.level.profile y.property x.property hV ht]
  simp only [residual,weightedKernel,metricKernel,weightedSource,metricSource,
    spanSq_swap g x.val y.val]
  ring

include W G H in
theorem mass_limit (x : S) :
    Tendsto (fun n => ∫ y : S, weightedSource g ρ (step n) x y ∂σ)
      atTop (𝓝 ((W.residual G H).column σ start x)) := by
  have hh : Continuous (fun t => (W.residual G H).column σ t x) :=
    (((W.residual G H).swap.mild G).slice W.toBalanced G 1 x)
  exact (hh.continuousAt.tendsto.comp step_limit).congr'
    (Eventually.of_forall fun n => (W.source_eq G H (step_pos n) x).symm)

end MetricBalance

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
