module

public import StationaryEnds.Completion.SurfaceMetricPotential
public import StationaryEnds.Completion.SurfaceProjected
public import StationaryEnds.Completion.SurfaceLaplacian

/-!
# Acting on a layer by the physical Laplacian

Transferring the inner derivative gives continuity down to the singular
kernel. For positive regularization both projected derivatives can
instead be taken inside the integral.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g} {σ : Measure S}
  {N : E3 → E3} {f : E3 → ℝ} {x : E3} {V : ℝ → ℝ} {L : ℝ} {t : Time}

namespace Weight

def metricLayer (C : MetricConnection g) (G : Bounded S N L)
    (hV : ContDiff ℝ ∞ V) : Layer S N where
  P := metricPotential g V
  J := metricMoved g N V
  mild := metricPotential_mild C G hV
  shift i := (metricMoved_tame C G hV i).mild G
  swap := metricPotential_swap g V
  regular := metricPotential_smooth (C := C) hV
  move := metricPotential_move C N hV

variable (b : Weight S)

theorem layer_second_cont (W : Balanced S N σ) (G : Bounded S N L)
    (T : Tube S N) (A : Layer S N) (hx : x ∈ S) (i j : Fin 3) :
    Continuous (fun t => D N i (D N j (b.layer_field T σ A t)) x) := by
  let M := G.toEmbedded
  have hm := T.mem M hx
  have he (t) :
      D N i (D N j (b.layer_field T σ A t)) x =
        D N i (pull T σ (A.J j) b.base t) x +
        D N i (pull T σ A.P (b.change M j) t) x := by
    have hh : EqOn (D N j (b.layer_field T σ A t)) (b.layer_slope T σ M A j t) S :=
      fun _ hy => b.layer_derivative_eq W G T A j t hy
    have hs := M.D_smooth (b.layer_field_smooth W G A t hm) hx j
    have hu := b.layer_slope_smooth W G A j t hm
    rw [D_congr T M hh (hs.differentiableAt one_ne_zero)
      (hu.differentiableAt one_ne_zero) hx]
    exact D_add (((A.shift j).pull_smooth W G t hm b.base).differentiableAt one_ne_zero)
      ((A.mild.pull_smooth W G t hm (b.change M j)).differentiableAt one_ne_zero) _ _
  simp_rw [he]
  exact ((A.shift j).D_cont W G T hx b.base i).add (A.mild.D_cont W G T hx (b.change M j) i)

theorem metric_cont (W : Balanced S (normal f) σ) (G : Bounded S (normal f) L)
    (T : Tube S (normal f)) (H : MetricLevel C f S) (A : Layer S (normal f)) (hx : x ∈ S) :
    Continuous (fun t => metricLaplace C f (b.layer_field T σ A t) x) := by
  have he (t) := H.laplace_moving hx (b.layer_field_smooth W G A t (T.mem H.toEmbedded hx))
  simp_rw [he]
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (b.layer_second_cont W G T A hx i j)).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul
        (A.mild.D_cont W G T hx b.base i))

def metricPart (g : E3 → Bil3) (N : E3 → E3) (V : ℝ → ℝ) (t : Time) (i : Fin 3) : Family :=
  fun _ x y => D N i (fun z => metricPotential g V t z y) x

theorem metricPart_tame (C : MetricConnection g) (G : Bounded S N L)
    (hV : ContDiff ℝ ∞ V) (ht : 0 < t.val) (i : Fin 3) :
    Tame S N (metricPart g N V t i) := by
  apply G.tame
  intro u _ x hx y hy
  let E := fun p : ℝ × E3 × E3 => project N p.2.1 (ev i)
  let Z := fun p : ℝ × E3 × E3 => spanSq g p.2.1 p.2.2
  have he : together (metricPart g N V t i) = fun p : ℝ × E3 × E3 =>
      ((Z p + t.val)⁻¹ / 2+deriv V (Z p)) *
        ((g p.2.1 (p.2.1-p.2.2) (E p) + g p.2.2 (p.2.1-p.2.2) (E p)) +
        fderiv ℝ g p.2.1 (E p) (p.2.1-p.2.2) (p.2.1-p.2.2) / 2) := by
    funext p
    rw [together,metricPart,D,metricPotential_deriv (C := C) hV ht,spanSq_first C]
  rw [he]
  have dp : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => p.2.1-p.2.2) (u,x,y) := by fun_prop
  have hz : ContDiffAt ℝ 1 Z (u,x,y) :=
    (((span_short C S).smooth x hx y hy).comp (f := Prod.snd)
      (u,x,y) contDiffAt_snd).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hp := add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht
  have hd := ((deriv_smooth hV).of_le (by simp :
    (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hz
  have hv : ContDiffAt ℝ 1 E (u,x,y) :=
    ((G.project_smooth hx (ev i)).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp
      (f := fun p : ℝ × E3 × E3 => p.2.1) (u,x,y) (by fun_prop)
  have h₁ : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => g p.2.1) (u,x,y) :=
    (C.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (f := fun p : ℝ × E3 × E3 => p.2.1) (u,x,y) (by fun_prop)
  have h₂ : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => g p.2.2) (u,x,y) :=
    (C.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (f := fun p : ℝ × E3 × E3 => p.2.2) (u,x,y) (by fun_prop)
  have h₃ : ContDiffAt ℝ 1 (fun p : ℝ × E3 × E3 => fderiv ℝ g p.2.1) (u,x,y) :=
    (C.smooth.fderiv_right (m := 1) (by simp)).contDiffAt.comp (f := fun p : ℝ × E3 × E3 => p.2.1) (u,x,y) (by fun_prop)
  exact ((((hz.add contDiffAt_const).inv hp.ne').div_const 2).add hd).mul
    ((((h₁.clm_apply dp).clm_apply hv).add ((h₂.clm_apply dp).clm_apply hv)).add
      ((((h₃.clm_apply hv).clm_apply dp).clm_apply dp).div_const 2))

theorem layer_second_positive (W : Balanced S N σ) (G : Bounded S N L)
    (T : Tube S N) (C : MetricConnection g) (hV : ContDiff ℝ ∞ V) (ht : 0 < t.val)
    (hx : x ∈ S) (i j : Fin 3) :
    D N i (D N j (b.layer_field T σ (metricLayer C G hV) t)) x =
      ∫ y : S, b.w y * D N i (D N j (fun z => metricPotential g V t z y)) x ∂σ := by
  have hm := T.mem G.toEmbedded hx
  have hA := metricPotential_mild C G hV
  have hB := (metricPart_tame C G hV ht j).mild G
  have hh : EqOn (D N j (b.layer_field T σ (metricLayer C G hV) t))
      (pull T σ (metricPart g N V t j) b.base t) S := by
    intro z hz
    rw [layer_field,metricLayer,hA.D_positive W G T ht hz b.base,pull,Function.comp_apply,
      T.retract z hz,layer]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hs := G.D_smooth (b.layer_field_smooth W G (metricLayer C G hV) t hm) hx j
  have hu := hB.pull_smooth W G t hm b.base
  rw [D_congr T G.toEmbedded hh (hs.differentiableAt one_ne_zero)
    (hu.differentiableAt one_ne_zero) hx]
  exact hB.D_positive W G T ht hx b.base i

theorem metric_positive (W : Balanced S (normal f) σ) (G : Bounded S (normal f) L)
    (T : Tube S (normal f)) (H : MetricLevel C f S) (hV : ContDiff ℝ ∞ V)
    (ht : 0 < t.val) (hx : x ∈ S) :
    metricLaplace C f (b.layer_field T σ (metricLayer C G hV) t) x =
      ∫ y : S, b.w y * (metricSource g t x y - metricDefect C f V t x y) ∂σ := by
  let P (y : S) (z : E3) := metricPotential g V t z y
  let U (i : Fin 3) (y : S) := metricBias C f x i * (b.w y * D (normal f) i (P y) x)
  let Z (i j : Fin 3) (y : S) := symbol C f x i j *
    (b.w y * D (normal f) i (D (normal f) j (P y)) x)
  have hA := metricPotential_mild C G hV
  have hU (i) : Integrable (U i) σ :=
    (hA.integrable_D W G ht hx b.base i).const_mul _
  have hZ (i j) : Integrable (Z i j) σ :=
    ((metricPart_tame C G hV ht j).integrable_D W G ht hx b.base i).const_mul _
  have he (i) : metricBias C f x i *
      D (normal f) i (b.layer_field T σ (metricLayer C G hV) t) x = ∫ y, U i y ∂σ := by
    unfold U
    rw [integral_const_mul]
    exact congrArg (metricBias C f x i * ·) (hA.D_positive W G T ht hx b.base i)
  have hh (i j) : symbol C f x i j * D (normal f) i (D (normal f) j
      (b.layer_field T σ (metricLayer C G hV) t)) x = ∫ y, Z i j y ∂σ := by
    unfold Z
    rw [integral_const_mul]
    exact congrArg (symbol C f x i j * ·) (b.layer_second_positive W G T C hV ht hx i j)
  rw [H.laplace_moving hx (b.layer_field_smooth W G (metricLayer C G hV) t (T.mem G.toEmbedded hx))]
  simp_rw [hh,he,← integral_finsetSum _ (fun j _ => hZ _ j)]
  have hi (i) := integrable_finsetSum Finset.univ (fun j _ => hZ i j)
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_finsetSum _ (fun i _ => hU i),
    ← integral_sub (integrable_finsetSum _ (fun i _ => hi i))
      (integrable_finsetSum _ (fun i _ => hU i))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← H.profile hx y.property hV ht,H.laplace_moving hx
    ((metricPotential_smooth (C := C) hV ht y).contDiffAt.of_le (by simp))]
  simp only [Z,U,P,mul_sub,Finset.mul_sum,mul_left_comm]

end Weight

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
