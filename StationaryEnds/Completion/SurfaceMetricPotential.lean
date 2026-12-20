module

public import StationaryEnds.Completion.SurfaceMetricFlux
public import StationaryEnds.Completion.SurfacePotential

/-!
# Tangential transport for the metric logarithm

The derivative from a simultaneous variation in both variables has
a quadratic numerator. Its regularized quotient is tame, while
differentiating just one endpoint allows inverse chord growth.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} (C : MetricConnection g)
  {V : ℝ → ℝ} {x y : E3} {L : ℝ} {N : E3 → E3}

theorem profile_slope_bound {d b A r M s w z : ℝ} (hd : 0 < d) (hb : 0 < b) (ha : 0 < A)
    (hr : 0 ≤ r) (h₁ : b*r^2 ≤ d) (h₂ : r ≤ M) (hw : |w| ≤ A*r) (hz : |z| ≤ |s|) :
    |(d⁻¹ / 2 + z)*w| * r ≤ A/b + |s| * (A*M^2) := by
  rw [abs_mul,mul_assoc]
  calc
    _ ≤ (d⁻¹ + |s|)*(A*r^2) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine (abs_add_le _ _).trans (add_le_add ?_ hz)
        rw [abs_of_pos (by positivity : 0 < d⁻¹ / 2)]
        linarith [inv_pos.mpr hd]
      · rw [sq,← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw hr
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add ((inv_mul_le_iff₀ hd).mpr ?_)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr h₂ 2) ha.le) (abs_nonneg _))
      calc
        _ = b*r^2 * (A/b) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem profile_size_bound {d b A r M s z : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hr : 0 ≤ r) (h₁ : b*r^2 ≤ d) (h₂ : r ≤ M) (he : d ≤ A+1) (hz : |z| ≤ |s|) :
    |Real.log d / 2 + z| * r ≤ (A+2)/Real.sqrt b + |s| * M := by
  have hl := log_bound (show 0 ≤ Real.sqrt b * r by positivity) hd
    (by rw [mul_pow, Real.sq_sqrt hb.le]; exact h₁)
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hr).trans ?_
  rw [add_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine add_le_add ((le_div_iff₀ (by positivity)).mpr ?_) (mul_le_mul hz h₂ hr (abs_nonneg _))
  linarith

include C in
theorem metricPotential_mild (G : Bounded S N L) (hV : ContDiff ℝ ∞ V) :
    Mild S N (metricPotential g V) := by
  have D := span_short C S
  obtain ⟨b,hb,hl⟩ := span_lower C G.compact G.connected.nonempty
  obtain ⟨A,hA,a⟩ := D.bounds G.compact
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := A*L^2)).exists_bound_of_continuousOn
    (f := V) hV.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := A*L^2)).exists_bound_of_continuousOn
    (f := deriv V) (deriv_smooth hV).continuous.continuousOn
  have hL : 0 < L := one_pos.trans_le G.large
  have mem (x : E3) (hx : x ∈ S) (y : E3) (hy : y ∈ S) : spanSq g x y ∈ Icc 0 (A*L^2) :=
    ⟨spanSq_nn C x y,(le_abs_self _).trans (((a x hx y hy).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (G.diameter _ hx _ hy) 2) hA.le))⟩
  refine ⟨⟨?_,A/b+|B| * (A*L^2),by positivity,?_⟩,(A*L^2+2)/Real.sqrt b+|M| * L,
    by positivity,?_⟩
  · intro t ht x hx y hy hd
    have hh := ((D.smooth x hx y hy).comp (f := Prod.snd) (t,x,y) contDiffAt_snd).of_le
      (by simp : (1:WithTop ℕ∞) ≤ 2)
    exact ((((hh.add contDiffAt_fst).log (span_add_pos C ht.1 hd).ne').div_const 2).add
      ((hV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hh))
  · intro t ht x hx y hy v hv _
    rw [metricPotential_deriv (C := C) hV ht.1]
    exact profile_slope_bound (add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht.1) hb hA
      (norm_nonneg _) ((hl x hx y hy).trans (le_add_of_nonneg_right ht.1.le))
      (G.diameter x hx y hy) ((D.first hx hy hv).trans (a x hx y hy).2)
      ((hB _ (mem x hx y hy)).trans (le_abs_self _))
  · intro t ht x hx y hy
    by_cases he : x = y
    · subst y
      rw [sub_self,norm_zero,mul_zero]
      positivity
    exact profile_size_bound (add_pos_of_pos_of_nonneg (spanSq_pos C he) ht.1) hb
      (norm_nonneg _) ((hl x hx y hy).trans (le_add_of_nonneg_right ht.1))
      (G.diameter x hx y hy) (add_le_add (mem x hx y hy).2 ht.2)
      ((hM _ (mem x hx y hy)).trans (le_abs_self _))

def slide (g : E3 → Bil3) (N : E3 → E3) (i : Fin 3) (p : PairSpace) :=
  let x := p.1
  let y := p.2
  let a := project N x (ev i)
  let b := project N y (ev i)
  (g x + g y) (x-y) (a-b) +
    (fderiv ℝ g x a + fderiv ℝ g y b) (x-y) (x-y) / 2

include C in
theorem slide_short (G : Embedded S N) (i : Fin 3) : Short S (slide g N i) := by
  have hp : Joint S (fun p => project N p.1 (ev i)) :=
    Joint.left (u := fun x => project N x (ev i)) (fun _ hx => G.project_smooth hx _)
  have hv : Thin S (fun p => project N p.1 (ev i) - project N p.2 (ev i)) :=
    ⟨fun x hx y hy => (hp x hx y hy).sub (hp.flip x hx y hy),fun _ _ => sub_self _⟩
  have hg := Joint.left (u := g) (S := S) fun _ _ => C.smooth.contDiffAt
  have hd := Joint.left (u := fderiv ℝ g) (S := S) fun _ _ =>
    (C.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt
  have h₁ : Joint S (fun p => g p.1+g p.2) := fun x hx y hy =>
    (hg x hx y hy).add (hg.flip x hx y hy)
  have h₂ : Joint S (fun p => fderiv ℝ g p.1 (project N p.1 (ev i)) +
      fderiv ℝ g p.2 (project N p.2 (ev i))) := fun x hx y hy =>
    ((hd x hx y hy).clm_apply (hp x hx y hy)).add
      ((hd.flip x hx y hy).clm_apply (hp.flip x hx y hy))
  have d := delta_thin S
  exact ((d.pair h₁).apply hv).add (((d.pair h₂).apply d).div 2)

def metricMoved (g : E3 → Bil3) (N : E3 → E3) (V : ℝ → ℝ) (i : Fin 3)
    (t : ℝ) (x y : E3) :=
  slide g N i (x,y) / (spanSq g x y+t) / 2 +
    deriv V (spanSq g x y) * slide g N i (x,y)

include C in
theorem metricMoved_tame (G : Bounded S N L) (hV : ContDiff ℝ ∞ V) (i : Fin 3) :
    Tame S N (metricMoved g N V i) := by
  have h := slide_short C G.toEmbedded i
  have hd : Joint S (fun p => deriv V (spanSq g p.1 p.2)) :=
    fun x hx y hy => ((deriv_smooth hV).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ ((span_short C S).smooth x hx y hy)
  exact ((h.divide C G.toEmbedded).div 2).add ((hd.tame G).mul (h.smooth.tame G))

include C in
theorem metricPotential_move (N : E3 → E3) (hV : ContDiff ℝ ∞ V) (i : Fin 3) {t : ℝ}
    (ht : 0 < t) (x y : E3) :
    D N i (fun z => metricPotential g V t z y) x +
      D N i (fun z => metricPotential g V t x z) y = metricMoved g N V i t x y := by
  have he : (fun z => metricPotential g V t x z) = fun z => metricPotential g V t z x :=
    funext (metricPotential_swap g V t x)
  rw [he,D,D,metricPotential_deriv (C := C) hV ht,metricPotential_deriv (C := C) hV ht,metricMoved,
    spanSq_swap g y x,spanSq_first C,spanSq_first C,← neg_sub x y]
  simp only [slide,add_apply,map_sub,sub_apply,map_neg,neg_apply]
  ring

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
