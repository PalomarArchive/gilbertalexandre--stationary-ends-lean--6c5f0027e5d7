module

public import StationaryEnds.Completion.SurfaceMeasure

/-!
# Continuous dependence for a moving inverse-distance singularity

Cutting out a small ball gives jointly continuous kernels. The uniform
majorant controls the error as the center moves, including at the zero
regularization parameter.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Filter

abbrev Time := Icc (0:ℝ) 1
abbrev Center (S : Set E3) := Time × S

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Weak (S : Set E3) (F : Center S → S → V) : Prop where
  regular : ∀ p y, p.2 ≠ y → ContinuousAt (Function.uncurry F) (p,y)
  growth : ∃ A > (0:ℝ), ∀ p y, ‖F p y‖ * dist p.2 y ≤ A

namespace Weak

variable {F : Center S → S → V}

omit [NormedSpace ℝ V] in
theorem estimate (J : Weak S F) :
    ∃ A > (0:ℝ), ∀ p y, y ≠ p.2 → ‖F p y‖ ≤ A * ‖p.2.val-y.val‖⁻¹ := by
  obtain ⟨A,hA,h⟩ := J.growth
  refine ⟨A,hA,fun p y hy => ?_⟩
  have hd := dist_pos.mpr (Ne.symm hy)
  rw [Subtype.dist_eq,dist_eq_norm] at hd
  rw [← div_eq_mul_inv,le_div_iff₀ hd]
  simpa only [Subtype.dist_eq,dist_eq_norm] using h p y

omit [NormedSpace ℝ V] in
theorem integrable (J : Weak S F) (W : Balanced S N σ) (G : Bounded S N C) (p : Center S) :
    Integrable (F p) σ := by
  have := W.finite
  have := W.atomless G
  obtain ⟨A,hA,h⟩ := J.estimate
  obtain ⟨M,_,hm⟩ := W.majorant G
  obtain ⟨b,hb,hp,hu,_⟩ := hm 1 ⟨one_pos,le_rfl⟩ p.2
  refine ((hb.add (integrable_const (1:ℝ))).const_mul A).mono' ?_ ?_
  · have hc : ContinuousOn (F p) {p.2}ᶜ := by
      intro y hy
      exact ((J.regular p y (Ne.symm hy)).comp
        (f := fun y : S => (p,y)) (by fun_prop)).continuousWithinAt
    rw [← restrict_compl_singleton (μ := σ) p.2]
    exact hc.aestronglyMeasurable (MeasurableSet.singleton _).compl
  · filter_upwards [σ.ae_ne p.2] with y hy
    refine (h p y hy).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    by_cases hr : ‖p.2.val-y.val‖ ≤ 1
    · exact (hu y hr).trans (le_add_of_nonneg_right one_pos.le)
    · exact (inv_le_one_of_one_le₀ (le_of_not_ge hr)).trans (le_add_of_nonneg_left (hp y))

def cutoff (r : ℝ) (p : Center S) (y : S) :=
  Real.smoothTransition (2 * dist p.2 y / r - 1)

theorem cutoff_continuous {r : ℝ} (hr : 0 < r) (J : Weak S F) :
    Continuous (Function.uncurry (fun p y => cutoff r p y • F p y)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p,y⟩
  by_cases he : p.2 = y
  · have he' : Function.uncurry (fun p y => cutoff r p y • F p y) =ᶠ[𝓝 (p,y)] fun _ => 0 := by
      have h : ContinuousAt (fun q : Center S × S => 2 * dist q.1.2 q.2) (p,y) := by fun_prop
      filter_upwards [h.eventually (gt_mem_nhds (by simpa [he] using hr :
        (fun q : Center S × S => 2 * dist q.1.2 q.2) (p,y) < r))] with q hq
      have hh : 2 * dist q.1.2 q.2 / r - 1 ≤ 0 :=
        sub_nonpos.mpr ((div_le_one hr).mpr (le_of_lt hq))
      simp [Function.uncurry,cutoff,Real.smoothTransition.zero_of_nonpos hh]
    exact continuousAt_const.congr he'.symm
  · have hh : ContinuousAt (fun q : Center S × S => cutoff r q.1 q.2) (p,y) := by
      unfold cutoff
      fun_prop
    exact hh.smul (J.regular p y he)

set_option maxHeartbeats 500000 in
theorem continuous (J : Weak S F) (W : Balanced S N σ) (G : Bounded S N C) :
    Continuous (fun p => ∫ y, F p y ∂σ) := by
  have := W.finite
  have := W.atomless G
  have := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨A,hA,h⟩ := J.estimate
  obtain ⟨M,hM,hm⟩ := W.majorant G
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε,hε,hu⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  let r := min 1 (ε / (2*A*M))
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨by unfold r; positivity,min_le_left _ _⟩
  let g := fun p y => cutoff r p y • F p y
  have hg : Continuous (Function.uncurry g) := cutoff_continuous hr.1 J
  refine ⟨fun p => ∫ y, g p y ∂σ,?_,fun p => hu ?_⟩
  · simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := σ) (f := g) hg isCompact_univ
  · obtain ⟨b,hb,hp,hb',hi⟩ := hm r hr p.2
    have hg' : Integrable (g p) σ := compact_integrable G.compact
      (hg.comp (f := fun y : S => (p,y)) (by fun_prop))
    change dist (∫ y, F p y ∂σ) (∫ y, g p y ∂σ) < ε
    rw [dist_eq_norm,← integral_sub (J.integrable W G p) hg']
    calc
      _ ≤ ∫ y, A*b y ∂σ := by
        refine norm_integral_le_of_norm_le (hb.const_mul A) ?_
        filter_upwards [σ.ae_ne p.2] with y hy
        change ‖F p y - cutoff r p y • F p y‖ ≤ _
        by_cases he : ‖p.2.val-y.val‖ ≤ r
        · nth_rw 1 [← one_smul ℝ (F p y)]
          rw [← sub_smul,norm_smul,Real.norm_eq_abs,cutoff,
            abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (sub_le_self _ (Real.smoothTransition.nonneg _))).trans
              ((h p y hy).trans (mul_le_mul_of_nonneg_left (hb' y he) hA.le))
        · have he' : 1 ≤ 2 * dist p.2 y / r - 1 := by
            rw [le_sub_iff_add_le,le_div_iff₀ hr.1,Subtype.dist_eq,dist_eq_norm]
            linarith
          rw [cutoff,Real.smoothTransition.one_of_one_le he',one_smul,sub_self,norm_zero]
          exact mul_nonneg hA.le (hp y)
      _ ≤ A*(M*r) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hi hA.le
      _ < ε := by
        have he := (le_div_iff₀ (by positivity : 0 < 2*A*M)).mp
          (show r ≤ ε/(2*A*M) from min_le_right _ _)
        linarith

end Weak

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
