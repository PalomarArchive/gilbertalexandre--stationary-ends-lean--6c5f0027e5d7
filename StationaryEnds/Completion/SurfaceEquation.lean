module

public import StationaryEnds.Completion.SurfaceLaplacian

/-!
# The limiting layer equation

The symmetric source concentrates at the center, with mass determined
from Stokes by transposing the residual kernel. The limiting potential
solves the surface equation with the corresponding integral correction.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S}
  {f : Family} {t : Time} {x y : E3}

theorem source_radius (ht : 0 < t.val) (x y : E3) :
    ‖x-y‖ * source t x y ≤ √(√t.val) * (source t x y + 2) := by
  have hp := source_positive ht x y
  have h := Real.sqrt_pos.mpr ht
  let a := √(√t.val)
  have ha : 0 < a := Real.sqrt_pos.mpr h
  have he : a ^ 4 = t.val := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul]
    unfold a
    rw [Real.sq_sqrt h.le,Real.sq_sqrt ht.le]
  rcases le_or_gt ‖x-y‖ a with hl|hl
  · exact mul_le_mul hl (by linarith) hp.le ha.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) ha.le)
  rw [source,chord,← mul_div_assoc,div_le_iff₀ (by have := ht; positivity)]
  have hd := norm_nonneg (x-y)
  calc
    _ = a*2*(a^3*‖x-y‖) := by rw [← he]; ring
    _ ≤ a*2*(‖x-y‖^3*‖x-y‖) := by gcongr
    _ = a*2*(‖x-y‖^2)^2 := by ring
    _ ≤ _ := by have := ht; gcongr; exact le_add_of_nonneg_right ht.le

theorem Mild.slice (K : Mild S N f) (W : Balanced S N σ) (G : Bounded S N C)
    (h : Density S) (x : S) : Continuous (fun t => layer σ f h t x) :=
  ((K.scalar_weak G.toEmbedded h).continuous W G).comp
    (f := fun t : Time => ((t,x) : Center S)) (continuous_id.prodMk continuous_const)

def mass (σ : Measure S) (N : E3 → E3) (C : ℝ) :=
  layer σ (fun t x y => kernel N C t y x) 1

def gain (σ : Measure S) (N : E3 → E3) (C : ℝ) (h : Density S) :=
  layer σ (kernel N C) h

theorem mass_eq (σ : Measure S) (N : E3 → E3) (C : ℝ) (t : Time) (x : E3) :
    mass σ N C t x = ∫ y : S, kernel N C t y x ∂σ := by
  simp [mass,layer]

theorem mass_limit (W : Balanced S N σ) (G : Bounded S N C) (x : S) :
    Tendsto (fun n => ∫ y : S, source (step n) x y ∂σ) atTop (𝓝 (mass σ N C start x)) := by
  have hh : Continuous (fun t => mass σ N C t x) :=
    ((kernel_swap_tame G).mild G).slice W G 1 x
  refine (hh.continuousAt.tendsto.comp step_limit).congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply,mass_eq]
  exact (W.source G
    (show (step n).val ∈ Ioc (0:ℝ) 1 from
      ⟨show 0 < 1/((n:ℝ)+1) by positivity,(step n).property.2⟩) x).symm

theorem step_pos (n : ℕ) : 0 < (step n).val := by
  change 0 < 1/((n:ℝ)+1)
  positivity

theorem step_zero : Tendsto (fun n => (step n).val) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem source_limit (W : Balanced S N σ) (G : Bounded S N C)
    (b : Weight S) (x : S) :
    Tendsto (fun n => ∫ y : S, b.w y * source (step n) x y ∂σ) atTop
      (𝓝 (b.w x * mass σ N C start x)) := by
  have := W.finite
  obtain ⟨L,hL,hl⟩ := W.uniform G
  obtain ⟨K,hk⟩ := compact_lipschitz G.compact b.smooth
  have hh : Tendsto (fun n => (∫ y : S, b.w y * source (step n) x y ∂σ) -
      b.w x * (∫ y : S, source (step n) x y ∂σ)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (K:ℝ) * √(√(step n).val) * (L + σ.real univ * 2)) atTop (𝓝 0) :=
      by simpa using (step_zero.sqrt.sqrt.const_mul (K:ℝ)).mul_const (L + σ.real univ * 2)
    refine squeeze_zero_norm (fun n => ?_) hu
    let t := step n
    have hi := compact_integrable (σ := σ) G.compact
      (source_continuous (S := S) (step_pos n) x)
    have hj := compact_integrable (σ := σ) G.compact
      (b.base.continuous.mul (source_continuous (S := S) (step_pos n) x))
    change Integrable (fun y : S => b.w y * source (step n) x y) σ at hj
    rw [← integral_const_mul,← integral_sub hj (hi.const_mul (b.w x))]
    have he : Integrable (fun y : S => (K:ℝ)*√(√t.val)*(source t x y+2)) σ :=
      (hi.add (integrable_const 2)).const_mul _
    refine (norm_integral_le_of_norm_le he (ae_of_all _ fun y => ?_)).trans ?_
    · rw [← sub_mul,norm_mul,Real.norm_eq_abs (source _ _ _),abs_of_pos (source_positive (step_pos n) _ _)]
      have hl' := hk.norm_sub_le y.property x.property
      rw [norm_sub_rev y.val x.val] at hl'
      calc
        _ ≤ K*‖x.val-y.val‖ * source t x y :=
          mul_le_mul_of_nonneg_right hl' (source_positive (step_pos n) _ _).le
        _ ≤ _ := by rw [mul_assoc,mul_assoc (K:ℝ)]; exact
          mul_le_mul_of_nonneg_left (source_radius (step_pos n) x y) (NNReal.coe_nonneg _)
    · rw [integral_const_mul,integral_add hi (integrable_const 2),integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hl _ ⟨step_pos n,t.property.2⟩ x) le_rfl)
        (by positivity)
  simpa only [sub_add_cancel,zero_add] using hh.add ((mass_limit W G x).const_mul (b.w x))

theorem Weight.equation (b : Weight S) (W : Balanced S N σ) (G : Bounded S N C)
    (T : Tube S N) (x : S) :
    laplace N (b.field T σ (adjust (coefficient C)) start) x =
      b.w x * mass σ N C start x - gain σ N C b.base start x := by
  have := W.finite
  have ht := adjust_smooth (coefficient C)
  have hm := (kernel_tame G).mild G
  have hh : Continuous (fun t => gain σ N C b.base t x) := hm.slice W G b.base x
  have he := (b.laplace_cont W G T ht x.property).continuousAt.tendsto.comp step_limit
  apply tendsto_nhds_unique he
  refine ((source_limit W G b x).sub (hh.continuousAt.tendsto.comp step_limit)).congr'
    (Eventually.of_forall fun n => ?_)
  have hi := compact_integrable (σ := σ) G.compact
    (b.base.continuous.mul (source_continuous (S := S) (step_pos n) x))
  change Integrable (fun y : S => b.w y * source (step n) x y) σ at hi
  have hj := Weight.integrable W G hm b.base (step n) x.property
  simp only [Function.comp_apply,gain,layer]
  rw [b.laplace_positive W G T ht (step_pos n) x.property,← integral_sub hi hj]
  exact integral_congr_ae (ae_of_all _ (fun y => by
    simp only [kernel,Weight.base,ContinuousMap.coe_mk]
    ring))

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
