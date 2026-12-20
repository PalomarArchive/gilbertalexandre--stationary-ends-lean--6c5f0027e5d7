module

public import StationaryEnds.Completion.SurfaceEquation

/-!
# Positivity of the limiting source mass

The limiting mass vanishes precisely outside the measure support.
Its continuity makes this support open as well as closed, giving full
support and a positive lower bound by connectedness and compactness.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {x : S}

theorem absent (W : Balanced S N σ) (G : Bounded S N C) (hx : x ∉ σ.support) :
    mass σ N C start x = 0 := by
  have := W.finite
  rw [Measure.mem_support_iff_forall] at hx
  push Not at hx
  obtain ⟨U,hU,hu⟩ := hx
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  have hz : ∀ᵐ y ∂σ, y ∉ U := by simpa [ae_iff] using nonpos_iff_eq_zero.mp hu
  apply tendsto_nhds_unique (mass_limit W G x)
  have he : Tendsto (fun n => σ.real univ * (2*(step n).val/r^4)) atTop (𝓝 0) :=
    by simpa using ((step_zero.const_mul 2).div_const (r^4)).const_mul (σ.real univ)
  refine squeeze_zero_norm (fun n => ?_) he
  rw [mul_comm (σ.real univ)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hz] with y hy
  have hl : r ≤ ‖x.val-y.val‖ := by
    have ha : y ∉ ball x r := fun h => hy (hr' h)
    simpa [mem_ball,dist_comm y,Subtype.dist_eq,dist_eq_norm] using ha
  have ht := step_pos n
  rw [Real.norm_eq_abs,abs_of_pos (source_positive ht _ _),source,chord]
  have hh : r^4 ≤ (‖x.val-y.val‖^2+(step n).val)^2 := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _)
      ((pow_le_pow_left₀ hr.le hl _).trans (le_add_of_nonneg_right ht.le)) _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh

theorem mass_integrable (W : Balanced S N σ) (G : Bounded S N C) (x : S) :
    Integrable (fun y : S => kernel N C start y x) σ := by
  have h := Weight.integrable W G ((kernel_swap_tame G).mild G) 1 start x.property
  simpa using h

theorem mass_on_support (W : Balanced S N σ) (G : Bounded S N C) (hx : x ∈ σ.support) :
    0 < mass σ N C start x := by
  rw [mass_eq,integral_pos_iff_support_of_nonneg (f := fun y : S => kernel N C start y x)
    (fun y => G.kernel_nonneg y.property x.property) (mass_integrable W G x)]
  obtain ⟨r,hr,h⟩ := G.kernel_minor
  refine (Measure.mem_support_iff_forall _).mp hx _ (mem_of_superset (ball_mem_nhds _ hr) ?_)
  intro y hy
  have hl : ‖y.val-x.val‖ < r := by simpa [mem_ball,Subtype.dist_eq,dist_eq_norm] using hy
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h _ y.property _ x.property hl)).ne'

theorem layer_continuous {f : Family} (R : Tame S N f) (W : Balanced S N σ)
    (G : Bounded S N C) (h : Density S) :
    Continuous (fun x : S => layer σ f h start x) :=
  (((R.mild G).scalar_weak G.toEmbedded h).continuous W G).comp
    (f := fun x : S => ((start,x) : Center S)) (continuous_const.prodMk continuous_id)

theorem mass_continuous (W : Balanced S N σ) (G : Bounded S N C) :
    Continuous (fun x : S => mass σ N C start x) :=
  layer_continuous (kernel_swap_tame G) W G 1

theorem Balanced.full_support (W : Balanced S N σ) (G : Bounded S N C) :
    σ.support = univ := by
  have := isConnected_iff_connectedSpace.mp G.connected
  have he : σ.support = {x : S | 0 < mass σ N C start x} := by
    ext x
    refine ⟨mass_on_support W G,fun h => by_contra fun hx => ?_⟩
    exact (ne_of_gt (show 0 < mass σ N C start x from h)) (absent W G hx)
  have ho : IsOpen σ.support := by
    rw [he]
    exact isOpen_lt continuous_const (mass_continuous W G)
  apply IsClopen.eq_univ ⟨Measure.isClosed_support,ho⟩
  rw [nonempty_iff_ne_empty,Ne,Measure.support_eq_empty_iff]
  exact fun h => W.positive.ne' (by rw [h]; rfl)

theorem Balanced.open_positive (W : Balanced S N σ) (G : Bounded S N C) :
    σ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  have hm : x ∈ σ.support := by rw [W.full_support G]; trivial
  exact ((Measure.mem_support_iff_forall x).mp hm U (hU.mem_nhds hx)).ne'

theorem mass_positive (W : Balanced S N σ) (G : Bounded S N C) (x : S) :
    0 < mass σ N C start x :=
  mass_on_support W G (by rw [W.full_support G]; trivial)

theorem mass_lower (W : Balanced S N σ) (G : Bounded S N C) :
    ∃ m > (0:ℝ), ∀ x : S, m ≤ mass σ N C start x := by
  have := isCompact_iff_compactSpace.mp G.compact
  have := isConnected_iff_connectedSpace.mp G.connected
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (mass_continuous W G).continuousOn
  exact ⟨_,mass_positive W G x,fun y => h (mem_univ y)⟩

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
