module

public import StationaryEnds.Completion.RayResidual
public import StationaryEnds.DiffeoCurvature

/-!
# Residual estimates without a smallness assumption

The metric Euler equation improves the Euler derivative to quadratic
order. The local completion theorem for the radial system independently
bounds the Ricci tensor of the compact metric at the missing point.
Only this last bound uses local completion. All comparisons are with
the original fields on their punctured domain.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds


variable {R : ℝ} {G I : MetricField} {U : Pair} {z : Coords} {x : R3}

theorem complete_on_domain (G : MetricField) (hx : x ∈ punct R) :
    inCoords (completeMetric G) =ᶠ[𝓝 (vec x)] inCoords G := by
  filter_upwards [(rayDomain_open R).mem_nhds
    (show vec x ∈ rayDomain R from hx)] with y hy
  exact completeMetric_eq G (show coordMap y ∈ punct R from hy)

theorem compact_ricci_decay (hs : PuncturedSystem R U G I) (i j : Fin 3) :
    Decay 0 (fun x => ricci (inCoords G) (inCoords I) i j (vec x)) := by
  obtain ⟨r,hr,_,V,_,ha,_⟩ := hs.analytic_extension
  let D := coordMap ⁻¹' ball 0 r
  let g := inCoords (completeMetric G)
  let gi := inCoords (completeMetric I)
  have hg : ∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) D :=
    fun a b y hy => (ha.metric a b _ hy).comp (coordMap.analyticAt _)
  have hi : ∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) D :=
    fun a b y hy => (ha.inverse a b _ hy).comp (coordMap.analyticAt _)
  let F (x : R3) := ricci g gi i j (vec x)
  have hc : ContinuousAt F 0 :=
    (analyticOnNhd_ricci hg hi i j (vec 0)
      (show coordMap (vec 0) ∈ ball 0 r from mem_ball_self hr)).continuousAt.comp
        coordMap.symm.continuous.continuousAt
  have hb : Decay 0 F := Decay.bounded (C:=|F 0|+1) (by positivity) <|
    (hc.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono
      (fun _ hx => hx.le) |>.filter_mono nhdsWithin_le_nhds
  exact hb.on_punct hs.radius (fun x hx =>
    (ricci_congr (complete_on_domain G hx) (complete_on_domain I hx) i j).symm)

variable (h : KelvinBounds R G U) (hs : PuncturedSystem R U G (fun y => (G y)⁻¹))

include hs in
theorem trace_order :
    Decay 2 (fun x => ((G x)⁻¹ * metricEuler G x).trace) :=
  (hs.I0.of_mul hs.Zquad (by norm_num)).trace

include h hs

theorem physical_ricci_decay (i j : Fin 3) :
    Decay 0 (fun x => ricci (rayPhysical G) (rayContra G) i j (vec x)) := by
  have hw := (hs.Zquad i j).add ((trace_order hs).of_mul (hs.G0 i j) (by norm_num))
  have hb := (compact_ricci_decay hs i j).add (hw.of_mul Decay.radial_inverse
    (by norm_num : (0:ℝ) ≤ 2 + -2))
  refine hb.on_punct h.radius (fun x hx => ?_)
  rw [rayPhysical,rayContra,(h.metricC3 hx).ricci_phys (h.gauge_near hx) (vec_ne_zero hx),
    eulerMat_inCoords,sqR_coordMap,div_eq_mul_inv]
  rfl

theorem stress_decay (i j : Fin 3) :
    Decay 0 (fun x => stressT minkowski21L (rayFields U) i j (vec x)) := by
  have hx := Decay.coord i
  have hy := Decay.coord j
  have hv := hs.current_rough
  have hd := density_inverse U
  have h₁ := (hs.energy0.of_mul (Decay.radial_inverse.mul hd) (by norm_num : (-2:ℝ) ≤ _)).of_mul
    (hx.mul hy) (by norm_num : (0:ℝ) ≤ _)
  have h₂ := hd.of_mul ((hx.of_mul (hv j) (by norm_num : (0:ℝ) ≤ _)).add
    ((hv i).of_mul hy (by norm_num))) (by norm_num : (0:ℝ) ≤ _)
  have h₃ := Decay.radial_square.of_mul (hs.Hrough i j) (by norm_num : (0:ℝ) ≤ _)
  refine (((h₁.add h₂).add h₃).const_mul 2).on_punct h.radius (fun x hx => ?_)
  have hu := h.regular_potential hx
  simp only [rayFields,stressT_ernstY (vec_ne_zero hx) (hu 0) (hu 1),ernstStress,
    radialT,ernstPF_inCoords,pd_ernstPF_inCoords hu,ernstHF_inCoords hu,
    Matrix.smul_apply,Matrix.add_apply,vecMulVec_apply,smul_eq_mul,sqR_coordMap,
    coordMap_vec,density,div_eq_mul_inv,_root_.mul_inv_rev,one_mul,
    show vec x i = x i from rfl,show vec x j = x j from rfl]
  ring

theorem residual_decay (i j : Fin 3) :
    Decay 0 (fun x => rayResidual G U (vec x) i j) :=
  (h.physical_ricci_decay hs i j).sub (h.stress_decay hs i j)


end KelvinBounds

end StationaryEnds.Completion.Coupled
