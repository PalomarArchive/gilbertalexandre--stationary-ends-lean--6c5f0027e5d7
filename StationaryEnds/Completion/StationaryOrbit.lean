module

public import StationaryEnds.Completion.ExteriorBarriers
public import StationaryEnds.Completion.VacuumExterior

/-! # Stationary orbit equations before normalization

A positive norm and a twist on the physical exterior give a family
of solutions, parametrized by a time scale and a twist constant. Every
member of the family satisfies the same comparison principle.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

section Normalization

variable {V W : Coords → ℝ} {γ γi : Coords → Mat3} {z : Coords}

private theorem pd_shift (W : Coords → ℝ) (d : ℝ) (i : Fin 3) :
    pd i (fun z => W z - d) = pd i W := by
  funext y
  rw [pd,pd,fderiv_sub_const]

theorem orbit_normalize (h : OrbitEquations γ γi V W z)
    (hv : 0 < V z) {s : ℝ} (hs : 0 < s) (d : ℝ) :
    OrbitEquations γ γi (fun y => s⁻¹ * V y) (fun y => s⁻¹ * (W y - d)) z := by
  have hc : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hg (F : Coords → ℝ) : grad (fun y => s⁻¹ * F y) z = s⁻¹ • grad F z :=
    funext fun i => pd_smul_const hc i
  have hd : grad (fun y => W y - d) z = grad W z :=
    funext fun i => congrFun (pd_shift W d i) z
  have hl : covLap γ γi (fun y => W y - d) z = covLap γ γi W z := by
    simp only [covLap,pd_shift]
  constructor
  · intro i j
    rw [h.ric]
    simp only [pd_smul_const hc,pd_shift]
    field_simp
  · rw [covLap_const_mul hc,h.norm,hg,hg,hd]
    simp only [invQuad_smul_left,invQuad_smul_right]
    field_simp
  · rw [covLap_const_mul hc,hl,h.twist,hg,hg,hd,
      invQuad_smul_left,invQuad_smul_right]
    field_simp

end Normalization

/-- The three orbit equations in a smooth physical chart. No boundary
value is imposed on the norm or the twist. -/
structure StationaryAt (Q : MetricField) (v w : Scalar) (x : R3) : Prop where
  positive : (Q x).PosDef
  lapse : 0 < v x
  norm : ContDiffAt ℝ ∞ v x
  potential : ContDiffAt ℝ ∞ w x
  orbit : OrbitEquations (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (inCoords v)
    (inCoords w) (vec x)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3}

theorem stationary_of_vacuum (h : ∀ᶠ y in ADM.infinity, VacuumAt Q v w α y)
    (hs : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ w y) :
    ∀ᶠ y in ADM.infinity, StationaryAt Q v w y := by
  filter_upwards [ADM.eventually_local h, hs] with y hy hy'
    using ⟨hy.self_of_nhds.positive,hy.self_of_nhds.lapse,hy'.1,hy'.2,VacuumAt.orbit hy⟩

/-- Normalize at an arbitrary point of the hyperbolic target. -/
noncomputable def normalized (v w : Scalar) (s d : ℝ) : Pair :=
  hansenPair (fun y => s⁻¹ * v y) (fun y => s⁻¹ * (w y - d))

namespace StationaryAt

variable (h : StationaryAt Q v w x)
include h

theorem normalize {s : ℝ} (hs : 0 < s) (d : ℝ) :
    StationaryAt Q (fun y => s⁻¹ * v y) (fun y => s⁻¹ * (w y - d)) x :=
  ⟨h.positive,mul_pos (inv_pos.mpr hs) h.lapse,contDiffAt_const.mul h.norm,
    contDiffAt_const.mul (h.potential.sub contDiffAt_const),orbit_normalize h.orbit h.lapse hs d⟩

theorem smooth_hansen (k : Fin 2) : ContDiffAt ℝ ∞ (hansenPair v w k) x := by
  have hp := h.lapse
  fin_cases k
  · exact ((contDiffAt_const.sub (h.norm.pow 2)).sub (h.potential.pow 2)).div
      (contDiffAt_const.mul h.norm) (show 4 * v x ≠ 0 by positivity)
  · exact h.potential.div (contDiffAt_const.mul h.norm) (show 2 * v x ≠ 0 by positivity)

theorem physical_orbit : PhysicalOrbit Q (hansenPair v w) (vec x) := by
  let Y := physicalY (hansenPair v w)
  have hn : ∀ᶠ z in 𝓝 (vec x), 0 < v (coordMap z) :=
    (h.norm.continuousAt.comp coordMap.continuous.continuousAt).eventually
      (lt_mem_nhds h.lapse)
  have hv : inCoords v =ᶠ[𝓝 (vec x)] ernstVf Y :=
    hn.mono fun z hz => (hansen_inverse hz (w (coordMap z))).1.symm
  have hw : inCoords w =ᶠ[𝓝 (vec x)] ernstOmegaf Y :=
    hn.mono fun z hz => (hansen_inverse hz (w (coordMap z))).2.symm
  have he := orbit_congr h.orbit hv hw
  have hy : ContDiffAt ℝ 2 Y (vec x) := physicalY_smooth fun k =>
    ((h.smooth_hansen k).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).comp _
      coordMap.contDiff.contDiffAt
  have hs : ∀ᶠ z in 𝓝 (vec x), Y z 2 = ernstChi (Y z 0) (Y z 1) :=
    Eventually.of_forall (physicalY_sheet _)
  have hi : ((Q x)⁻¹)ᵀ = (Q x)⁻¹ := by
    simpa only [IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.positive.inv.isHermitian
  have hl := he.hansen hy hs hi
  constructor
  · intro i j
    rw [stressT_ernst_Vω (hy.differentiableAt (by norm_num)) hs]
    exact he.ric i j
  · intro k
    have e := covLap_clm_comp (inCoords Q) (inCoords (fun t => (Q t)⁻¹))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k.castSucc) hy
    rw [hl] at e
    fin_cases k <;> exact e

theorem nonnegative_trace :
    0 ≤ curvedTrace (inCoords (fun y => (Q y)⁻¹)) minkowski21L
      (physicalY (hansenPair v w)) (vec x) := by
  have hq (a : Coords) : 0 ≤ invQuad (Q x)⁻¹ a a := by
    rw [invQuad_eq_dotProduct]
    simpa using h.positive.inv.posSemidef.dotProduct_mulVec_nonneg a
  have he := div_nonneg (add_nonneg (hq (grad (inCoords v) (vec x)))
    (hq (grad (inCoords w) (vec x)))) (show 0 ≤ 2 * inCoords v (vec x) ^ 2 by positivity)
  simp only [curvedTrace,← h.physical_orbit.ric,h.orbit.ric,
    ← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib]
  exact he

theorem absorbing (k : Fin 2) : Absorbing Q (hansenPair v w k) x := by
  refine ⟨h.smooth_hansen k,_,mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.nonnegative_trace,?_⟩
  have hl := h.physical_orbit.lap k
  rw [covLap_inCoords] at hl
  exact hl

theorem normalized_absorbing {s : ℝ} (hs : 0 < s) (d : ℝ) (k : Fin 2) :
    Absorbing Q (normalized v w s d k) x := (h.normalize hs d).absorbing k

theorem diagonal (i : Fin 3) :
    ricci (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) i i (vec x) =
      ((dd i v x)^2 + (dd i w x)^2)/(2 * (v x)^2) := by
  rw [h.orbit.ric,pd_inCoords,pd_inCoords,sq (dd i v x),sq (dd i w x)]
  rfl

end StationaryAt

private theorem gradient_bound {f : Scalar} {C : ℝ}
    (h : ∀ i, ‖x‖ * |dd i f x| ≤ C) : ‖x‖ * ‖fderiv ℝ f x‖ ≤ 3 * C := by
  rw [clm_expand (fderiv ℝ f x)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 3, C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (norm_cproj_le i)).trans (h i)
    _ = 3 * C := by simp

/-- The Ricci equation gives a quantitative bound on the size of the
derivative in the upper half plane, with no initial bound on the image. -/
theorem FlatChart.small_gradient (h : FlatChart Q)
    (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in ADM.infinity,
    ‖x‖ * ‖fderiv ℝ v x‖ ≤ ε * v x ∧ ‖x‖ * ‖fderiv ℝ w x‖ ≤ ε * v x := by
  have hb (i : Fin 3) : ∀ᶠ x in ADM.infinity,
      ‖x‖ * |dd i v x| ≤ ε/3 * v x ∧ ‖x‖ * |dd i w x| ≤ ε/3 * v x := by
    have hr := h.ricci_small i i
    unfold Small at hr
    filter_upwards [ho,hr.eventually
      (gt_mem_nhds (show (0:ℝ) < (ε/3)^2/2 by positivity))] with x hx hl
    have hp := hx.lapse
    change ‖x‖ ^ 2 * ricci _ _ i i (vec x) < (ε/3)^2/2 at hl
    rw [hx.diagonal,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hl
    constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [mul_pow,sq_abs]
    · nlinarith [sq_nonneg (‖x‖ * dd i w x)]
    · nlinarith [sq_nonneg (‖x‖ * dd i v x)]
  filter_upwards [eventually_all.mpr hb] with x hx
  rw [show ε * v x = 3 * (ε / 3 * v x) by ring]
  exact ⟨gradient_bound (fun i => (hx i).1),gradient_bound (fun i => (hx i).2)⟩

end StationaryEnds.Completion.Coupled.Ernst
