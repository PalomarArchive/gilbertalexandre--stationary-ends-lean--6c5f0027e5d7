module

public import StationaryEnds.Completion.KelvinReduction

/-!
# Finite regularity residual in radial coordinates

The physical metric and source use the unscaled fields on the
original punctured ball. The harmonic equation in compact coordinates
implies the physical conservation law there.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds


/-- The punctured Euclidean ball written in real coordinate components. -/
def rayDomain (R : ℝ) : Set Coords := coordMap ⁻¹' punct R

def rayFields (U : Pair) : Coords → Coords :=
  ernstY (inCoords (U 0)) (inCoords (U 1))

def rayPhysical (G : MetricField) : Coords → Mat3 :=
  StationaryEnds.confMetric invSq (inCoords G)

def rayContra (G : MetricField) : Coords → Mat3 :=
  confInv invSq (inCoords (fun y => (G y)⁻¹))

/-- The Ricci tensor minus the stress tensor of the physical potentials. -/
def rayResidual (G : MetricField) (U : Pair) (z : Coords) : Mat3 :=
  Matrix.of fun i j => ricci (rayPhysical G) (rayContra G) i j z -
    stressT minkowski21L (rayFields U) i j z

theorem rayDomain_open (R : ℝ) : IsOpen (rayDomain R) :=
  (isOpen_punct R).preimage coordMap.continuous

variable {R : ℝ} {G : MetricField} {U : Pair} {z : Coords} {x : R3}

theorem rayDomain_ne (hz : z ∈ rayDomain R) : z ≠ 0 := by
  exact vec_ne_zero (show coordMap z ∈ punct R from hz)

theorem rayDomain_smul (hz : z ∈ rayDomain R) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    t • z ∈ rayDomain R := by
  change coordMap (t • z) ∈ punct R
  rw [map_smul,mem_punct,norm_smul_of_nonneg ht.1.le]
  have hy := mem_punct.mp (show coordMap z ∈ punct R from hz)
  exact ⟨mul_pos ht.1 hy.1,(mul_le_of_le_one_left hy.1.le ht.2).trans_lt hy.2⟩

variable (h : KelvinBounds R G U)
include h

theorem physical_c3 (hz : z ∈ rayDomain R) : MetricC3 (rayPhysical G) (rayContra G) z :=
  (h.metricC3 (show coordMap z ∈ punct R from hz)).conf
    (contDiffAt_invSq (rayDomain_ne hz)) (invSq_ne_zero (rayDomain_ne hz))

theorem fields_smooth (hz : z ∈ rayDomain R) : ContDiffAt ℝ 2 (rayFields U) z :=
  contDiffAt_ernstY (rayDomain_ne hz)
    (h.regular_potential (show coordMap z ∈ punct R from hz) 0)
    (h.regular_potential (show coordMap z ∈ punct R from hz) 1)

theorem residual_diff (hz : z ∈ rayDomain R) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => rayResidual G U y i j) z :=
  ((h.physical_c3 hz).diff_ricci i j).fun_sub (differentiableAt_stressT minkowski21L
    ((h.fields_smooth hz).fderiv_right (m:=1) (by norm_num) |>.differentiableAt one_ne_zero) i j)

theorem residual_symm (hz : z ∈ rayDomain R) : (rayResidual G U z)ᵀ = rayResidual G U z := by
  ext i j
  simp only [rayResidual,transpose_apply,Matrix.of_apply,stressT]
  rw [(h.physical_c3 hz).ricci_symm j i,minkowski21L_symm]

variable (hs : PuncturedSystem R U G (fun y => (G y)⁻¹))
include hs

theorem physical_laplacian (hx : x ∈ punct R) (k : Fin 2) :
    covLap (rayPhysical G) (rayContra G)
      (fun y => Real.sqrt (sqR y) * inCoords (U k) y) (vec x) =
      2 * curvedTrace (rayContra G) minkowski21L (rayFields U) (vec x) *
        (Real.sqrt (sqR (vec x)) * inCoords (U k) (vec x)) := by
  have hg := h.metricC3 hx
  have hu := h.regular_potential hx
  have hn := vec_ne_zero hx
  unfold rayPhysical rayContra rayFields
  rw [hg.covLap_phys_rad_mul (h.gauge_near hx) hn (hu k),
    curvedTrace_inCoords hg (h.gauge_near hx).self_of_nhds hn hu,
    covLap_inCoords,eulerMat_inCoords,coordMap_vec,hs.potential k _ hx]
  have he : ‖x‖^2 = sqR (vec x) := (sqR_coordMap _).symm
  rw [he]
  simp only [inCoords,coordMap_vec]
  have hn' := (sqR_pos hn).ne'
  field_simp
  ring


theorem residual_radial (hz : z ∈ rayDomain R) :
    KopR (sqR z) z (inCoords G z) (inCoords (fun y => (G y)⁻¹) z) (rayResidual G U z) = 0 := by
  have hx : coordMap z ∈ punct R := hz
  have hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z := h.regular_potential hx
  have hg : MetricC3 (inCoords G) (inCoords (fun y => (G y)⁻¹)) z := h.metricC3 hx
  have hG : ∀ᶠ y in 𝓝 z, inCoords G y *ᵥ y = y := h.gauge_near hx
  obtain ⟨hi,hi'⟩ := inverse_gauge hg hG.self_of_nhds
  have hn := rayDomain_ne hz
  have hd : rayResidual G U z =
      (Matrix.of fun i j => ricci (rayPhysical G) (rayContra G) i j z) -
        ernstStress (inCoords (U 0)) (inCoords (U 1)) z := by
    ext i j
    simp only [rayResidual,rayFields,Matrix.of_apply,Matrix.sub_apply,
      stressT_ernstY hn (hu 0) (hu 1)]
  rw [hd,KopR_sub,rayPhysical,rayContra,hg.KopR_ricci_phys hG hn,
    KopR_ernstStress hn hi hi',ernstPiF_inCoords hu,ernstHF_inCoords hu,
    eulerMat_inCoords,eulerMat_inCoords,sqR_coordMap]
  ext i j
  have he := hs.radial _ hx i j
  change metricEuler (metricEuler G) (coordMap z) i j - _ = _ at he
  simp only [drive,rhsW,vec_coordMap,inCoords,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at he ⊢
  linear_combination -1/2 * he

theorem residual_divergence (hz : z ∈ rayDomain R) (j : Fin 3) :
    covDiv (rayPhysical G) (rayContra G)
      (fun m l y => rayResidual G U y m l - (1/2) *
        (∑ a, ∑ b, rayContra G y a b * rayResidual G U y a b) * rayPhysical G y m l) j z = 0 := by
  let γ := rayPhysical G
  let γi := rayContra G
  let Y := rayFields U
  have he : (fun m l y => rayResidual G U y m l - (1/2) *
        (∑ a, ∑ b, γi y a b * rayResidual G U y a b) * γ y m l) =
      fun m l y => einsteinTensor γ γi m l y - einsteinStress γ γi minkowski21L Y m l y := by
    funext m l y
    simp only [rayResidual,Matrix.of_apply,einsteinTensor,scalarCurv,einsteinStress,curvedTrace,
      γ,γi,Y,mul_sub,Finset.sum_sub_distrib]
    ring
  have hg : MetricC3 γ γi z := h.physical_c3 hz
  have hd : DifferentiableAt ℝ (fderiv ℝ Y) z :=
    ((h.fields_smooth hz).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hA : ∀ m l, DifferentiableAt ℝ (einsteinTensor γ γi m l) z := by
    have hc : DifferentiableAt ℝ (scalarCurv γ γi) z :=
      DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ =>
        (hg.metricNear.diffInv i k).fun_mul (hg.diff_ricci i k)
    exact fun m l => (hg.diff_ricci m l).fun_sub
      ((hc.const_mul (1/2)).fun_mul (hg.metricNear.diff m l))
  have hB : ∀ m l, DifferentiableAt ℝ (einsteinStress γ γi minkowski21L Y m l) z := by
    have hc := differentiableAt_curvedTrace hg.metricNear minkowski21L hd
    exact fun m l => (differentiableAt_stressT minkowski21L hd m l).fun_sub
      ((hc.const_mul (1/2)).fun_mul (hg.metricNear.diff m l))
  rw [he,covDiv_sub' hA hB,hg.covDiv_einsteinTensor j,zero_sub,neg_eq_zero]
  have hY : ContDiffOn ℝ 2 Y (rayDomain R) := fun _ hy => (h.fields_smooth hy).contDiffWithinAt
  have hx : coordMap z ∈ punct R := hz
  apply curved_conservation_law (rayDomain_open _) hY (fun y _ => ernstY_hyperboloid _ _ y)
    hz hg.metricNear (h.physical_laplacian hs hx 0) (h.physical_laplacian hs hx 1)
  simp only [Y,rayFields,ernstY,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  exact half_pos (Real.sqrt_pos.mpr (ernstD_pos z))


end KelvinBounds

end StationaryEnds.Completion.Coupled
