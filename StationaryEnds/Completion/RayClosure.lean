module

public import StationaryEnds.Completion.RayDecay

/-!
# Closing the arbitrary finite regularity radial system

Compact subintervals of a ray control the residual away from the
missing point. The punctured decay estimates control the initial
portion. The closure theorem then applies on the full original domain.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds


variable {R : ℝ} {G : MetricField} {U : Pair} {z : Coords}

theorem bound_on_ray {f : Coords → ℝ} (hz : z ∈ rayDomain R)
    (hf : Decay 0 (fun x => f (vec x))) (hc : ∀ y ∈ rayDomain R, ContinuousAt f y) :
    RayBdd (fun t => f (t • z)) := by
  obtain ⟨C,_,he⟩ := hf
  obtain ⟨r,hr,hb⟩ := punct_of_eventually he
  let a := r / ‖coordMap z‖
  have h₁ := (mem_punct.mp (show coordMap z ∈ punct R from hz)).1
  have ha : 0 < a := div_pos hr h₁
  have hcont : ContinuousOn (fun t : ℝ => f (t • z)) (Icc a 1) := by
    intro t ht
    have hh : ContinuousAt (fun t : ℝ => t • z) t := by fun_prop
    have hf : ContinuousAt f ((fun t : ℝ => t • z) t) :=
      hc _ (rayDomain_smul hz ⟨ha.trans_le ht.1,ht.2⟩)
    exact (hf.comp (f := fun r : ℝ => r • z) hh).continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C D,fun t ht => ?_⟩
  rcases lt_or_ge t a with h|h
  · have hh : coordMap (t • z) ∈ punct r := by
      rw [mem_punct,map_smul,norm_smul_of_nonneg ht.1.le]
      exact ⟨mul_pos ht.1 h₁,(lt_div_iff₀ h₁).mp h⟩
    refine le_max_of_le_left ?_
    simpa only [vec_coordMap,Real.rpow_zero,mul_one] using hb _ hh
  exact le_max_of_le_right (by simpa only [Real.norm_eq_abs] using hD t ⟨h,ht.2⟩)



variable (h : KelvinBounds R G U) (hs : PuncturedSystem R U G (fun y => (G y)⁻¹))
include h hs

theorem residual_bound (hz : z ∈ rayDomain R) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ a b,
      |rayResidual G U (t • z) a b| ≤ C ∧ |inCoords (fun y => (G y)⁻¹) (t • z) a b| ≤ C := by
  have hD : ∀ a b, RayBdd fun t => rayResidual G U (t • z) a b := fun a b =>
    bound_on_ray hz (h.residual_decay hs a b) (fun _ hy => (h.residual_diff hy a b).continuousAt)
  have hI : ∀ a b, RayBdd fun t => inCoords (fun y => (G y)⁻¹) (t • z) a b := fun a b =>
    bound_on_ray hz (hs.I0 a b) (fun y hy =>
      ((h.metricC3 (show coordMap y ∈ punct R from hy)).smoothInv a b).continuousAt)
  obtain ⟨C,hC⟩ := uniform_rayBdd hD
  obtain ⟨D,hD⟩ := uniform_rayBdd hI
  exact ⟨max C D,fun t ht a b =>
    ⟨le_max_of_le_left (hC t ht a b),le_max_of_le_right (hD t ht a b)⟩⟩

theorem trace_bound (hz : z ∈ rayDomain R) :
    ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      |(inCoords (fun y => (G y)⁻¹) (t • z) * eulerMat (inCoords G) (t • z)).trace| ≤ M * t := by
  let F (y : Coords) := ((G (coordMap y))⁻¹ * metricEuler G (coordMap y)).trace *
    (‖coordMap y‖^2)⁻¹
  have hf : Decay 0 (fun x => F (vec x)) :=
    (trace_order hs).of_mul Decay.radial_inverse (by norm_num)
  have hc : ∀ y ∈ rayDomain R, ContinuousAt F y := by
    intro y hy
    have hx : coordMap y ∈ punct R := hy
    have h₁ (a b : Fin 3) : ContinuousAt (fun q => (G (coordMap q))⁻¹ a b) y :=
      ((h.metricC3 hx).smoothInv a b).continuousAt
    have h₂ (a b : Fin 3) : ContinuousAt (fun q => metricEuler G (coordMap q) a b) y :=
      ((hs.Zreg a b).continuousOn.continuousAt ((isOpen_punct _).mem_nhds hx)).comp
        coordMap.continuous.continuousAt
    have h₃ : (‖coordMap y‖^2) ≠ 0 := (pow_pos (mem_punct.mp hx).1 2).ne'
    unfold F
    simp only [Matrix.trace,diag,Matrix.mul_apply]
    fun_prop
  obtain ⟨C,hC⟩ := bound_on_ray hz hf hc
  refine ⟨|C| * ‖coordMap z‖^2,fun t ht => ?_⟩
  have he := hC t ht
  have ht' : 0 < ‖coordMap (t • z)‖^2 :=
    pow_pos (mem_punct.mp (show coordMap (t • z) ∈ punct R from rayDomain_smul hz ht)).1 2
  dsimp only [F] at he
  rw [← div_eq_mul_inv,abs_div,abs_of_pos ht',div_le_iff₀ ht'] at he
  rw [eulerMat_inCoords]
  refine he.trans ?_
  rw [map_smul,norm_smul_of_nonneg ht.1.le,mul_pow,← mul_assoc,mul_right_comm C]
  have h₁ := mul_nonneg (abs_nonneg C) (sq_nonneg ‖coordMap z‖)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    (by nlinarith [ht.1,ht.2]) (sq_nonneg _) h₁

theorem residual_vanishes : ∀ z ∈ rayDomain R, rayResidual G U z = 0 :=
  radial_closure_residual (rayDomain_open R) (fun h => rayDomain_ne h rfl)
    (fun _ hz _ ht => rayDomain_smul hz ht)
    (g := inCoords G) (gi := inCoords (fun y => (G y)⁻¹))
    (fun z hz => h.metricC3 (show coordMap z ∈ punct R from hz))
    (fun z hz => h.radial (coordMap z) hz)
    (fun _ hz => h.residual_diff hz) (fun _ hz => h.residual_symm hz)
    (fun _ hz => h.residual_radial hs hz) (fun _ hz => h.residual_divergence hs hz)
    (fun _ hz => h.residual_bound hs hz) (fun _ hz => h.trace_bound hs hz)

/-- The converse holds without shrinking the punctured ball. -/
theorem coordinate_orbit (x : R3) (hx : x ∈ punct R) :
    CoordinateOrbit G (fun y => (G y)⁻¹) U (vec x) := by
  refine ⟨fun i j => ?_,h.physical_laplacian hs hx⟩
  have he := congrArg (fun M : Mat3 => M i j) (h.residual_vanishes hs (vec x) hx)
  exact sub_eq_zero.mp he


end KelvinBounds

end StationaryEnds.Completion.Coupled
