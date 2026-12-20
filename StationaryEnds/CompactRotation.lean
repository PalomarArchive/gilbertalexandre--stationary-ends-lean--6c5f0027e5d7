module

public import StationaryEnds.OrientationMap
public import StationaryEnds.CompactNormal
public import StationaryEnds.Completion.CompactAdapter

/-!
# Rotations and time reflection of compact stationary vacuum representatives

Pullback of the shift contributes the time sign. The spatial orientation
contributes a second sign in the twist equation. Their product acts on the
current potential. Ricci flatness is transported by the same spacetime map
that identifies the two metrics.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal SectionChange Marked Full4D
open scoped ContDiff

noncomputable section

/-- Multiplying the twist potential by a scalar leaves the lapse and both
spatial metrics fixed. -/
def Fields.scaleTwist (B : Fields) (s : ℝ) : Fields := {B with W := fun x => s * B.W x}

theorem Fields.twist_scale (B : Fields) {x : Point} (hd : DifferentiableAt ℝ B.W x)
    (s : ℝ) (i j : Fin 3) : (B.scaleTwist s).twist x i j = s * B.twist x i j := by
  simp only [twist, scaleTwist, twistComp, pd_const_mul hd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Fields.Primitive.signed {B : Fields} {α : Form} {x : Point}
    (ha : B.Primitive 1 α x) (hd : DifferentiableAt ℝ B.W x)
    (s ε : ℝ) (hs : s * s = 1) :
    (B.scaleTwist (ε * s)).Primitive s (ε • α) x := by
  refine ⟨contDiffAt_const.smul ha.1, fun i j => ?_⟩
  have hh (i : Fin 3) := (contDiffAt_pi.mp ha.1 i).differentiableAt (by simp)
  have he : curl (ε • α) x i j = ε * curl α x i j := by
    simp only [curl, Pi.smul_apply, smul_eq_mul, pd_const_mul (hh _), mul_sub]
  rw [he, ha.2, B.twist_scale hd]
  linear_combination -ε * B.twist x i j * hs

theorem pullForm_smul (F : Maps) (α : Form) (s : ℝ) :
    pullForm F (s • α) = s • pullForm F α := by
  funext x
  simp [pullForm, Matrix.mulVec_smul]

/-- Orbit fields determined by the rotated compact data. -/
def Compact.rotatedFields (A : Compact) (O : Eikonal.Mat) (ε : ℝ) :=
  orbitFields (A.Ω ∘ orientSpace O) (A.M ∘ orientSpace O)
    ((ε * O.det) • (A.J ∘ orientSpace O)) (pullMetric (orientSpace O) A.g)

namespace Compact

variable (A : Compact) {O : Eikonal.Mat} {ε : ℝ}

theorem rotated_metric (O : Eikonal.Mat) (ε : ℝ) (x : Point) :
    pullMetric (orientSpace O) A.fields.γ x = (A.rotatedFields O ε).γ x := by
  simp only [fields, rotatedFields, orbitFields, pullMetric, confMetric, factor,
    Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem rotated_lapse (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) (x : Point) :
    (A.rotatedFields O ε).V x = A.fields.V (orientSpace O x) := by
  have hs : (ε * O.det)^2 = 1 := by rw [sq, sq_sign_det hO hε]
  simp only [fields, rotatedFields, orbitFields, ernstVf, potentials, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ernstV, ernstChi,
    mul_pow, hs, one_mul]

theorem rotated_twist (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) (x : Point) :
    (A.rotatedFields O ε).W x = ε * O.det * A.fields.W (orientSpace O x) := by
  have he := A.rotated_lapse hO hε x
  simp only [fields, rotatedFields, orbitFields, ernstVf, potentials, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at he
  simp only [fields, rotatedFields, orbitFields, ernstOmegaf, ernstOmega, potentials,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, he]
  ring

theorem rotated_transport (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ x in puncture, Transport (A.rotatedFields O ε)
      (A.fields.scaleTwist (ε * O.det)) (orientSpace O) O.det x := by
  have ht := orient_puncture hO
  filter_upwards [(orient_chart A.chart hO).physical_c3, ht.eventually A.chart.physical_c3,
    ht.eventually A.smooth] with x hx hy hf
  refine ⟨(orient_smooth O x).contDiffAt, A.rotated_metric O ε x, hx.metricNear.inv_mul,
    hy.metricNear, A.rotated_lapse hO hε x, Eventually.of_forall (A.rotated_twist hO hε),
    differentiableAt_const _ |>.mul (hf.2.differentiableAt (by simp)), ?_⟩
  have hs : |O.det| = 1 := by simpa using abs_sign_det (εt := 1) hO (Or.inl rfl)
  rw [orient_jac, hs, mul_one]

theorem rotated_primitive (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ x in puncture,
      (A.rotatedFields O ε).Primitive 1 (ε • pullForm (orientSpace O) A.α) x := by
  filter_upwards [A.rotated_transport hO hε, (orient_puncture hO).eventually A.primitive,
    (orient_puncture hO).eventually A.smooth] with x ht ha hd
  have hs : O.det * O.det = 1 := by
    have he := congrArg Matrix.det hO
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  have hp := ht.primitive (Fields.Primitive.signed (B := A.fields) ha
    (hd.2.differentiableAt (by simp)) O.det ε hs)
  rwa [hs, pullForm_smul] at hp

theorem rotated_pull (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) (p : Event) :
    pullMetric (orientProduct O ε) A.metric p =
      (A.rotatedFields O ε).metric (ε • pullForm (orientSpace O) A.α) p := by
  have hs : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hi : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> norm_num
  have hn : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have he : A4 ε O = affA ε 0 O := rfl
  rw [pullMetric, orientProduct_jac, he, metric, Fields.metric, Fields.metric,
    stat4, stat4, orient_spat, affA_conj hn (A.positive _).ne', hs, hi, one_smul,
    one_mul, zero_add, A.rotated_lapse hO hε, ← A.rotated_metric]
  simp only [pullForm, pullMetric, orient_jac, Pi.smul_apply]

theorem rotated_mass (O : Eikonal.Mat) : AnalyticAt ℝ (A.M ∘ orientSpace O) 0 :=
  orient_analytic A.mass O

theorem rotated_current (O : Eikonal.Mat) (ε : ℝ) :
    AnalyticAt ℝ ((ε * O.det) • (A.J ∘ orientSpace O)) 0 :=
  analyticAt_const.mul (orient_analytic A.current O)

theorem rotated_vacuum (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    let G := (A.rotatedFields O ε).metric (ε • pullForm (orientSpace O) A.α)
    ∀ᶠ x in puncture, ∀ i j, ricci G (fun p => (G p)⁻¹) i j (slice x) = 0 := by
  intro G
  have hs := compact_metricC3 (orient_chart A.chart hO) (A.rotated_mass O)
    (A.rotated_current O ε) ((A.rotated_primitive hO hε).mono fun _ h => h.1)
  have ht := compact_metricC3 A.chart A.mass A.current (A.primitive.mono fun _ h => h.1)
  filter_upwards [hs, (orient_puncture hO).eventually ht,
    (orient_puncture hO).eventually A.vacuum] with x hx hy hv
  apply vacuum_pullback (F := orientProduct O ε) (h := A.metric) hx _
    ((orientProduct_smooth _ _ _).of_le (by simp)) (Eventually.of_forall (A.rotated_pull hO hε))
  · rw [orient_slice]
    exact hv
  · rw [orient_slice]
    exact hy

/-- The rotated compact representative with all fields in the original
normalization. A spatial reflection reverses the orientation of the twist,
and time reflection negates the shift. -/
def rotate (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) : Compact where
  Ω := A.Ω ∘ orientSpace O
  g := pullMetric (orientSpace O) A.g
  M := A.M ∘ orientSpace O
  J := (ε * O.det) • (A.J ∘ orientSpace O)
  α := ε • pullForm (orientSpace O) A.α
  chart := orient_chart A.chart hO
  mass := A.rotated_mass O
  current := A.rotated_current O ε
  primitive := A.rotated_primitive hO hε
  vacuum := A.rotated_vacuum hO hε

theorem rotate_bare (hO : Oᵀ * O = 1) (hε : ε = 1 ∨ ε = -1) :
    Bare innerEnd innerEnd (A.rotate hO hε).metric A.metric
      (orientProduct O ε) (orientProduct Oᵀ ε) :=
  orientProduct_bare hO hε (Eventually.of_forall (A.rotated_pull hO hε))

end Compact

end

end StationaryEnds.Punctured
