module

public import StationaryEnds.NullComplexAlgebra

/-!
# Scalar structures on the complex graded algebra

The real algebra embeds isometrically. Complex scalars act by the
usual rotations and dilations on every homogeneous component.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace ComplexSTF

def scalar : ℂ →+* ComplexSTF where
  toFun z := pair (algebraMap ℝ STFAlg z.re) (algebraMap ℝ STFAlg z.im)
  map_zero' := by apply ext <;> simp
  map_one' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp [mul_re,mul_im]

instance : Algebra ℂ ComplexSTF := scalar.toAlgebra
instance : Algebra ℝ ComplexSTF := (scalar.comp Complex.ofRealHom).toAlgebra

lemma scalar_re (z : ℂ) : (algebraMap ℂ ComplexSTF z).re = algebraMap ℝ STFAlg z.re := rfl
lemma scalar_im (z : ℂ) : (algebraMap ℂ ComplexSTF z).im = algebraMap ℝ STFAlg z.im := rfl

instance : IsScalarTower ℝ ℂ ComplexSTF :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma smul_re (z : ℂ) (x : ComplexSTF) : (z • x).re = z.re • x.re - z.im • x.im := by
  rw [Algebra.smul_def,mul_re,scalar_re,scalar_im,Algebra.smul_def,Algebra.smul_def]

lemma smul_im (z : ℂ) (x : ComplexSTF) : (z • x).im = z.re • x.im + z.im • x.re := by
  rw [Algebra.smul_def,mul_im,scalar_re,scalar_im,Algebra.smul_def,Algebra.smul_def]

lemma block_smul (z : ℂ) (x : ComplexSTF) (k : ℕ) :
    (z • x).block k = ‖z‖ * x.block k := by
  simp only [block,smul_re,smul_im,STFAlg.cmp_sub,STFAlg.cmp_add,STFAlg.cmp_smul]
  exact HermitianBlocks.scale _ _ _

lemma complex_norm (z : ℂ) (x : ComplexSTF) : ‖z • x‖ = ‖z‖ * ‖x‖ := by
  rw [norm_eq,norm_eq x,← tsum_mul_left]
  exact tsum_congr (block_smul z x)

instance : NormedAlgebra ℂ ComplexSTF :=
  { (inferInstance : Algebra ℂ ComplexSTF) with
    norm_smul_le := fun z x => (complex_norm z x).le }

lemma real_action (r : ℝ) (x : ComplexSTF) : r • x = (r : ℂ) • x := rfl

instance : NormedAlgebra ℝ ComplexSTF :=
  { (inferInstance : Algebra ℝ ComplexSTF) with
    norm_smul_le := fun r x => by rw [real_action,complex_norm,Complex.norm_real] }

/-- Complexification restricted to the real form. -/
def includeReal : STFAlg →ₐ[ℝ] ComplexSTF where
  toFun x := pair x 0
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp [mul_re,mul_im]
  commutes' r := by
    change pair _ 0 = algebraMap ℂ ComplexSTF (r:ℂ)
    apply ext <;> simp [scalar_re,scalar_im]

@[simp] lemma include_norm (x : STFAlg) : ‖includeReal x‖ = ‖x‖ := norm_pair x

lemma include_isometry : Isometry includeReal := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,← map_sub,include_norm,dist_eq_norm]

@[simp] lemma include_re (x : STFAlg) : (includeReal x).re = x := rfl
@[simp] lemma include_im (x : STFAlg) : (includeReal x).im = 0 := rfl

lemma split (x : ComplexSTF) : includeReal x.re + Complex.I • includeReal x.im = x := by
  apply ext <;> simp [smul_re,smul_im]

end ComplexSTF

end StationaryEnds
