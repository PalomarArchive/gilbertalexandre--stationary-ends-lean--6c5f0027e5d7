module

public import StationaryEnds.RiemannianAppendix.PolarContractions
public import StationaryEnds.RiemannianAppendix.Conjugacy

/-!
# Polar density from the two angular differentials

Use orthonormal coordinates at the source and a parallel orthonormal
frame at the target. The two angular columns are the Jacobi fields
divided by arc length. The radial differential is the first frame vector.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped RealInnerProductSpace
namespace Blowdown

def OrthonormalAt (g : Bil3) (W : E3 →L[ℝ] E3) : Prop :=
  g.bilinearComp W W = flatMetric

theorem OrthonormalAt.density_eq {g : Bil3} {W : E3 →L[ℝ] E3}
    (h : OrthonormalAt g W) : |W.det| * density g = 1 := by
  unfold OrthonormalAt at h
  simpa [h,density_flat] using (density_pull g zero_lt_one W).symm

theorem abs_det_comp (L U : E3 →L[ℝ] E3) :
    |(L.comp U).det| = |L.det| * |U.det| := by
  change |LinearMap.det (L.toLinearMap.comp U.toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]

end Blowdown

namespace JacobiPair

open Blowdown
variable {T : ℝ} (P : JacobiPair T)

def columns (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,P.a s / s,P.b s / s; 0,P.c s / s,P.d s / s]

def radial (s : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin axes axes (P.columns s))

theorem radial_det (s : ℝ) : (P.radial s).det = P.det s / s^2 := by
  change LinearMap.det (Matrix.toLin axes axes (P.columns s)) = _
  rw [← LinearMap.det_toMatrix axes,LinearMap.toMatrix_toLin,Matrix.det_fin_three]
  simp [columns,det]
  ring

theorem density_identity {L U W : E3 →L[ℝ] E3} {g : Bil3}
    (hU : OrthonormalAt flatMetric U) (hW : OrthonormalAt g W)
    {s : ℝ} (hs : 0 < s) (he : L.comp U = W.comp (P.radial s)) :
    s ^ 2 * (|L.det| * density g) = |P.det s| := by
  have hu : |U.det| = 1 := by simpa [density_flat] using hU.density_eq
  have he' := congrArg (fun Q : E3 →L[ℝ] E3 => |Q.det|) he
  change |(L.comp U).det| = |(W.comp (P.radial s)).det| at he'
  rw [abs_det_comp,abs_det_comp,hu,mul_one,radial_det,abs_div,abs_of_pos (pow_pos hs 2)] at he'
  rw [he']
  calc
    _ = |P.det s| * (|W.det| * density g) := by field_simp
    _ = _ := by rw [hW.density_eq,mul_one]

end JacobiPair
end StationaryEnds.RiemannianAppendix
