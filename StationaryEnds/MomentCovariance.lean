module

public import StationaryEnds.MomentPullback

/-!
# Orthogonal covariance and scalar linearity of the Hansen recursion

The Jacobian at the compact point suffices even for a nonlinear
coordinate transition. A constant scalar factor multiplies the entire
sequence of the corresponding potential.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix XSpace
open scoped ContDiff

noncomputable section

open Unrestricted

variable {g h q p : Point → Eikonal.Mat} {φ ψ : Point → ℝ}
  {F : Point → Point} {x : Point} {z : Phase} {O : Eikonal.Mat}

theorem LocalData.scale (A : LocalData g h φ x) (c : ℝ) :
    LocalData g h (fun y => c * φ y) x :=
  ⟨A.valid, A.metric, A.inv, analyticAt_const.mul A.potential⟩

theorem LocalData.symbol_scale (c : ℝ) (n : ℕ) (A : LocalData g h φ z.1.2) :
    tensorSymbol g h (fun y => c * φ y) n z = c * tensorSymbol g h φ n z := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero => simp [tensorSymbol, P, symbol, symF, ghTensor]
    | succ m =>
      have ht : Tendsto (fun y : Phase => y.1.2) (𝓝 z) (𝓝 z.1.2) :=
        (continuous_snd.comp continuous_fst).continuousAt
      have he : tensorSymbol g h (fun y => c * φ y) m =ᶠ[𝓝 z]
          fun y => c * tensorSymbol g h φ m y :=
        (ht.eventually A.near).mono fun _ h => ih m (by omega) h
      rw [(A.scale c).step (z := z), A.step (z := z), ih (m-1) (by omega) A]
      unfold D
      rw [he.fderiv_eq, ((A.symbol_an m (z := z)).differentiableAt.hasFDerivAt.const_mul c).fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      ring

theorem LocalData.moments_scale (A : LocalData g h φ 0) (c : ℝ) (n : ℕ) :
    ghMoment g h (fun y => c * φ y) n = c • ghMoment g h φ n := by
  unfold ghMoment
  rw [← map_smul]
  refine stf_of_symT fun v => ?_
  rw [symbol_smul]
  exact A.symbol_scale (z := ((0, 0), v)) c n

theorem Pullback.rotated (A : Pullback q p g h ψ φ F 0) (hv : F 0 = 0)
    (hJ : jacMat F 0 = O) (hO : Oᵀ * O = 1) (n : ℕ) :
    ghMoment q p ψ n = rot Oᵀ (ghMoment g h φ n) := by
  unfold ghMoment
  rw [rot_stfProj Oᵀ (orth_transpose hO)]
  refine stf_of_symT fun v => ?_
  rw [symT_rot, Matrix.transpose_transpose]
  have he := A.symbol (z := ((0, 0), v)) n
  have h : lift F ((0, 0), v) = ((0, 0), O *ᵥ v) := by simp [lift, hv, hJ]
  rw [h] at he
  exact he

end

end StationaryEnds.Hansen
